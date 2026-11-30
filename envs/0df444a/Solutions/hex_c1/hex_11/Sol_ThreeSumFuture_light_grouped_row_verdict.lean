-- Prove2me | solution 1 for ThreeSumFuture.light_grouped_row_verdict
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T06:24:59.2223+00:00
-- url     : https://prove2.me/submissions/fe45b63b-d74a-4307-bf1e-98cf9e91e19a

import Definitions.hex_c0.hex_46.Def_Submission_ThreeSum_LightMomentZeroDetector
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_37.hex_65.Thm_Light_Ends_iteLast
import Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_ca.hex_24.Thm_ThreeSum_LightMomentZeroDetector_atoms_moment
import Theorems.hex_cd.hex_54.Thm_ThreeSum_LightMomentZeroDetector_atoms_abs
import Theorems.hex_2e.hex_a2.Thm_ThreeSum_LightMomentZeroDetector_atoms_safe
import Theorems.hex_6f.hex_6c.Thm_ThreeSum_LightMomentZeroDetector_leading_memory
import Theorems.hex_1d.hex_ed.Thm_ThreeSum_LightMomentZeroDetector_modified_memory
import Theorems.hex_85.hex_2d.Thm_ThreeSum_LightFixedArithmetic_Circuit_compile_safe
import Theorems.hex_71.hex_27.Thm_ThreeSum_LightFixedArithmetic_Circuit_compile_val
import Theorems.hex_20.hex_88.Thm_ThreeSum_LightMomentDeterminant_eval_leading
import Theorems.hex_67.hex_5a.Thm_ThreeSum_LightMomentDeterminant_wordBound_polynomial
import Theorems.hex_68.hex_e6.Thm_ThreeSum_LightMomentDeterminant_body_ends
import Theorems.hex_f3.hex_d0.Thm_ThreeSumFuture_hankel_support_threshold

open ThreeSum Light LightFixedArithmetic LightMomentDeterminant
open scoped BigOperators

set_option maxHeartbeats 450000

theorem solution (H : ℕ) :
    ∃ (stmt : Stmt) (steps : ℕ), ∀ (P : Program) (entry depth : ℕ), P[entry]? = some stmt →
      ∀ (A : Finset ℤ) (w : ℤ → ℤ), (∀ s ∈ A, 0 < w s) →
      ∀ (base : ℕ) (a : ℤ) (mem : ℕ → ℤ) (lim : Limits) (U : ℤ), 0 ≤ U → |a| ≤ U →
      base+(2*H+1) ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
      max 2 (wordCoefficient (H+1)*(U+1)^wordDegree (H+1)) ≤ lim.word →
      (∀ k ≤ 2*H, |mem (base+k)| ≤ U) →
      (∀ k ≤ 2*H, mem (base+k) = ∑ s ∈ A, w s * s^k) →
      Meets lim P entry depth [base,a] mem steps
        (fun r out => r = (if H < A.card then 2 else if a ∈ A then 1 else 0 : ℤ) ∧ out = mem) := by
  classical
  let atms := LightMomentZeroDetector.atoms H
  let circ := leading (H+1)
  let test := circ.compile atms
  let small := LightMomentDeterminant.body atms H
  let budget := LightMomentDeterminant.time atms H
  refine ⟨.ite (.eq test (k 0)) small (.set 0 (k 2)), test.cost+budget+30, ?_⟩
  intro P entry depth hp A w hw base a mem lim U hU ha hspace hsw hword habs hmem
  let σ : State := ⟨frame [base,a],mem⟩
  have hsafeAtoms := LightMomentZeroDetector.atoms_safe H base a mem hspace hsw
  have habsAtoms := LightMomentZeroDetector.atoms_abs H base a mem U hU ha habs
  have hbound := (wordBound_polynomial (H+1) hU).trans ((le_max_right _ _).trans hword)
  change max (wordBound U H) (max (circ.bound U) ((modified (H+1)).bound U)) ≤ lim.word at hbound
  have hold : wordBound U H ≤ lim.word := (le_max_left _ _).trans hbound
  have hcirc : circ.bound U ≤ lim.word := (le_max_left _ _).trans ((le_max_right _ _).trans hbound)
  have htest : test.Safe lim σ := circ.compile_safe atms σ hU hsafeAtoms habsAtoms hcirc
  let M : Matrix (Fin (H+1)) (Fin (H+1)) ℤ := fun i j => ∑ s ∈ A, w s*s^(i.val+j.val)
  have hmatrix : test.val σ = M.det := by
    rw [show test = (leading (H+1)).compile atms from rfl, Circuit.compile_val, eval_leading]
    congr 1
    ext i j
    change (LightMomentZeroDetector.atoms H (i.val+j.val+1)).val ⟨frame [base,a],mem⟩ = _
    have hidx : i.val+j.val ≤ 2*H := by have := i.isLt; have := j.isLt; omega
    rw [LightMomentZeroDetector.atoms_moment H base _ a mem hidx]
    exact hmem _ hidx
  have hover : test.val σ ≠ 0 ↔ H < A.card := by
    rw [hmatrix]
    exact (ThreeSumFuture.hankel_support_threshold A w hw a (H+1)).1
  have htwo : 2 ≤ lim.word := (le_max_left _ _).trans hword
  apply Meets.of_body hp
  change Ends lim P depth (.ite (.eq test (k 0)) small (.set 0 (k 2))) σ _ _
  refine Ends.iteLast ?_ ?_ ⟨htest,by change (0 : ℤ) ≤ lim.word; omega⟩
    (by simp [Cond.cost, Expr.cost] <;> omega)
  · intro hz
    change test.val σ = 0 at hz
    have hsmall : ¬ H < A.card := fun h => hover.mpr h hz
    let e := (Fintype.equivFin ↥A).symm
    let v : Fin (Fintype.card ↥A) → ℤ := fun i => (e i).val
    let weights := fun i => w (v i)
    have hi : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
    have hw' : ∀ i, weights i ≠ 0 := fun i => (hw _ (e i).property).ne'
    have ht : Fintype.card ↥A ≤ H := by simpa using (Nat.le_of_not_gt hsmall)
    have hm (j : ℕ) (hj : j ≤ 2*H) :
        mem (base+j) = FiniteMomentZeroDetector.moment v weights j := by
      rw [hmem j hj]
      change _ = ∑ i, w (e i).val * (e i).val^j
      rw [← Finset.sum_attach A]
      exact (e.sum_comp (fun x : ↥A => w x.val * x.val^j)).symm
    have hmember : (∃ i, v i = a) ↔ a ∈ A := by
      constructor
      · rintro ⟨i,rfl⟩
        exact (e i).property
      · intro ha'
        exact ⟨e.symm ⟨a,ha'⟩, by simp [v]⟩
    have run := body_ends (P:=P) (d:=depth) H v weights a hi hw' ht atms σ U hU
      hsafeAtoms habsAtoms hold (LightMomentZeroDetector.leading_memory H base a mem v weights hm)
      (LightMomentZeroDetector.modified_memory H base a mem v weights hm)
    apply run.mono
    · dsimp [budget]; simp [Cond.cost,Expr.cost] <;> omega
    · intro τ hτ
      simpa only [if_neg hsmall, hmember] using hτ
  · intro hz
    change test.val σ ≠ 0 at hz
    have hbig := hover.mp hz
    apply Ends.set (by change (2 : ℤ) ≤ lim.word; exact htwo)
      (by simp [Cond.cost,Expr.cost] <;> omega)
    simp [hbig,σ,Expr.val]
