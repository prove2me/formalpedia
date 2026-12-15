-- Prove2me | solution 1 for PathORAMCap.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:14:38.635482+00:00
-- url     : https://prove2.me/submissions/efcd9cbe-40f0-4fad-81a6-6c212318bf9c

import Mathlib
import Definitions.hex_ce.hex_8c.Def_PathORAMCap_HasUEST
import Theorems.hex_93.hex_df.Thm_PathORAMCap_lemma_5_2
import Theorems.hex_a3.hex_9d.Thm_PathORAMCap_proposition_5_3

set_option autoImplicit false
open OAI.TreeEdit.FiniteProbability
open PathORAMCap

namespace PathORAMCap.CapacityThree

private theorem nonnegative (A : List Bool → ℝ) (h : ℕ) (v : List Bool) :
    0 ≤ overflowAux 3 h A v := by cases h <;> simp [overflowAux]

private theorem monotone (A B : List Bool → ℝ) (load : ∀ w, A w ≤ B w)
    (h H : ℕ) (le : h ≤ H) (v : List Bool) :
    overflowAux 3 h A v ≤ overflowAux 3 H B v := by
  induction h generalizing H v with
  | zero => exact nonnegative _ _ _
  | succ h ih =>
    cases H with
    | zero => omega
    | succ H =>
      simp only [overflowAux]
      apply max_le_max _ le_rfl
      linarith [load v, ih H (by omega) (v ++ [false]), ih H (by omega) (v ++ [true])]

/-- Every retained block counted by the local window belongs to its cut subtree. -/
private theorem cut (L d : ℕ) (fit : d + 19 ≤ L) (ω : Labels (2 ^ L) (2 ^ L)) :
    (∑ v : Leaf d, regionF L 14 32 (2 ^ (d + 19)) ω v.toList) -
      3 * ((2 : ℝ) ^ d - 1) ≤ stashSize 3 (fun i => i) ω (2 ^ L) := by
  classical
  let t := target (fun i => i) ω (2 ^ L)
  let T := fun v : Leaf d => Finset.univ.filter (fun b => v.toList <+: t b)
  have ht : ∀ v b, b ∈ T v → IsCreated (fun i => i) (2 ^ L) b ∧ v.toList <+: t b :=
    fun _ b hb => ⟨⟨b,b.isLt,rfl⟩,(Finset.mem_filter.mp hb).2⟩
  have depth : treeDepth (2 ^ L) = L := Nat.clog_pow 2 L (by decide)
  have pos : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
  let F := fun v : Leaf d => regionF L 14 32 (2 ^ (d + 19)) ω v.toList
  have f0 (v) : 0 ≤ F v := le_min (Nat.cast_nonneg _) (nonnegative _ _ _)
  have top := lemma_5_2 3 (2 ^ L) (2 ^ L) (by decide) pos (fun i => i) ω d
    (by omega) T ht F f0
  simp only [Nat.cast_ofNat] at top
  apply top
  intro v
  apply (min_le_right _ _).trans
  refine monotone _ _ ?_ 14 (treeDepth (2 ^ L) - d + 1) (by omega) _
  intro w
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro b hb
  obtain ⟨_,_,eq,hpre,_⟩ := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,eq⟩
  change v.toList <+: target (fun i => i) ω (2 ^ L) b
  rwa [eq]

private theorem mean_mono' {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ x, f x≤g x) : mean f ≤ mean g := by
  unfold mean
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem mean_affine {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (a b : ℝ) (f : Ω → ℝ) :
    mean (fun x => a+b*f x) = a+b*mean f := by
  have pos : (0:ℝ)<Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [mean,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  field_simp

private theorem mean_sum' {Ω V : Type*} [Fintype Ω] [Fintype V] (f : Ω → V → ℝ) :
    mean (fun x => ∑ v, f x v) = ∑ v, mean (fun x => f x v) := by
  unfold mean; rw [Finset.sum_comm,Finset.mul_sum]

/-- The cap makes a linear local surplus imply a constant probability lower bound. -/
theorem scan (L d : ℕ) (hd : 30 ≤ d) (fit : d + 19 ≤ L) :
    2 * (2 : ℝ)^d + 3 < mean (fun ω : Labels (2^L) (2^L) =>
      (stashSize 3 (fun i => i) ω (2^L) : ℝ)) ∧
    (1/28:ℝ) < probability (fun ω : Labels (2^L) (2^L) =>
      2^d < stashSize 3 (fun i => i) ω (2^L)) := by
  classical
  let m := (2:ℝ)^d
  let F := fun (ω : Labels (2^L) (2^L)) (v : Leaf d) =>
    regionF L 14 32 (2^(d+19)) ω v.toList
  let S := fun (ω : Labels (2^L) (2^L)) => stashSize 3 (fun i => i) ω (2^L)
  have card : Fintype.card (Leaf d)=(2:ℕ)^d := by simp [Leaf]
  have mpos : 0 < m := by dsimp [m]; positivity
  have point (ω) : (∑ v, F ω v) - 3*(m-1) ≤ (S ω:ℝ) := cut L d fit ω
  have avg : 5*m < mean (fun ω => ∑ v, F ω v) := by
    rw [mean_sum']
    have strict := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
        (fun (v : Leaf d) _ => proposition_5_3 L d hd fit v)
    simpa [F,m,card,mul_comm] using strict
  constructor
  · have e := mean_mono' (fun ω => show (∑ v, F ω v) ≤ 3*(m-1) + 1 * (S ω:ℝ) from
        by linarith [point ω])
    rw [mean_affine] at e
    change 2*m+3 < mean (fun ω => (S ω : ℝ))
    linarith [avg.trans_le e]
  let I := fun ω => if 2^d < S ω then (1:ℝ) else 0
  have cap (ω) : (∑ v, F ω v) ≤ 4*m + 28*m*I ω := by
    by_cases high : 2^d < S ω
    · have upper := Finset.sum_le_sum (s:=Finset.univ)
          (fun (v : Leaf d) _ => (min_le_left _ _ : F ω v ≤ (32:ℝ)))
      change (∑ v, F ω v) ≤ ∑ _ : Leaf d, (32:ℝ) at upper
      simp only [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at upper
      simp only [I,high,if_true,mul_one,m]
      linarith
    · have small : (S ω:ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.le_of_not_gt high
      simp only [I,if_neg high,mul_zero,add_zero]
      linarith [point ω]
  have meanBound := mean_mono' cap
  rw [mean_affine] at meanBound
  have probEq : probability (fun ω : Labels (2^L) (2^L) => 2^d < S ω) = mean I := by
    unfold probability; congr 1; funext ω; by_cases h : 2^d < S ω <;> simp [I,h]
  rw [probEq]
  apply (mul_lt_mul_iff_right₀ mpos).mp
  nlinarith [avg.trans_le meanBound]

theorem no_uniform_tail : ¬ HasUEST 3 := by
  rintro ⟨C,c,hC,hc,bound⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (28*C/c)
  let d := max 30 n
  have hd : 30 ≤ d := le_max_left _ _
  have nd : n ≤ d := le_max_right _ _
  have grow : (n:ℝ) ≤ ((2^d:ℕ):ℝ) := by exact_mod_cast nd.trans d.lt_two_pow_self.le
  have prod := (div_lt_iff₀ hc).mp (hn.trans_le grow)
  let L := d+19
  have lo := (scan L d hd le_rfl).2
  have powpos : 1 ≤ 2^L := Nat.one_le_pow _ _ (by decide)
  have hi := bound (2^L) powpos (2^L) powpos (fun i => i) (2^d)
  have small : C*Real.exp (-(c*((2^d:ℕ):ℝ))) ≤ 1/28 := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.add_one_le_exp (c*((2^d:ℕ):ℝ))]
  exact (not_lt_of_ge (hi.trans small)) lo

end PathORAMCap.CapacityThree

theorem solution :
    (∀ L : ℕ, 49 ≤ L →
      (2 : ℝ) ^ L / 2 ^ 18 + 3 <
          mean (fun ω : Labels (2 ^ L) (2 ^ L) => (stashSize 3 (fun i => i) ω (2 ^ L) : ℝ)) ∧
        1 / ((2 : ℝ) ^ 19 - 1) <
          probability (fun ω : Labels (2 ^ L) (2 ^ L) =>
            (2 : ℝ) ^ L / 2 ^ 19 < stashSize 3 (fun i => i) ω (2 ^ L))) ∧
      ¬ HasUEST 3 := by
  refine ⟨?_,CapacityThree.no_uniform_tail⟩
  intro L hL
  let d := L - 19
  have eq : L = d + 19 := by dsimp [d]; omega
  obtain ⟨em,pr⟩ := CapacityThree.scan L d (by omega) eq.ge
  have e18 : (2:ℝ)^L / 2^18 = 2*2^d := by rw [eq, pow_add]; ring
  have e19 : (2:ℝ)^L / 2^19 = 2^d := by rw [eq, pow_add]; ring
  rw [e18,e19]
  refine ⟨em, lt_trans (show 1 / ((2 : ℝ)^19 - 1) < 1 / 28 by norm_num) ?_⟩
  have event (ω : Labels (2^L) (2^L)) :
      ((2:ℝ)^d < stashSize 3 (fun i => i) ω (2^L)) ↔
      ((2:ℕ)^d < stashSize 3 (fun i => i) ω (2^L)) := by norm_cast
  simpa only [event] using pr
