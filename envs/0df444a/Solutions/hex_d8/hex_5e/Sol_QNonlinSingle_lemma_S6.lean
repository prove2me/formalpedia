-- Prove2me | solution 1 for QNonlinSingle.lemma_S6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:03:50.440289+00:00
-- url     : https://prove2.me/submissions/a43cc4d5-8e0f-42ed-b2b0-a20f7d285e00

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
open MeasureTheory Matrix
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open QNonlinSingle
open RandomGateDesign.MasterBound

namespace S6Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Σ_i ∏_l A_{π l}(i_{π l}, i_l)`. -/
def pt {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) : ℂ :=
  ∑ i : Fin m → ι, ∏ l, A (π l) (i (π l)) (i l)

lemma permTrace_eq_pt {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) :
    permTrace A π = pt A π := by
  unfold permTrace pt
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorProd, permOp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (i ∘ π.symm)]
  · rw [if_pos rfl, mul_one]
    rw [← Equiv.prod_comp π]
    simp
  · intro j _ hj; rw [if_neg hj, mul_zero]
  · simp

lemma pt_zero {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (0, σ)) = (A 0).trace * pt (fun j => A j.succ) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  rw [Finset.mul_sum]
  rfl

lemma pt_succ {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (q : Fin m) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (q.succ, σ)) =
      pt (Function.update (fun j => A j.succ) q (A q.succ * A 0)) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Fin.cons_zero, Fin.cons_succ]
  set j0 := σ.symm q with hj0
  have hσj0 : σ j0 = q := by rw [hj0, Equiv.apply_symm_apply]
  have hne : ∀ j, j ≠ j0 → σ j ≠ q := by
    intro j hj h; apply hj; rw [hj0, ← h, Equiv.symm_apply_apply]
  have hsw : ∀ j, j ≠ j0 → Equiv.swap 0 q.succ (σ j).succ = (σ j).succ := by
    intro j hj
    apply Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    intro h; exact hne j hj (Fin.succ_injective _ h)
  have hsw0 : Equiv.swap 0 q.succ (σ j0).succ = 0 := by rw [hσj0, Equiv.swap_apply_right]
  have hL : ∀ i0 : ι, ∏ j, A (Equiv.swap 0 q.succ (σ j).succ)
      ((Fin.cons i0 i' : Fin (m + 1) → ι) (Equiv.swap 0 q.succ (σ j).succ)) (i' j) =
      A 0 i0 (i' j0) * ∏ j ∈ Finset.univ.erase j0,
        Function.update (fun j => A j.succ) q (A q.succ * A 0) (σ j) (i' (σ j)) (i' j) := by
    intro i0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hsw0, Fin.cons_zero]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : j ≠ j0 := Finset.ne_of_mem_erase hj
    rw [hsw j hj', Fin.cons_succ, Function.update_of_ne (hne j hj')]
  simp only [hL]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hσj0, Function.update_self,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  ring

lemma pt_fin_zero (A : Fin 0 → Matrix ι ι ℂ) (π : Equiv.Perm (Fin 0)) : pt A π = 1 := by
  unfold pt
  simp

section bound

variable (ρ O : Matrix ι ι ℂ)

/-- The admissible factors: `ρ^e` (`e ≥ 1`, weight 0), `ρ^a O ρ^b` (weight 1),
`ρ^a O ρ^b O ρ^c` (weight 2). -/
def Good {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (wt : Fin m → ℕ) : Prop :=
  ∀ l, (wt l = 0 ∧ ∃ e, 1 ≤ e ∧ A l = ρ ^ e) ∨
    (wt l = 1 ∧ ∃ a b, A l = ρ ^ a * O * ρ ^ b) ∨
    (wt l = 2 ∧ ∃ a b c, A l = ρ ^ a * O * ρ ^ b * O * ρ ^ c)

lemma good_mul (M N : Matrix ι ι ℂ) (w v : ℕ) (hwv : w + v ≤ 2)
    (hM : (w = 0 ∧ ∃ e, 1 ≤ e ∧ M = ρ ^ e) ∨ (w = 1 ∧ ∃ a b, M = ρ ^ a * O * ρ ^ b) ∨
      (w = 2 ∧ ∃ a b c, M = ρ ^ a * O * ρ ^ b * O * ρ ^ c))
    (hN : (v = 0 ∧ ∃ e, 1 ≤ e ∧ N = ρ ^ e) ∨ (v = 1 ∧ ∃ a b, N = ρ ^ a * O * ρ ^ b) ∨
      (v = 2 ∧ ∃ a b c, N = ρ ^ a * O * ρ ^ b * O * ρ ^ c)) :
    (w + v = 0 ∧ ∃ e, 1 ≤ e ∧ M * N = ρ ^ e) ∨
      (w + v = 1 ∧ ∃ a b, M * N = ρ ^ a * O * ρ ^ b) ∨
      (w + v = 2 ∧ ∃ a b c, M * N = ρ ^ a * O * ρ ^ b * O * ρ ^ c) := by
  rcases hM with ⟨hw, e, he, rfl⟩ | ⟨hw, a, b, rfl⟩ | ⟨hw, a, b, c, rfl⟩ <;>
  rcases hN with ⟨hv, e', he', rfl⟩ | ⟨hv, a', b', rfl⟩ | ⟨hv, a', b', c', rfl⟩ <;>
  subst hw hv <;> simp only [Nat.reduceAdd] at hwv ⊢
  · left; exact ⟨by simp, e + e', by omega, by rw [pow_add]⟩
  · right; left; exact ⟨by simp, e + a', b', by simp only [pow_add, Matrix.mul_assoc]⟩
  · right; right; exact ⟨by simp, e + a', b', c', by simp only [pow_add, Matrix.mul_assoc]⟩
  · right; left; exact ⟨by simp, a, b + e', by simp only [pow_add, Matrix.mul_assoc]⟩
  · right; right; exact ⟨by simp, a, b + a', b', by simp only [pow_add, Matrix.mul_assoc]⟩
  · omega
  · right; right; exact ⟨by simp, a, b, c + e', by simp only [pow_add, Matrix.mul_assoc]⟩
  · omega
  · omega

lemma pt_bound (s : ℝ) (hs : 0 ≤ s) (h0 : ∀ e, 1 ≤ e → ‖(ρ ^ e).trace‖ ≤ 1)
    (h1 : ∀ a b, ‖(ρ ^ a * O * ρ ^ b).trace‖ ≤ s)
    (h2 : ∀ a b c, ‖(ρ ^ a * O * ρ ^ b * O * ρ ^ c).trace‖ ≤ s ^ 2) :
    ∀ (m : ℕ) (A : Fin m → Matrix ι ι ℂ) (wt : Fin m → ℕ), Good ρ O A wt → ∑ l, wt l ≤ 2 →
      ∀ σ : Equiv.Perm (Fin m), ‖pt A σ‖ ≤ s ^ (∑ l, wt l) := by
  intro m
  induction m with
  | zero => intro A wt _ _ σ; rw [pt_fin_zero]; simp
  | succ m ih =>
    intro A wt hA hsum σ'
    obtain ⟨⟨p, σ⟩, rfl⟩ : ∃ x, Equiv.Perm.decomposeFin.symm x = σ' :=
      Equiv.Perm.decomposeFin.symm.surjective σ'
    have hsplit : ∑ l, wt l = wt 0 + ∑ j : Fin m, wt j.succ := Fin.sum_univ_succ _
    refine Fin.cases ?_ (fun q => ?_) p
    · rw [pt_zero, norm_mul, hsplit, pow_add]
      have hgood : Good ρ O (fun j => A j.succ) (fun j => wt j.succ) := fun j => hA j.succ
      have hle := ih (fun j => A j.succ) (fun j => wt j.succ) hgood (by omega) σ
      have htr : ‖(A 0).trace‖ ≤ s ^ wt 0 := by
        rcases hA 0 with ⟨hw, e, he, h⟩ | ⟨hw, a, b, h⟩ | ⟨hw, a, b, c, h⟩
        · rw [hw, h, pow_zero]; exact h0 e he
        · rw [hw, h, pow_one]; exact h1 a b
        · rw [hw, h]; exact h2 a b c
      exact mul_le_mul htr hle (norm_nonneg _) (pow_nonneg hs _)
    · rw [pt_succ]
      set wt' : Fin m → ℕ := Function.update (fun j => wt j.succ) q (wt q.succ + wt 0) with hwt'
      have hsum' : ∑ j, wt' j = ∑ l, wt l := by
        rw [hwt', Finset.sum_update_of_mem (Finset.mem_univ q), hsplit,
          ← Finset.add_sum_erase Finset.univ (fun j => wt j.succ) (Finset.mem_univ q)]
        simp only [Finset.sdiff_singleton_eq_erase]
        ring
      have hgood : Good ρ O (Function.update (fun j => A j.succ) q (A q.succ * A 0)) wt' := by
        intro j
        by_cases hj : j = q
        · subst hj
          rw [Function.update_self, hwt', Function.update_self]
          have h2le : wt j.succ + wt 0 ≤ 2 := by
            have := Finset.add_sum_erase Finset.univ (fun j => wt j.succ) (Finset.mem_univ j)
            omega
          exact good_mul ρ O _ _ _ _ h2le (hA j.succ) (hA 0)
        · rw [Function.update_of_ne hj, hwt', Function.update_of_ne hj]
          exact hA j.succ
      have := ih _ wt' hgood (by omega) σ
      rwa [hsum'] at this

end bound

section spec

lemma conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) (v : ι → ℂ)
    (c : ℕ) : (U * diagonal v * star U) ^ c = U * diagonal (fun i => v i ^ c) * star U := by
  induction c with
  | zero =>
    simp only [pow_zero]
    rw [show (diagonal fun _ : ι => (1 : ℂ)) = 1 from diagonal_one, Matrix.mul_one, hU']
  | succ c ih =>
    rw [pow_succ, ih]
    have : U * diagonal (fun i => v i ^ c) * star U * (U * diagonal v * star U) =
        U * (diagonal (fun i => v i ^ c) * (star U * U) * diagonal v) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [pow_succ]

lemma tr_conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) (v : ι → ℂ)
    (c : ℕ) : ((U * diagonal v * star U) ^ c).trace = ∑ i, v i ^ c := by
  rw [conj_pow U hU hU', Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma tr_mul_conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1)
    (v : ι → ℂ) (Y : Matrix ι ι ℂ) (c : ℕ) :
    (Y * (U * diagonal v * star U) ^ c).trace = ∑ i, (star U * Y * U) i i * v i ^ c := by
  rw [conj_pow U hU hU']
  have : Y * (U * diagonal (fun i => v i ^ c) * star U) =
      (Y * U) * diagonal (fun i => v i ^ c) * star U := by simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Matrix.mul_assoc]

lemma tr_mul_conj_pow2 (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1)
    (v : ι → ℂ) (Y : Matrix ι ι ℂ) (b c : ℕ) :
    (Y * (U * diagonal v * star U) ^ b * Y * (U * diagonal v * star U) ^ c).trace =
      ∑ i, ∑ j, (star U * Y * U) i j * v j ^ b * ((star U * Y * U) j i * v i ^ c) := by
  rw [conj_pow U hU hU', conj_pow U hU hU']
  set Y' := star U * Y * U with hY'
  have : Y * (U * diagonal (fun i => v i ^ b) * star U) * Y * (U * diagonal (fun i => v i ^ c) * star U) =
      U * ((Y' * diagonal (fun i => v i ^ b)) * (Y' * diagonal (fun i => v i ^ c))) * star U := by
    have h1 : U * star U * Y * U * star U = Y := by rw [hU', Matrix.one_mul, Matrix.mul_assoc, hU', Matrix.mul_one]
    rw [hY']
    calc Y * (U * diagonal (fun i => v i ^ b) * star U) * Y * (U * diagonal (fun i => v i ^ c) * star U)
        = (U * star U * Y * U * star U) * (U * diagonal (fun i => v i ^ b) * star U) *
            (U * star U * Y * U * star U) * (U * diagonal (fun i => v i ^ c) * star U) := by rw [h1]
      _ = U * ((star U * Y * U * diagonal (fun i => v i ^ b)) * (star U * Y * U * diagonal (fun i => v i ^ c))) * star U := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc _ (star U) U, hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]
  rw [this, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]

lemma tr_cyc1 (ρ O : Matrix ι ι ℂ) (a b : ℕ) :
    (ρ ^ a * O * ρ ^ b).trace = (O * ρ ^ (b + a)).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_add]

lemma tr_cyc2 (ρ O : Matrix ι ι ℂ) (a b c : ℕ) :
    (ρ ^ a * O * ρ ^ b * O * ρ ^ c).trace = (O * ρ ^ b * O * ρ ^ (c + a)).trace := by
  rw [show ρ ^ a * O * ρ ^ b * O * ρ ^ c = ρ ^ a * (O * ρ ^ b * O * ρ ^ c) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, ← pow_add]

/-- `Σ_{ij} |Y'_{ij}|² = Re tr(Y²)` for `Y' = U* Y U`, `Y` Hermitian. -/
lemma sum_normSq_conj (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1)
    (Y : Matrix ι ι ℂ) (hY : Y.IsHermitian) :
    ∑ i, ∑ j, ‖(star U * Y * U) i j‖ ^ 2 = (Y * Y).trace.re := by
  set Y' := star U * Y * U with hY'
  have hH : Y'.IsHermitian := by
    rw [hY', Matrix.star_eq_conjTranspose]
    exact Matrix.isHermitian_conjTranspose_mul_mul U hY
  have htr : (Y' * Y').trace = (Y * Y).trace := by
    rw [hY', show star U * Y * U * (star U * Y * U) = star U * (Y * (U * star U) * Y) * U by
        simp only [Matrix.mul_assoc], hU', Matrix.mul_one, Matrix.trace_mul_cycle, hU',
      Matrix.one_mul]
  rw [← htr, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hji : Y' j i = star (Y' i j) := by rw [← hH.apply j i]
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma psd_trace_sq (O : Matrix ι ι ℂ) (hO : O.PosSemidef) : (O * O).trace.re ≤ (O.trace.re) ^ 2 := by
  have hH := hO.1
  set V := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self _
  have hspec : O = V * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star V := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hmu : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hO.eigenvalues_nonneg i
  have h2 : (O * O).trace = ∑ i, ((hH.eigenvalues i : ℂ)) ^ 2 := by
    rw [← sq]; conv_lhs => rw [hspec]
    exact tr_conj_pow V hV1 hV2 _ 2
  have h1 : O.trace = ∑ i, ((hH.eigenvalues i : ℂ)) := hH.trace_eq_sum_eigenvalues
  rw [h2, h1]
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hmu j) (Finset.mem_univ i)) (hmu i)

end spec

lemma gFun_nonneg {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.IsHermitian) : 0 ≤ gFun O := by
  unfold gFun
  split_ifs
  · positivity
  · have := sum_normSq_conj (1 : Matrix (Fin d) (Fin d) ℂ) (by simp) (by simp) O hO
    rw [← this]; positivity

lemma trace_bounds {d : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (hO : O.IsHermitian) (hO' : O.PosSemidef ∨ O.trace = 0) :
    (∀ e, 1 ≤ e → ‖(ρ ^ e).trace‖ ≤ 1) ∧
    (∀ a b, ‖(ρ ^ a * O * ρ ^ b).trace‖ ≤ Real.sqrt (gFun O)) ∧
    (∀ a b c, ‖(ρ ^ a * O * ρ ^ b * O * ρ ^ c).trace‖ ≤ Real.sqrt (gFun O) ^ 2) := by
  have hH := hρ.1.1
  set U := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hspec : ρ = U * diagonal (fun i => (lam i : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hρ.1.eigenvalues_nonneg i
  have hlsum : ∑ i, lam i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  have hl1 : ∀ i, lam i ≤ 1 := fun i => by
    rw [← hlsum]; exact Finset.single_le_sum (fun j _ => hl0 j) (Finset.mem_univ i)
  have hpow1 : ∀ i (c : ℕ), lam i ^ c ≤ 1 := fun i c => pow_le_one₀ (hl0 i) (hl1 i)
  have hgnn := gFun_nonneg O hO
  have hs2 : Real.sqrt (gFun O) ^ 2 = gFun O := Real.sq_sqrt hgnn
  set O' := star U * O * U with hO'def
  have hO'H : O'.IsHermitian := by
    rw [hO'def, Matrix.star_eq_conjTranspose]
    exact Matrix.isHermitian_conjTranspose_mul_mul U hO
  have htrO' : O'.trace = O.trace := by
    rw [hO'def, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
  have hsq := sum_normSq_conj U hU1 hU2 O hO
  rw [← hO'def] at hsq
  have hOO : (O * O).trace.re ≤ gFun O := by
    unfold gFun
    split_ifs with hp
    · exact psd_trace_sq O hp
    · exact le_rfl
  clear_value U lam O'
  subst hspec
  refine ⟨fun e he => ?_, fun a b => ?_, fun a b c => ?_⟩
  · rw [tr_conj_pow U hU1 hU2]
    have : ∑ i, ((lam i : ℂ)) ^ e = ((∑ i, lam i ^ e : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
      (fun i _ => pow_nonneg (hl0 i) _)), ← hlsum]
    exact Finset.sum_le_sum (fun i _ => pow_le_of_le_one (hl0 i) (hl1 i) (by omega))
  · rw [tr_cyc1, tr_mul_conj_pow U hU1 hU2, ← hO'def]
    set c := b + a
    have hnorm : ‖∑ i, O' i i * ((lam i : ℂ)) ^ c‖ ≤ ∑ i, ‖O' i i‖ * lam i ^ c := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hl0 i)]
    by_cases hp : O.PosSemidef
    · have hO'p : O'.PosSemidef := by
        rw [hO'def, Matrix.star_eq_conjTranspose]
        exact hp.conjTranspose_mul_mul_same U
      have hdiag : ∀ i, ‖O' i i‖ = (O' i i).re := by
        intro i
        have h0 := Complex.nonneg_iff.1 (hO'p.diag_nonneg (i := i))
        have hz : O' i i = ((O' i i).re : ℂ) := Complex.ext (by simp) (by simp [h0.2.symm])
        rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0.1]; simp
      refine hnorm.trans ?_
      have hg : gFun O = (O.trace.re) ^ 2 := by unfold gFun; rw [if_pos hp]
      rw [hg, Real.sqrt_sq_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      rw [← htrO', Matrix.trace, Complex.re_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hdiag i]
      have := (Complex.nonneg_iff.1 (hO'p.diag_nonneg (i := i))).1
      calc (O' i i).re * lam i ^ c ≤ (O' i i).re * 1 :=
            mul_le_mul_of_nonneg_left (hpow1 i c) this
        _ = (O'.diag i).re := by simp [Matrix.diag]
    · have htr0 : O.trace = 0 := hO'.resolve_left hp
      have hg : gFun O = (O * O).trace.re := by unfold gFun; rw [if_neg hp]
      rcases Nat.eq_zero_or_pos c with hc | hc
      · rw [hc]
        simp only [pow_zero, mul_one]
        have : ∑ i, O' i i = O'.trace := rfl
        rw [this, htrO', htr0, norm_zero]
        exact Real.sqrt_nonneg _
      · refine hnorm.trans ?_
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖O' i i‖) (fun i => lam i ^ c)
        refine hcs.trans ?_
        have h1 : ∑ i, (lam i ^ c) ^ 2 ≤ 1 := by
          rw [← hlsum]
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [← pow_mul]
          exact pow_le_of_le_one (hl0 i) (hl1 i) (by positivity)
        have h2 : ∑ i, ‖O' i i‖ ^ 2 ≤ (O * O).trace.re := by
          rw [← hsq]
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Finset.single_le_sum (f := fun j => ‖O' i j‖ ^ 2) (fun j _ => by positivity)
            (Finset.mem_univ i)
        rw [hg]
        calc Real.sqrt (∑ i, ‖O' i i‖ ^ 2) * Real.sqrt (∑ i, (lam i ^ c) ^ 2)
            ≤ Real.sqrt ((O * O).trace.re) * Real.sqrt 1 :=
              mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)
                (Real.sqrt_nonneg _)
          _ = Real.sqrt ((O * O).trace.re) := by simp
  · rw [tr_cyc2, tr_mul_conj_pow2 U hU1 hU2, ← hO'def, hs2]
    refine le_trans ?_ hOO
    rw [← hsq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    have hji : ‖O' j i‖ = ‖O' i j‖ := by
      rw [← hO'H.apply i j, norm_star]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hl0 i), abs_of_nonneg (hl0 j), hji]
    have hb := hpow1 j b
    have hc := hpow1 i (c + a)
    have hb0 := pow_nonneg (hl0 j) b
    have hc0 := pow_nonneg (hl0 i) (c + a)
    have hn := norm_nonneg (O' i j)
    calc ‖O' i j‖ * lam j ^ b * (‖O' i j‖ * lam i ^ (c + a))
        = ‖O' i j‖ ^ 2 * (lam j ^ b * lam i ^ (c + a)) := by ring
      _ ≤ ‖O' i j‖ ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc lam j ^ b * lam i ^ (c + a) ≤ 1 * 1 := mul_le_mul hb hc hc0 zero_le_one
            _ = 1 := one_mul 1
      _ = ‖O' i j‖ ^ 2 := mul_one _

end S6Aux

open S6Aux

theorem solution (n k : ℕ) (hk : 1 ≤ k) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsDensity ρ)
    (hO : O.IsHermitian) (hO' : O.PosSemidef ∨ O.trace = 0) :
    (∀ π : Equiv.Perm (Fin (k + 2)), ‖permTrace (rhoThenObs2 (k := k) ρ O) π‖ ≤ gFun O) ∧
      (∃ π : Equiv.Perm (Fin (k + 1)), |xi ρ O k| ≤ ‖permTrace (rhoThenObs (k := k) ρ O) π‖) ∧
      (∀ π : Equiv.Perm (Fin (k + 1)),
        ‖permTrace (rhoThenObs (k := k) ρ O) π‖ ≤ Real.sqrt (gFun O)) := by
  obtain ⟨h0, h1, h2⟩ := trace_bounds ρ O hρ hO hO'
  have hgnn := gFun_nonneg O hO
  have hsq : Real.sqrt (gFun O) ^ 2 = gFun O := Real.sq_sqrt hgnn
  have hb := pt_bound ρ O (Real.sqrt (gFun O)) (Real.sqrt_nonneg _) h0 h1 h2
  have part3 : ∀ π : Equiv.Perm (Fin (k + 1)),
      ‖permTrace (rhoThenObs (k := k) ρ O) π‖ ≤ Real.sqrt (gFun O) := by
    intro π
    rw [permTrace_eq_pt]
    set wt : Fin (k + 1) → ℕ := fun l => if (l : ℕ) < k then 0 else 1 with hwt
    have hgood : Good ρ O (rhoThenObs (k := k) ρ O) wt := by
      intro l
      by_cases hl : (l : ℕ) < k
      · left; exact ⟨by simp [hwt, hl], 1, le_rfl, by simp [rhoThenObs, hl]⟩
      · right; left; exact ⟨by simp [hwt, hl], 0, 0, by simp [rhoThenObs, hl]⟩
    have hsum : ∑ l, wt l = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp [hwt]
    have := hb _ _ wt hgood (by omega) π
    rwa [hsum, pow_one] at this
  refine ⟨fun π => ?_, ?_, part3⟩
  · rw [permTrace_eq_pt]
    set wt : Fin (k + 2) → ℕ := fun l => if (l : ℕ) < k then 0 else 1 with hwt
    have hgood : Good ρ O (rhoThenObs2 (k := k) ρ O) wt := by
      intro l
      by_cases hl : (l : ℕ) < k
      · left; exact ⟨by simp [hwt, hl], 1, le_rfl, by simp [rhoThenObs2, hl]⟩
      · right; left; exact ⟨by simp [hwt, hl], 0, 0, by simp [rhoThenObs2, hl]⟩
    have hsum : ∑ l, wt l = 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp [hwt]
    have := hb _ _ wt hgood (by omega) π
    rwa [hsum, hsq] at this
  · obtain ⟨π0, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun π : Equiv.Perm (Fin (k + 1)) => ‖permTrace (rhoThenObs (k := k) ρ O) π‖)
      Finset.univ_nonempty
    refine ⟨π0, ?_⟩
    unfold xi
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_inv]
    have hf : ‖(((k + 1).factorial : ℕ) : ℂ)‖ = ((k + 1).factorial : ℝ) := by
      rw [Complex.norm_natCast]
    rw [hf]
    have hpos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [inv_mul_le_iff₀ hpos]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ π : Equiv.Perm (Fin (k + 1)), ‖permTrace (rhoThenObs (k := k) ρ O) π‖
        ≤ ∑ _π : Equiv.Perm (Fin (k + 1)), ‖permTrace (rhoThenObs (k := k) ρ O) π0‖ :=
          Finset.sum_le_sum (fun π _ => hmax π (Finset.mem_univ π))
      _ = ((k + 1).factorial : ℝ) * ‖permTrace (rhoThenObs (k := k) ρ O) π0‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
