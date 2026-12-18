-- Prove2me | solution 1 for PrettyGoodCriterion.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:20:51.824658+00:00
-- url     : https://prove2.me/submissions/5216ec08-c347-4106-b834-c4552d5bac87

import Mathlib
import Definitions.hex_9d.hex_de.Def_PrettyGoodCriterion_rateFunction
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_2c.hex_72.Def_PrettyGoodCriterion_holevoUniform
import Definitions.hex_79.hex_57.Def_PrettyGoodCriterion_OutputSymmetric
import Definitions.hex_9d.hex_06.Def_PrettyGoodCriterion_codePGM

open scoped ComplexOrder
open Matrix
open PrettyGoodCriterion

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace T7

section CFC
variable {n : Type} [Fintype n] [DecidableEq n]

lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma cfc_mul_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun t => f t * g t) A := by
  rw [hA.cfc_eq, hA.cfc_eq, hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  simp

lemma cfc_id_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) : cfc (fun t : ℝ => t) A = A :=
  cfc_id' ℝ A (hA : IsSelfAdjoint A)

lemma cfc_congr_psd {A : Matrix n n ℂ} (hA : A.PosSemidef) {f g : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → f t = g t) : cfc f A = cfc g A := by
  rw [hA.1.cfc_eq, hA.1.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  funext i
  simp [h _ (hA.eigenvalues_nonneg i)]

lemma cfc_herm (A : Matrix n n ℂ) (f : ℝ → ℝ) : (cfc f A).IsHermitian :=
  (cfc_predicate f A : IsSelfAdjoint (cfc f A))

lemma trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp

lemma sqrt_mul_sqrt_psd {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    cfc Real.sqrt S * cfc Real.sqrt S = S := by
  rw [cfc_mul_cfc hS.1, cfc_congr_psd hS (g := fun t => t) (fun t ht => Real.mul_self_sqrt ht),
    cfc_id_eq hS.1]

lemma eigU_conj_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self]

lemma eigU_mul_conj {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.mul_star_self_of_mem (hA.eigenvectorUnitary).2

lemma herm_decomp {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
      * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

lemma cfc_decomp {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ)
      * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))
      * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

/-- Positive semidefinite matrices have nonnegative `Re Tr (X Y)`. -/
lemma re_trace_mul_psd {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  set r := cfc Real.sqrt X
  have hr : r.IsHermitian := cfc_herm X _
  have hrr : r * r = X := sqrt_mul_sqrt_psd hX
  have h1 : (X * Y).trace = (r * Y * r).trace := by
    rw [← hrr, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : (rᴴ * Y * r).PosSemidef := hY.conjTranspose_mul_mul_same r
  rw [hr.eq] at h2
  rw [h1]
  exact (RCLike.nonneg_iff.mp h2.trace_nonneg).1

lemma re_trace_mono {X Y E : Matrix n n ℂ} (hXY : (Y - X).PosSemidef) (hE : E.PosSemidef) :
    (X * E).trace.re ≤ (Y * E).trace.re := by
  have := re_trace_mul_psd hXY hE
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at this
  linarith

end CFC

section Spec
/-! Matrices diagonal in a fixed orthonormal basis `W` (`Wᴴ W = 1`, `W Wᴴ = 1`). -/
variable {m : Type} [Fintype m] [DecidableEq m]

noncomputable def spec (W : Matrix m m ℂ) (w : m → ℝ) : Matrix m m ℂ :=
  W * diagonal (fun i => ((w i : ℝ) : ℂ)) * Wᴴ

lemma spec_mul {W : Matrix m m ℂ} (hW : Wᴴ * W = 1) (v w : m → ℝ) :
    spec W v * spec W w = spec W (fun i => v i * w i) := by
  unfold spec
  have : W * diagonal (fun i => ((v i : ℝ) : ℂ)) * Wᴴ * (W * diagonal (fun i => ((w i : ℝ) : ℂ)) * Wᴴ)
      = W * (diagonal (fun i => ((v i : ℝ) : ℂ)) * (Wᴴ * W) * diagonal (fun i => ((w i : ℝ) : ℂ)))
        * Wᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, hW, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  congr 3
  funext i
  push_cast; ring

lemma spec_herm (W : Matrix m m ℂ) (w : m → ℝ) : (spec W w).IsHermitian := by
  unfold spec
  have hd : (diagonal (fun i => ((w i : ℝ) : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp [Pi.star_apply])
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hd.eq, Matrix.mul_assoc]

lemma spec_psd (W : Matrix m m ℂ) {w : m → ℝ} (hw : ∀ i, 0 ≤ w i) : (spec W w).PosSemidef := by
  unfold spec
  have hd : (diagonal (fun i => ((w i : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.zero_le_real.mpr (hw i)
  have := hd.mul_mul_conjTranspose_same W
  exact this

lemma spec_sub (W : Matrix m m ℂ) (v w : m → ℝ) :
    spec W v - spec W w = spec W (fun i => v i - w i) := by
  unfold spec
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 3
  funext i
  push_cast; ring

lemma spec_le (W : Matrix m m ℂ) {v w : m → ℝ} (h : ∀ i, v i ≤ w i) :
    (spec W w - spec W v).PosSemidef := by
  rw [spec_sub]
  exact spec_psd W (fun i => by linarith [h i])

lemma spec_one {W : Matrix m m ℂ} (hW2 : W * Wᴴ = 1) : spec W (fun _ => 1) = 1 := by
  unfold spec
  simp only [Complex.ofReal_one]
  rw [show (diagonal fun _ : m => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, hW2]

lemma spec_smul (W : Matrix m m ℂ) (a : ℝ) (w : m → ℝ) :
    (a : ℂ) • spec W w = spec W (fun i => a * w i) := by
  unfold spec
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 3
  funext i
  simp

/-- `Tr(spec W w * X) = ∑ w i * (Wᴴ X W) i i`. -/
lemma trace_spec_mul (W : Matrix m m ℂ) (w : m → ℝ) (X : Matrix m m ℂ) :
    (spec W w * X).trace = ∑ i, ((w i : ℝ) : ℂ) * (Wᴴ * X * W) i i := by
  unfold spec
  rw [show W * diagonal (fun i => ((w i : ℝ) : ℂ)) * Wᴴ * X
      = W * (diagonal (fun i => ((w i : ℝ) : ℂ)) * (Wᴴ * X)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]

lemma trace_spec (W : Matrix m m ℂ) (hW : Wᴴ * W = 1) (w : m → ℝ) :
    (spec W w).trace = ∑ i, ((w i : ℝ) : ℂ) := by
  have := trace_spec_mul W w 1
  rw [Matrix.mul_one, Matrix.mul_one, hW] at this
  rw [this]
  simp

end Spec

section TProd
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

def tprod (M : Fin N → Matrix ι ι ℂ) : Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  Matrix.of fun a b => ∏ l, M l (a l) (b l)

lemma tprod_apply (M : Fin N → Matrix ι ι ℂ) (a b : Fin N → ι) :
    tprod M a b = ∏ l, M l (a l) (b l) := rfl

lemma tprod_mul (M M' : Fin N → Matrix ι ι ℂ) :
    tprod M * tprod M' = tprod (fun l => M l * M' l) := by
  ext a b
  simp only [Matrix.mul_apply, tprod_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma tprod_conjTranspose (M : Fin N → Matrix ι ι ℂ) :
    (tprod M)ᴴ = tprod (fun l => (M l)ᴴ) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, tprod_apply, star_prod]

lemma tprod_diagonal (d : Fin N → ι → ℝ) :
    tprod (fun l => diagonal (fun i => ((d l i : ℝ) : ℂ)))
      = diagonal (fun J => (((∏ l, d l (J l)) : ℝ) : ℂ)) := by
  ext a b
  simp only [tprod_apply, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨l, hl⟩ : ∃ l, a l ≠ b l := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [if_neg hl])

lemma tprod_one : tprod (fun _ : Fin N => (1 : Matrix ι ι ℂ)) = 1 := by
  have := tprod_diagonal (ι := ι) (N := N) (fun _ _ => 1)
  simp only [Complex.ofReal_one, Finset.prod_const_one] at this
  rw [show (diagonal fun _ : ι => (1 : ℂ)) = 1 from rfl] at this
  rw [this]; rfl

lemma trace_tprod (M : Fin N → Matrix ι ι ℂ) : (tprod M).trace = ∏ l, (M l).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tprod_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

end TProd

section Gentle
variable {m : Type} [Fintype m] [DecidableEq m]

lemma amgm_trace (X Y : Matrix m m ℂ) {c : ℝ} (hc : 0 < c) :
    2 * (Xᴴ * Y).trace.re ≤ c * (Xᴴ * X).trace.re + (Yᴴ * Y).trace.re / c := by
  have h0 : 0 ≤ (((c : ℂ) • X - Y)ᴴ * ((c : ℂ) • X - Y)).trace.re := by
    have := (RCLike.nonneg_iff.mp
      (Matrix.posSemidef_conjTranspose_mul_self ((c : ℂ) • X - Y)).trace_nonneg).1
    simpa using this
  have hYX : (Yᴴ * X).trace.re = (Xᴴ * Y).trace.re := by
    have : Xᴴ * Y = (Yᴴ * X)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [this, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul] at h0
  simp only [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul] at h0
  rw [hYX] at h0
  have h3 : 0 ≤ (c * (c * (Xᴴ * X).trace.re) + (Yᴴ * Y).trace.re - 2 * c * (Xᴴ * Y).trace.re) / c :=
    div_nonneg (by linarith) hc.le
  have h4 : c * (Xᴴ * X).trace.re + (Yᴴ * Y).trace.re / c - 2 * (Xᴴ * Y).trace.re
      = (c * (c * (Xᴴ * X).trace.re) + (Yᴴ * Y).trace.re - 2 * c * (Xᴴ * Y).trace.re) / c := by
    field_simp
  linarith

/-- `E * E ≤ 1` for `0 ≤ E ≤ 1`. -/
lemma sq_le_one_of {E : Matrix m m ℂ} (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    (1 - E * E).PosSemidef := by
  set sE := cfc Real.sqrt E
  have hsh : sE.IsHermitian := cfc_herm E _
  have hss : sE * sE = E := sqrt_mul_sqrt_psd hE
  have hcomm : sE * E = E * sE := by
    rw [← hss, Matrix.mul_assoc]
  have h1 : (sE * (1 - E) * sE).PosSemidef := by
    have := hE1.conjTranspose_mul_mul_same sE
    rwa [hsh.eq] at this
  have h2 : sE * (1 - E) * sE = E - E * E := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hss, Matrix.mul_assoc, ← hcomm,
      ← Matrix.mul_assoc, hss]
  rw [h2] at h1
  have : 1 - E * E = (1 - E) + (E - E * E) := by abel
  rw [this]
  exact hE1.add h1

lemma conj_trace_le {R M : Matrix m m ℂ} (hR : R.IsHermitian) (hM : (1 - M).PosSemidef) :
    (R * M * R).trace.re ≤ (R * R).trace.re := by
  have h := hM.conjTranspose_mul_mul_same R
  rw [hR.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at h
  have := (RCLike.nonneg_iff.mp h.trace_nonneg).1
  rw [Matrix.trace_sub] at this
  simp only [RCLike.re_to_complex, Complex.sub_re] at this
  linarith

/-- Gentle measurement in the form used for the strong converse. -/
lemma gentle {A P E : Matrix m m ℂ} (hA : A.PosSemidef) (hA1 : A.trace.re ≤ 1)
    (hP : P.IsHermitian) (hPP : P * P = P) (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    ((A - P * A * P) * E).trace.re ≤ 2 * Real.sqrt (A * (1 - P)).trace.re := by
  set R := cfc Real.sqrt A with hRdef
  have hRh : R.IsHermitian := cfc_herm A _
  have hRR : R * R = A := sqrt_mul_sqrt_psd hA
  set P' := 1 - P with hP'def
  have hP'h : P'.IsHermitian := Matrix.isHermitian_one.sub hP
  have hP'P' : P' * P' = P' := by
    rw [hP'def]; rw [show (1 - P) * (1 - P) = 1 - P - P + P * P by noncomm_ring, hPP]; abel
  have hP'psd : P'.PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self P'
    rwa [hP'h.eq, hP'P'] at this
  have hEh : E.IsHermitian := hE.1
  have hEE := sq_le_one_of hE hE1
  -- decomposition
  have hdec : A - P * A * P = P' * A + P * A * P' := by
    rw [hP'def]; noncomm_ring
  set δ := (A * P').trace.re with hδ
  have hδ0 : 0 ≤ δ := re_trace_mul_psd hA hP'psd
  have hT1 : (P' * A * E).trace.re = ((E * R)ᴴ * (P' * R)).trace.re := by
    rw [Matrix.conjTranspose_mul, hRh.eq, hEh.eq]
    congr 1
    calc (P' * A * E).trace = (E * (P' * A)).trace := Matrix.trace_mul_comm _ _
      _ = (E * P' * R * R).trace := by rw [← hRR]; simp only [Matrix.mul_assoc]
      _ = (R * (E * P' * R)).trace := Matrix.trace_mul_comm _ _
      _ = (R * E * (P' * R)).trace := by simp only [Matrix.mul_assoc]
  have hT2 : (P * A * P' * E).trace.re = ((P' * R)ᴴ * (E * P * R)).trace.re := by
    rw [Matrix.conjTranspose_mul, hRh.eq, hP'h.eq]
    congr 1
    calc (P * A * P' * E).trace = ((P * A) * (P' * E)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P' * E) * (P * A)).trace := Matrix.trace_mul_comm _ _
      _ = (P' * E * P * R * R).trace := by rw [← hRR]; simp only [Matrix.mul_assoc]
      _ = (R * (P' * E * P * R)).trace := Matrix.trace_mul_comm _ _
      _ = (R * P' * (E * P * R)).trace := by simp only [Matrix.mul_assoc]
  have hn1 : ((E * R)ᴴ * (E * R)).trace.re ≤ 1 := by
    rw [Matrix.conjTranspose_mul, hRh.eq, hEh.eq,
      show R * E * (E * R) = R * (E * E) * R by simp only [Matrix.mul_assoc]]
    have := conj_trace_le hRh hEE
    rw [hRR] at this; linarith
  have hn2 : ((P' * R)ᴴ * (P' * R)).trace.re = δ := by
    rw [hδ]
    congr 1
    calc ((P' * R)ᴴ * (P' * R)).trace = (R * P' * (P' * R)).trace := by
          rw [Matrix.conjTranspose_mul, hRh.eq, hP'h.eq]
      _ = ((R * P') * R).trace := by
          rw [show R * P' * (P' * R) = R * (P' * P') * R by simp only [Matrix.mul_assoc], hP'P']
      _ = (R * (R * P')).trace := Matrix.trace_mul_comm _ _
      _ = (A * P').trace := by rw [← Matrix.mul_assoc, hRR]
  have hn3 : ((E * P * R)ᴴ * (E * P * R)).trace.re ≤ 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh.eq, hEh.eq, hP.eq]
    have e1 : R * (P * E) * (E * P * R) = (R * P) * (E * E) * (P * R) := by
      simp only [Matrix.mul_assoc]
    rw [e1]
    have hPR : (R * P)ᴴ = P * R := by rw [Matrix.conjTranspose_mul, hP.eq, hRh.eq]
    have h1 : ((R * P) * (E * E) * (P * R)).trace.re ≤ ((R * P) * (P * R)).trace.re := by
      have h := hEE.conjTranspose_mul_mul_same (P * R)
      rw [Matrix.conjTranspose_mul, hP.eq, hRh.eq, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one] at h
      have := (RCLike.nonneg_iff.mp h.trace_nonneg).1
      rw [Matrix.trace_sub] at this
      simp only [RCLike.re_to_complex, Complex.sub_re] at this
      linarith
    have h2 : ((R * P) * (P * R)).trace.re ≤ (R * R).trace.re := by
      rw [show R * P * (P * R) = R * (P * P) * R by simp only [Matrix.mul_assoc], hPP]
      exact conj_trace_le hRh (by rw [← hP'def]; exact hP'psd)
    rw [hRR] at h2
    linarith
  have key : ∀ c : ℝ, 0 < c → ((A - P * A * P) * E).trace.re ≤ c + δ / c := by
    intro c hc
    have a1 := amgm_trace (E * R) (P' * R) hc
    have a2 := amgm_trace (P' * R) (E * P * R) (inv_pos.mpr hc)
    rw [hn2] at a1 a2
    rw [hdec, Matrix.add_mul, Matrix.trace_add, Complex.add_re, hT1, hT2]
    have b1 : c * ((E * R)ᴴ * (E * R)).trace.re ≤ c := by nlinarith
    have b2 : ((E * P * R)ᴴ * (E * P * R)).trace.re / c⁻¹ ≤ c := by
      rw [div_inv_eq_mul]; nlinarith
    have b3 : c⁻¹ * δ = δ / c := by rw [div_eq_inv_mul]
    linarith
  rcases hδ0.lt_or_eq with hpos | hzero
  · have hs := Real.sqrt_pos.mpr hpos
    have h1 := key (Real.sqrt δ) hs
    have e : Real.sqrt δ + δ / Real.sqrt δ = 2 * Real.sqrt δ := by
      have : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0).symm
      rw [this, Real.sqrt_mul_self (Real.sqrt_nonneg δ)]
      field_simp
      ring
    linarith
  · rw [← hzero, Real.sqrt_zero, mul_zero]
    apply le_of_forall_pos_le_add
    intro c hc
    have := key c hc
    rw [← hzero, zero_div, add_zero] at this
    linarith

end Gentle
section MainBound
variable {m : Type} [Fintype m] [DecidableEq m]

lemma re_trace_le_of_le_one {X E : Matrix m m ℂ} (hX : X.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    (X * E).trace.re ≤ X.trace.re := by
  have := re_trace_mul_psd hX hE1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at this
  linarith

lemma main_bound {W W' E : Matrix m m ℂ} (hW : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (hW' : W'ᴴ * W' = 1) (hW'2 : W' * W'ᴴ = 1)
    (lam mu k p : m → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (hk : ∀ i, k i = 0 ∨ k i = 1) (hp : ∀ i, p i = 0 ∨ p i = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hka : ∀ i, k i * lam i ≤ a * k i) (hpb : ∀ i, p i ≤ b * mu i)
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    (spec W lam * E).trace.re ≤ a * b * (spec W' mu * E).trace.re
      + ∑ i, lam i * (1 - k i) + 2 * Real.sqrt ((spec W lam * (1 - spec W' p)).trace.re) := by
  have hkk : ∀ i, k i * k i = k i := fun i => by rcases hk i with h | h <;> rw [h] <;> norm_num
  have hpp : ∀ i, p i * p i = p i := fun i => by rcases hp i with h | h <;> rw [h] <;> norm_num
  have hk0 : ∀ i, 0 ≤ k i := fun i => by rcases hk i with h | h <;> rw [h] <;> norm_num
  have hk1 : ∀ i, k i ≤ 1 := fun i => by rcases hk i with h | h <;> rw [h] <;> norm_num
  have hp1 : ∀ i, p i ≤ 1 := fun i => by rcases hp i with h | h <;> rw [h] <;> norm_num
  set ρ := spec W lam with hρ
  set Q := spec W k with hQ
  set P := spec W' p with hPdef
  set σb := spec W' mu with hσb
  set A := Q * ρ * Q with hAdef
  have hAeq : A = spec W (fun i => k i * lam i) := by
    rw [hAdef, hQ, hρ, spec_mul hW, spec_mul hW]
    congr 1; funext i
    rw [mul_comm (k i * lam i), ← mul_assoc, hkk]
  have hApsd : A.PosSemidef := by
    rw [hAeq]; exact spec_psd W (fun i => mul_nonneg (hk0 i) (hlam i))
  have hAtr : A.trace.re ≤ 1 := by
    rw [hAeq, trace_spec W hW, Complex.re_sum]
    simp only [Complex.ofReal_re]
    calc ∑ i, k i * lam i ≤ ∑ i, lam i :=
          Finset.sum_le_sum (fun i _ => by nlinarith [hk1 i, hlam i])
      _ = 1 := hlam1
  have hPh : P.IsHermitian := spec_herm W' p
  have hPP : P * P = P := by
    rw [hPdef, spec_mul hW']; congr 1; funext i; exact hpp i
  have h1P : (1 - P).PosSemidef := by
    rw [← spec_one hW'2, hPdef]; exact spec_le W' hp1
  -- step a
  have hstepA : ((P * A * P) * E).trace.re ≤ a * b * (σb * E).trace.re := by
    have hX : ((a : ℂ) • (1 : Matrix m m ℂ) - A).PosSemidef := by
      rw [hAeq, ← spec_one hW2, spec_smul]
      exact spec_le W (fun i => by nlinarith [hka i, hk1 i])
    have h2 : ((a : ℂ) • P - P * A * P).PosSemidef := by
      have := hX.conjTranspose_mul_mul_same P
      rw [hPh.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hPP] at this
      exact this
    have h3 : (((a * b : ℝ) : ℂ) • σb - (a : ℂ) • P).PosSemidef := by
      rw [hσb, hPdef, spec_smul, spec_smul]
      exact spec_le W' (fun i => by nlinarith [hpb i])
    have h4 : (((a * b : ℝ) : ℂ) • σb - P * A * P).PosSemidef := by
      have := h3.add h2
      rwa [sub_add_sub_cancel] at this
    have := re_trace_mono h4 hE
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at this
    linarith
  -- step b
  have hstepB := gentle hApsd hAtr hPh hPP hE hE1
  -- step c
  have hρA : (ρ - A).PosSemidef := by
    rw [hAeq, hρ, spec_sub]
    exact spec_psd W (fun i => by nlinarith [hk1 i, hlam i])
  have hstepC : (A * (1 - P)).trace.re ≤ (ρ * (1 - P)).trace.re := re_trace_mono hρA h1P
  -- step d
  have hstepD : ((ρ - A) * E).trace.re ≤ ∑ i, lam i * (1 - k i) := by
    have := re_trace_le_of_le_one hρA hE1
    rw [hAeq, hρ, spec_sub, trace_spec W hW, Complex.re_sum] at this
    simp only [Complex.ofReal_re] at this
    calc ((ρ - A) * E).trace.re ≤ ∑ i, (lam i - k i * lam i) := by rw [hAeq, hρ, spec_sub]; exact this
      _ = ∑ i, lam i * (1 - k i) := Finset.sum_congr rfl (fun i _ => by ring)
  have hsq : Real.sqrt (A * (1 - P)).trace.re ≤ Real.sqrt (ρ * (1 - P)).trace.re :=
    Real.sqrt_le_sqrt hstepC
  have hsplit : (ρ * E).trace.re = ((P * A * P) * E).trace.re + ((A - P * A * P) * E).trace.re
      + ((ρ - A) * E).trace.re := by
    simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    ring
  linarith

end MainBound
section Chernoff
variable {K : Type} [Fintype K]

lemma sum_prod_pow (N : ℕ) (h : K → ℝ) : ∑ J : Fin N → K, ∏ l, h (J l) = (∑ k, h k) ^ N := by
  rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma mgf_bound (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (g : K → ℝ) {R s : ℝ}
    (hg : ∀ k, |g k| ≤ R) (hmean : ∑ k, p k * g k = 0) (hs : 0 ≤ s) (hsR : s * R ≤ 1) :
    ∑ k, p k * Real.exp (s * g k) ≤ Real.exp (s ^ 2 * R ^ 2) := by
  have h1 : ∀ k, Real.exp (s * g k) ≤ 1 + s * g k + (s * g k) ^ 2 := by
    intro k
    have habs : |s * g k| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs]
      calc s * |g k| ≤ s * R := mul_le_mul_of_nonneg_left (hg k) hs
        _ ≤ 1 := hsR
    have h := Real.abs_exp_sub_one_sub_id_le habs
    have := (abs_le.mp h).2
    linarith
  have h2 : ∀ k, (s * g k) ^ 2 ≤ s ^ 2 * R ^ 2 := by
    intro k
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg k) 2
  have hlin : ∑ k, p k * (s * g k) = 0 := by
    rw [show ∑ k, p k * (s * g k) = s * ∑ k, p k * g k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring), hmean, mul_zero]
  calc ∑ k, p k * Real.exp (s * g k) ≤ ∑ k, p k * (1 + s * g k + s ^ 2 * R ^ 2) := by
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_left _ (hp k)
        linarith [h1 k, h2 k]
    _ = ∑ k, p k + ∑ k, p k * (s * g k) + (∑ k, p k) * (s ^ 2 * R ^ 2) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = 1 + s ^ 2 * R ^ 2 := by rw [hlin, hp1]; ring
    _ ≤ Real.exp (s ^ 2 * R ^ 2) := by linarith [Real.add_one_le_exp (s ^ 2 * R ^ 2)]

lemma chernoff (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (g : K → ℝ) {R : ℝ}
    (hR : 0 < R) (hg : ∀ k, |g k| ≤ R) (hmean : ∑ k, p k * g k = 0) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∑ J : Fin N → K, (if (N : ℝ) * ε < ∑ l, g (J l) then ∏ l, p (J l) else 0)
      ≤ Real.exp (-(N * ε ^ 2 / (4 * R ^ 2))) := by
  by_cases hεR : ε ≤ 2 * R
  · set s := ε / (2 * R ^ 2) with hs
    have hs0 : 0 ≤ s := by positivity
    have hsR : s * R ≤ 1 := by
      rw [hs, div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith
    calc ∑ J : Fin N → K, (if (N : ℝ) * ε < ∑ l, g (J l) then ∏ l, p (J l) else 0)
        ≤ ∑ J : Fin N → K, (∏ l, p (J l)) * Real.exp (s * (∑ l, g (J l) - N * ε)) := by
          apply Finset.sum_le_sum
          intro J _
          have hprod : 0 ≤ ∏ l, p (J l) := Finset.prod_nonneg (fun l _ => hp (J l))
          split_ifs with h
          · have : 1 ≤ Real.exp (s * (∑ l, g (J l) - N * ε)) :=
              Real.one_le_exp (mul_nonneg hs0 (by linarith))
            nlinarith
          · exact mul_nonneg hprod (Real.exp_pos _).le
      _ = Real.exp (-(s * N * ε)) * ∑ J : Fin N → K, ∏ l, (p (J l) * Real.exp (s * g (J l))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro J _
          rw [Finset.prod_mul_distrib, ← Real.exp_sum,
            show s * (∑ l, g (J l) - N * ε) = (∑ l, s * g (J l)) + (-(s * N * ε)) by
              rw [← Finset.mul_sum]; ring, Real.exp_add]
          ring
      _ = Real.exp (-(s * N * ε)) * (∑ k, p k * Real.exp (s * g k)) ^ N := by
          rw [sum_prod_pow N (fun k => p k * Real.exp (s * g k))]
      _ ≤ Real.exp (-(s * N * ε)) * (Real.exp (s ^ 2 * R ^ 2)) ^ N := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply pow_le_pow_left₀
            (Finset.sum_nonneg (fun k _ => mul_nonneg (hp k) (Real.exp_pos _).le))
          exact mgf_bound p hp hp1 g hg hmean hs0 hsR
      _ = Real.exp (-(N * ε ^ 2 / (4 * R ^ 2))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          rw [hs]
          field_simp
          ring
  · rw [not_le] at hεR
    apply le_trans _ (Real.exp_pos _).le
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro J _
    rw [if_neg]
    rw [not_lt]
    calc ∑ l, g (J l) ≤ ∑ _l : Fin N, R := Finset.sum_le_sum (fun l _ => (abs_le.mp (hg (J l))).2)
      _ = N * R := by simp
      _ ≤ N * ε := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
          linarith

end Chernoff
section Entropy
variable {n : Type} [Fintype n] [DecidableEq n]

lemma cfc_unitary_conj {U : Matrix n n ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (U * A * Uᴴ) = U * cfc f A * Uᴴ := by
  have hmem : U ∈ unitary (Matrix n n ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]; exact ⟨hU1, hU2⟩
  set u : unitary (Matrix n n ℂ) := ⟨U, hmem⟩
  have hφ : ∀ X, Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u X = U * X * Uᴴ := by
    intro X; rw [Unitary.conjStarAlgAut_apply]; rfl
  have hcont : Continuous (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) := by
    have : (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u : Matrix n n ℂ → Matrix n n ℂ)
        = fun X => U * X * Uᴴ := funext hφ
    rw [this]
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hsa : IsSelfAdjoint (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u A) := by
    rw [hφ]
    show (U * A * Uᴴ)ᴴ = U * A * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]
  have h := StarAlgHomClass.map_cfc (S := ℂ) (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) f A
    ((Matrix.finite_real_spectrum (A := A)).continuousOn f) hcont (hA : IsSelfAdjoint A) hsa
  rw [hφ, hφ] at h
  exact h.symm

lemma vnEntropy_unitary_conj {U : Matrix n n ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    QAlgorithms.vnEntropy (U * A * Uᴴ) = QAlgorithms.vnEntropy A := by
  unfold QAlgorithms.vnEntropy
  rw [cfc_unitary_conj hU1 hU2 hA, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]

lemma vnEntropy_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    QAlgorithms.vnEntropy A = ∑ i, hA.eigenvalues i * (-Real.logb 2 (hA.eigenvalues i)) := by
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc hA, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end Entropy
section TensorSpec
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

lemma tprod_unitary {W : Matrix ι ι ℂ} (h : Wᴴ * W = 1) :
    (tprod fun _ : Fin N => W)ᴴ * tprod (fun _ : Fin N => W) = 1 := by
  rw [tprod_conjTranspose, tprod_mul]
  simp only [h]
  exact tprod_one

lemma tprod_unitary' {W : Matrix ι ι ℂ} (h : W * Wᴴ = 1) :
    tprod (fun _ : Fin N => W) * (tprod fun _ : Fin N => W)ᴴ = 1 := by
  rw [tprod_conjTranspose, tprod_mul]
  simp only [h]
  exact tprod_one

lemma tprod_herm_spec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    tprod (fun _ : Fin N => A) = spec (tprod fun _ : Fin N => (hA.eigenvectorUnitary : Matrix ι ι ℂ))
      (fun J => ∏ l, hA.eigenvalues (J l)) := by
  unfold spec
  rw [← tprod_diagonal (fun _ i => hA.eigenvalues i), tprod_conjTranspose, tprod_mul, tprod_mul]
  congr 1
  funext l
  exact herm_decomp hA

lemma trace_conj_move (V X D : Matrix (Fin N → ι) (Fin N → ι) ℂ) :
    (V * X * Vᴴ * D).trace = (X * (Vᴴ * D * V)).trace := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

def Ub (U : Matrix ι ι ℂ) : Fin 2 → Matrix ι ι ℂ := ![1, U]

lemma Ub_unit {U : Matrix ι ι ℂ} (hU1 : Uᴴ * U = 1) (b : Fin 2) : (Ub U b)ᴴ * Ub U b = 1 := by
  fin_cases b
  · simp [Ub]
  · simpa [Ub] using hU1

def Vc (U : Matrix ι ι ℂ) (c : Fin N → Fin 2) : Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  tprod (fun l => Ub U (c l))

lemma Vc_unit {U : Matrix ι ι ℂ} (hU1 : Uᴴ * U = 1) (c : Fin N → Fin 2) :
    (Vc U c)ᴴ * Vc U c = 1 := by
  unfold Vc
  rw [tprod_conjTranspose, tprod_mul]
  simp only [Ub_unit hU1]
  exact tprod_one

lemma Vc_conj {U X : Matrix ι ι ℂ} (Y : Fin 2 → Matrix ι ι ℂ) (hY : ∀ b, Ub U b * X * (Ub U b)ᴴ = Y b)
    (c : Fin N → Fin 2) :
    Vc U c * tprod (fun _ => X) * (Vc U c)ᴴ = tprod (fun l => Y (c l)) := by
  unfold Vc
  rw [tprod_conjTranspose, tprod_mul, tprod_mul]
  congr 1
  funext l
  exact hY (c l)

end TensorSpec
section SuccessBound
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma one_sub_povm_psd {N : ℕ} {C : Finset (Fin N → Fin 2)}
    (D : C → Matrix (Fin N → ι) (Fin N → ι) ℂ)
    (hD : ∀ c, (D c).PosSemidef) (hD1 : ∑ c, D c = 1) (c : C) : (1 - D c).PosSemidef := by
  have : 1 - D c = ∑ c' ∈ Finset.univ.erase c, D c' := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ c), hD1]
  rw [this]
  exact Matrix.posSemidef_sum _ (fun c' _ => hD c')

lemma success_bound (σ : Fin 2 → Matrix ι ι ℂ)
    (h0 : QAlgorithms.IsDensityMatrix (σ 0)) {U σb : Matrix ι ι ℂ} (hU1 : Uᴴ * U = 1)
    (hU01 : U * σ 0 * Uᴴ = σ 1) (hUσb : U * σb * Uᴴ = σb)
    (hσb : σb.PosSemidef) (hσbtr : σb.trace = 1)
    {N : ℕ} (C : Finset (Fin N → Fin 2)) (D : C → Matrix (Fin N → ι) (Fin N → ι) ℂ)
    (hD : ∀ c, (D c).PosSemidef) (hD1 : ∑ c, D c = 1)
    (k p : (Fin N → ι) → ℝ) (hk : ∀ J, k J = 0 ∨ k J = 1) (hp : ∀ J, p J = 0 ∨ p J = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hka : ∀ J, k J * (∏ l, h0.1.1.eigenvalues (J l)) ≤ a * k J)
    (hpb : ∀ J, p J ≤ b * ∏ l, hσb.1.eigenvalues (J l)) :
    decoderSuccess σ C D ≤ a * b / C.card + ∑ J, (∏ l, h0.1.1.eigenvalues (J l)) * (1 - k J)
      + 2 * Real.sqrt ((tprod (fun _ : Fin N => σ 0) * (1 - spec (tprod fun _ : Fin N =>
          (hσb.1.eigenvectorUnitary : Matrix ι ι ℂ)) p)).trace.re) := by
  set hA0 := h0.1.1
  set W := (hA0.eigenvectorUnitary : Matrix ι ι ℂ) with hWdef
  set W' := (hσb.1.eigenvectorUnitary : Matrix ι ι ℂ) with hW'def
  set Wn := tprod fun _ : Fin N => W with hWn
  set W'n := tprod fun _ : Fin N => W' with hW'n
  have hWn1 : Wnᴴ * Wn = 1 := tprod_unitary (eigU_conj_mul hA0)
  have hWn2 : Wn * Wnᴴ = 1 := tprod_unitary' (eigU_mul_conj hA0)
  have hW'n1 : W'nᴴ * W'n = 1 := tprod_unitary (eigU_conj_mul hσb.1)
  have hW'n2 : W'n * W'nᴴ = 1 := tprod_unitary' (eigU_mul_conj hσb.1)
  set lamJ : (Fin N → ι) → ℝ := fun J => ∏ l, hA0.eigenvalues (J l) with hlamJ
  set muJ : (Fin N → ι) → ℝ := fun J => ∏ l, hσb.1.eigenvalues (J l) with hmuJ
  have hρ : tprod (fun _ : Fin N => σ 0) = spec Wn lamJ := tprod_herm_spec hA0
  have hσbn : tprod (fun _ : Fin N => σb) = spec W'n muJ := tprod_herm_spec hσb.1
  have hlam0 : ∀ J, 0 ≤ lamJ J := fun J =>
    Finset.prod_nonneg (fun l _ => h0.1.eigenvalues_nonneg (J l))
  have hlam1 : ∑ J, lamJ J = 1 := by
    rw [hlamJ, sum_prod_pow N (fun i => hA0.eigenvalues i)]
    have : ∑ i, hA0.eigenvalues i = 1 := by
      have h := hA0.trace_eq_sum_eigenvalues
      rw [h0.2] at h
      have h' := congrArg Complex.re h
      simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h'
      exact h'.symm
    rw [this, one_pow]
  set err1 := ∑ J, lamJ J * (1 - k J)
  set err2 := (tprod (fun _ : Fin N => σ 0) * (1 - spec W'n p)).trace.re
  have hY : ∀ bb, Ub U bb * σ 0 * (Ub U bb)ᴴ = σ bb := by
    intro bb; fin_cases bb
    · simp [Ub]
    · simpa [Ub] using hU01
  have hYb : ∀ bb, Ub U bb * σb * (Ub U bb)ᴴ = (fun _ : Fin 2 => σb) bb := by
    intro bb; fin_cases bb
    · simp [Ub]
    · simpa [Ub] using hUσb
  have hper : ∀ c : C, (HolevoCQ.wordState σ N c.1 * D c).trace.re ≤
      a * b * (tprod (fun _ : Fin N => σb) * D c).trace.re + err1 + 2 * Real.sqrt err2 := by
    intro c
    set V := Vc U c.1
    have hV : Vᴴ * V = 1 := Vc_unit hU1 c.1
    set E := Vᴴ * D c * V
    have hE : E.PosSemidef := by
      have := (hD c).conjTranspose_mul_mul_same V
      exact this
    have hE1 : (1 - E).PosSemidef := by
      have := (one_sub_povm_psd D hD hD1 c).conjTranspose_mul_mul_same V
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV] at this
      exact this
    have hw : HolevoCQ.wordState σ N c.1 = V * tprod (fun _ : Fin N => σ 0) * Vᴴ := by
      rw [Vc_conj σ hY c.1]; rfl
    have hb' : V * tprod (fun _ : Fin N => σb) * Vᴴ = tprod (fun _ : Fin N => σb) := by
      rw [Vc_conj (fun _ => σb) hYb c.1]
    rw [hw, trace_conj_move]
    have hmb := main_bound hWn1 hWn2 hW'n1 hW'n2 lamJ muJ k p hlam0 hlam1 hk hp ha hb hka hpb hE hE1
    rw [← hρ, ← hσbn] at hmb
    have hσE : (tprod (fun _ : Fin N => σb) * E).trace = (tprod (fun _ : Fin N => σb) * D c).trace := by
      rw [← trace_conj_move, hb']
    rw [hσE] at hmb
    exact hmb
  have hsumD : ∑ c : C, (tprod (fun _ : Fin N => σb) * D c).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hD1, Matrix.mul_one, trace_tprod]
    simp [hσbtr]
  unfold decoderSuccess
  calc ∑ c : C, ((C.card : ℝ))⁻¹ * (HolevoCQ.wordState σ N c.1 * D c).trace.re
      ≤ ∑ c : C, ((C.card : ℝ))⁻¹ *
          (a * b * (tprod (fun _ : Fin N => σb) * D c).trace.re + err1 + 2 * Real.sqrt err2) := by
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_left (hper c) (by positivity)
    _ = ((C.card : ℝ))⁻¹ * (a * b) * (∑ c : C, (tprod (fun _ : Fin N => σb) * D c).trace.re)
          + (∑ _c : C, ((C.card : ℝ))⁻¹) * (err1 + 2 * Real.sqrt err2) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun c _ => by ring)
    _ ≤ a * b / C.card + err1 + 2 * Real.sqrt err2 := by
        rw [hsumD, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos C.card with h | h
        · simp [h]
          have : 0 ≤ err1 := Finset.sum_nonneg (fun J _ => mul_nonneg (hlam0 J)
            (by rcases hk J with h' | h' <;> rw [h'] <;> norm_num))
          positivity
        · have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
          rw [mul_inv_cancel₀ hc, div_eq_inv_mul]
          linarith

end SuccessBound

end T7

open T7 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Fin 2 → Matrix ι ι ℂ)
    (hσ : ∀ b, QAlgorithms.IsDensityMatrix (σ b)) (hsym : OutputSymmetric σ) :
    ∃ L : ℝ, 1 ≤ L ∧
      (∀ (n : ℕ) (C : Finset (Fin n → Fin 2)), 2 ≤ C.card → ∀ ε : ℝ, 0 < ε →
        ∀ D : C → Matrix (Fin n → ι) (Fin n → ι) ℂ, (∀ c, (D c).PosSemidef) → ∑ c, D c = 1 →
          decoderSuccess σ C D ≤
            (2 : ℝ) ^ (-((n : ℝ) * (rate C - holevoUniform σ - 2 * ε))) +
              4 * Real.exp (-(ε ^ 2 * n / L ^ 2))) ∧
      (∀ Δ : ℝ, 0 < Δ → ∀ (n : ℕ) (C : Finset (Fin n → Fin 2)), 2 ≤ C.card →
        Δ ≤ rate C - holevoUniform σ →
        ∀ D : C → Matrix (Fin n → ι) (Fin n → ι) ℂ, (∀ c, (D c).PosSemidef) → ∑ c, D c = 1 →
          decoderSuccess σ C D ≤
            (2 : ℝ) ^ (-((n : ℝ) * Δ / 2)) + 4 * Real.exp (-(Δ ^ 2 * n / (16 * L ^ 2)))) := by
  obtain ⟨U, hUmem, hU01, hU10⟩ := hsym
  rw [Matrix.star_eq_conjTranspose] at hU01 hU10
  have hU1 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hUmem
    rwa [Matrix.star_eq_conjTranspose] at this
  have hU2 : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hUmem
    rwa [Matrix.star_eq_conjTranspose] at this
  have h0 := hσ 0
  have h1 := hσ 1
  set σb := HolevoCQ.avgState σ (fun _ : Fin 2 => (1 / 2 : ℝ)) with hσbdef
  have hσb_eq : σb = (((1 / 2 : ℝ)) : ℂ) • σ 0 + (((1 / 2 : ℝ)) : ℂ) • σ 1 := by
    rw [hσbdef]; unfold HolevoCQ.avgState; rw [Fin.sum_univ_two]
  have hhalf : (0 : ℂ) ≤ (((1 / 2 : ℝ)) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  have hσb : σb.PosSemidef := by
    rw [hσb_eq]; exact (h0.1.smul hhalf).add (h1.1.smul hhalf)
  have hσbtr : σb.trace = 1 := by
    rw [hσb_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h0.2, h1.2]
    simp only [smul_eq_mul, mul_one]; push_cast; ring
  have hUσb : U * σb * Uᴴ = σb := by
    rw [hσb_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, hU01, hU10, add_comm]
  have hUσb' : Uᴴ * σb * U = σb := by
    conv_lhs => rw [← hUσb]
    rw [show Uᴴ * (U * σb * Uᴴ) * U = (Uᴴ * U) * σb * (Uᴴ * U) by simp only [Matrix.mul_assoc],
      hU1, Matrix.one_mul, Matrix.mul_one]
  -- eigen data
  set hA0 := h0.1.1 with hA0def
  set lam := hA0.eigenvalues with hlamdef
  set hAb := hσb.1 with hAbdef
  set mu := hAb.eigenvalues with hmudef
  set W' := (hAb.eigenvectorUnitary : Matrix ι ι ℂ) with hW'def
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => h0.1.eigenvalues_nonneg j
  have hmu0 : ∀ j, 0 ≤ mu j := fun j => hσb.eigenvalues_nonneg j
  have hlam1 : ∑ j, lam j = 1 := by
    have h := hA0.trace_eq_sum_eigenvalues
    rw [h0.2] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  have hmu1 : ∑ j, mu j = 1 := by
    have h := hAb.trace_eq_sum_eigenvalues
    rw [hσbtr] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  have hlam_le : ∀ j, lam j ≤ 1 := fun j => by
    rw [← hlam1]; exact Finset.single_le_sum (fun i _ => hlam0 i) (Finset.mem_univ j)
  have hmu_le : ∀ j, mu j ≤ 1 := fun j => by
    rw [← hmu1]; exact Finset.single_le_sum (fun i _ => hmu0 i) (Finset.mem_univ j)
  -- entropies
  set S0 := QAlgorithms.vnEntropy (σ 0) with hS0def
  set Sb := QAlgorithms.vnEntropy σb with hSbdef
  have hS0 : S0 = ∑ j, lam j * (-Real.logb 2 (lam j)) := vnEntropy_eq hA0
  have hSb : Sb = ∑ j, mu j * (-Real.logb 2 (mu j)) := vnEntropy_eq hAb
  have hS1 : QAlgorithms.vnEntropy (σ 1) = S0 := by
    rw [← hU01]; exact vnEntropy_unitary_conj hU1 hU2 hA0
  have hχ : holevoUniform σ = Sb - S0 := by
    unfold holevoUniform HolevoCQ.holevoChi
    rw [Fin.sum_univ_two, hS1]
    rw [← hσbdef]
    ring
  -- the distribution q
  set M0 := W'ᴴ * σ 0 * W' with hM0
  have hM0psd : M0.PosSemidef := by
    have := h0.1.conjTranspose_mul_mul_same W'
    exact this
  set q : ι → ℝ := fun j => (M0 j j).re with hqdef
  have hq0 : ∀ j, 0 ≤ q j := fun j => (RCLike.nonneg_iff.mp (hM0psd.diag_nonneg (i := j))).1
  have hqreal : ∀ j, (((q j : ℝ)) : ℂ) = M0 j j := fun j => hM0psd.1.coe_re_apply_self j
  have hq1 : ∑ j, q j = 1 := by
    have : M0.trace = (σ 0).trace := by
      rw [hM0, Matrix.trace_mul_cycle, eigU_mul_conj hAb, Matrix.one_mul]
    rw [h0.2] at this
    have h' := congrArg Complex.re this
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] at h'
    exact h'
  have hdiagb : ∀ j, (W'ᴴ * σb * W') j j = ((mu j : ℝ) : ℂ) := by
    intro j
    have hd : W'ᴴ * σb * W' = diagonal (fun i => ((mu i : ℝ) : ℂ)) := by
      conv_lhs => rw [herm_decomp hAb]
      rw [show W'ᴴ * (W' * diagonal (fun i => ((mu i : ℝ) : ℂ)) * W'ᴴ) * W'
          = (W'ᴴ * W') * diagonal (fun i => ((mu i : ℝ) : ℂ)) * (W'ᴴ * W') by
            simp only [Matrix.mul_assoc], eigU_conj_mul hAb, Matrix.one_mul, Matrix.mul_one]
    rw [hd, Matrix.diagonal_apply_eq]
  have hq_zero : ∀ j, mu j = 0 → q j = 0 := by
    intro j hj
    set M1 := W'ᴴ * σ 1 * W'
    have hM1psd : M1.PosSemidef := h1.1.conjTranspose_mul_mul_same W'
    have hr0 : 0 ≤ (M1 j j).re := (RCLike.nonneg_iff.mp (hM1psd.diag_nonneg (i := j))).1
    have hsum : (W'ᴴ * σb * W') j j = (((1 / 2 : ℝ)) : ℂ) * M0 j j + (((1 / 2 : ℝ)) : ℂ) * M1 j j := by
      rw [hσb_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]
    rw [hdiagb, hj] at hsum
    have h' := congrArg Complex.re hsum
    simp only [Complex.ofReal_zero, Complex.zero_re, Complex.add_re, Complex.re_ofReal_mul] at h'
    have : 0 ≤ q j := hq0 j
    simp only [hqdef] at this ⊢
    linarith
  have hq_mean : ∑ j, q j * (-Real.logb 2 (mu j)) = Sb := by
    set Lg := cfc (Real.logb 2) σb with hLg
    have hLgs : Lg = spec W' (fun j => Real.logb 2 (mu j)) := cfc_decomp hAb _
    have t0 : (Lg * σ 0).trace.re = ∑ j, Real.logb 2 (mu j) * q j := by
      rw [hLgs, trace_spec_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.re_ofReal_mul]
    have tb : (Lg * σb).trace.re = ∑ j, Real.logb 2 (mu j) * mu j := by
      rw [hLgs, trace_spec_mul, Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hdiagb, Complex.re_ofReal_mul, Complex.ofReal_re]
    have t1 : (Lg * σ 1).trace = (Lg * σ 0).trace := by
      have hc : Uᴴ * Lg * U = Lg := by
        have := cfc_unitary_conj (U := Uᴴ) (by rw [Matrix.conjTranspose_conjTranspose]; exact hU2)
          (by rw [Matrix.conjTranspose_conjTranspose]; exact hU1) hAb (Real.logb 2)
        rw [Matrix.conjTranspose_conjTranspose, hUσb'] at this
        exact this.symm
      rw [← hU01]
      calc (Lg * (U * σ 0 * Uᴴ)).trace = ((Lg * U * σ 0) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (Lg * U * σ 0)).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * Lg * U) * σ 0).trace := by simp only [Matrix.mul_assoc]
        _ = (Lg * σ 0).trace := by rw [hc]
    have tsplit : (Lg * σb).trace.re = (Lg * σ 0).trace.re := by
      rw [hσb_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, t1]
      simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      ring
    rw [hSb]
    have : ∑ j, Real.logb 2 (mu j) * q j = ∑ j, Real.logb 2 (mu j) * mu j := by
      rw [← t0, ← tb, tsplit]
    calc ∑ j, q j * (-Real.logb 2 (mu j)) = -∑ j, Real.logb 2 (mu j) * q j := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = -∑ j, Real.logb 2 (mu j) * mu j := by rw [this]
      _ = ∑ j, mu j * (-Real.logb 2 (mu j)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
  -- surprisal functions and the constant R
  set f : ι → ℝ := fun j => -Real.logb 2 (lam j) with hf
  set f' : ι → ℝ := fun j => -Real.logb 2 (mu j) with hf'
  set Rl := ∑ j, |Real.logb 2 (lam j)| with hRl
  set Rm := ∑ j, |Real.logb 2 (mu j)| with hRm
  have hRl0 : 0 ≤ Rl := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hRm0 : 0 ≤ Rm := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  set R := 1 + Rl + Rm with hR
  have hRpos : 0 < R := by linarith
  have hf0 : ∀ j, 0 ≤ f j := fun j => by
    simp only [hf]; linarith [Real.logb_nonpos (by norm_num : (1:ℝ) < 2) (hlam0 j) (hlam_le j)]
  have hf'0 : ∀ j, 0 ≤ f' j := fun j => by
    simp only [hf']; linarith [Real.logb_nonpos (by norm_num : (1:ℝ) < 2) (hmu0 j) (hmu_le j)]
  have hfR : ∀ j, f j ≤ Rl := fun j => by
    have h := Finset.single_le_sum (f := fun i => |Real.logb 2 (lam i)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    simp only [hf]
    exact le_trans (neg_le_abs _) h
  have hf'R : ∀ j, f' j ≤ Rm := fun j => by
    have h := Finset.single_le_sum (f := fun i => |Real.logb 2 (mu i)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    simp only [hf']
    exact le_trans (neg_le_abs _) h
  have hS0f : S0 = ∑ j, lam j * f j := hS0
  have hSbf : Sb = ∑ j, q j * f' j := hq_mean.symm
  have hS0range : 0 ≤ S0 ∧ S0 ≤ Rl := by
    constructor
    · rw [hS0f]; exact Finset.sum_nonneg (fun j _ => mul_nonneg (hlam0 j) (hf0 j))
    · rw [hS0f]
      calc ∑ j, lam j * f j ≤ ∑ j, lam j * Rl :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hfR j) (hlam0 j))
        _ = Rl := by rw [← Finset.sum_mul, hlam1, one_mul]
  have hSbrange : 0 ≤ Sb ∧ Sb ≤ Rm := by
    constructor
    · rw [hSbf]; exact Finset.sum_nonneg (fun j _ => mul_nonneg (hq0 j) (hf'0 j))
    · rw [hSbf]
      calc ∑ j, q j * f' j ≤ ∑ j, q j * Rm :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hf'R j) (hq0 j))
        _ = Rm := by rw [← Finset.sum_mul, hq1, one_mul]
  set g : ι → ℝ := fun j => S0 - f j with hg
  set g' : ι → ℝ := fun j => f' j - Sb with hg'
  have hgR : ∀ j, |g j| ≤ R := fun j => by
    simp only [hg]; rw [abs_le]; constructor <;> linarith [hf0 j, hfR j, hS0range.1, hS0range.2]
  have hg'R : ∀ j, |g' j| ≤ R := fun j => by
    simp only [hg']; rw [abs_le]; constructor <;> linarith [hf'0 j, hf'R j, hSbrange.1, hSbrange.2]
  have hgmean : ∑ j, lam j * g j = 0 := by
    simp only [hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1, one_mul]
    rw [← hS0f]; ring
  have hg'mean : ∑ j, q j * g' j = 0 := by
    simp only [hg', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]
    rw [← hSbf]; ring
  -- part 1 with L = 3R
  have part1 : ∀ (n : ℕ) (C : Finset (Fin n → Fin 2)), 2 ≤ C.card → ∀ ε : ℝ, 0 < ε →
      ∀ D : C → Matrix (Fin n → ι) (Fin n → ι) ℂ, (∀ c, (D c).PosSemidef) → ∑ c, D c = 1 →
        decoderSuccess σ C D ≤
          (2 : ℝ) ^ (-((n : ℝ) * (rate C - holevoUniform σ - 2 * ε))) +
            4 * Real.exp (-(ε ^ 2 * n / (3 * R) ^ 2)) := by
    intro n C hC ε hε D hD hD1
    have hn : n ≠ 0 := by
      rintro rfl
      have : C.card ≤ 1 := by
        calc C.card ≤ (Finset.univ : Finset (Fin 0 → Fin 2)).card := Finset.card_le_univ C
          _ = 1 := by simp
      omega
    set k : (Fin n → ι) → ℝ := fun J => if (n : ℝ) * (S0 - ε) ≤ ∑ l, f (J l) then 1 else 0
      with hkdef
    set p : (Fin n → ι) → ℝ := fun J =>
      if (∑ l, f' (J l) ≤ (n : ℝ) * (Sb + ε) ∧ ∀ l, 0 < mu (J l)) then 1 else 0 with hpdef
    set a := (2 : ℝ) ^ (-((n : ℝ) * (S0 - ε))) with ha
    set b := (2 : ℝ) ^ ((n : ℝ) * (Sb + ε)) with hb
    have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have hb0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
    have hk : ∀ J, k J = 0 ∨ k J = 1 := fun J => by
      simp only [hkdef]; split_ifs <;> simp
    have hp : ∀ J, p J = 0 ∨ p J = 1 := fun J => by
      simp only [hpdef]; split_ifs <;> simp
    have hpow : ∀ (J : Fin n → ι) (w : ι → ℝ), (∀ l, 0 < w (J l)) →
        ∏ l, w (J l) = (2 : ℝ) ^ (∑ l, Real.logb 2 (w (J l))) := by
      intro J w hw
      rw [Real.rpow_sum_of_pos (by norm_num)]
      refine Finset.prod_congr rfl (fun l _ => ?_)
      rw [Real.rpow_logb (by norm_num) (by norm_num) (hw l)]
    have hka : ∀ J, k J * (∏ l, lam (J l)) ≤ a * k J := by
      intro J
      simp only [hkdef]
      split_ifs with hJ
      · rw [one_mul, mul_one]
        by_cases hpos : ∀ l, 0 < lam (J l)
        · rw [hpow J lam hpos, ha]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : ∑ l, Real.logb 2 (lam (J l)) = -∑ l, f (J l) := by
            simp only [hf, Finset.sum_neg_distrib, neg_neg]
          rw [this]; linarith
        · push Not at hpos
          obtain ⟨l, hl⟩ := hpos
          have : lam (J l) = 0 := le_antisymm hl (hlam0 _)
          rw [Finset.prod_eq_zero (Finset.mem_univ l) this]
          exact ha0.le
      · simp
    have hpb : ∀ J, p J ≤ b * ∏ l, mu (J l) := by
      intro J
      simp only [hpdef]
      split_ifs with hJ
      · rw [hpow J mu hJ.2, hb, ← Real.rpow_add (by norm_num)]
        apply Real.one_le_rpow (by norm_num)
        have : ∑ l, Real.logb 2 (mu (J l)) = -∑ l, f' (J l) := by
          simp only [hf', Finset.sum_neg_distrib, neg_neg]
        rw [this]; linarith [hJ.1]
      · exact mul_nonneg hb0.le (Finset.prod_nonneg (fun l _ => hmu0 _))
    have hmain := success_bound σ h0 hU1 hU01 hUσb hσb hσbtr C D hD hD1 k p hk hp ha0.le hb0.le
      hka hpb
    -- error term 1
    have he1 : ∑ J, (∏ l, lam (J l)) * (1 - k J) ≤ Real.exp (-(n * ε ^ 2 / (4 * R ^ 2))) := by
      have hch := chernoff lam hlam0 hlam1 g hRpos hgR hgmean n hε
      refine le_trans (le_of_eq ?_) hch
      refine Finset.sum_congr rfl (fun J _ => ?_)
      have hsum : ∑ l, g (J l) = n * S0 - ∑ l, f (J l) := by
        simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      simp only [hkdef]
      rw [hsum]
      by_cases h : (n : ℝ) * (S0 - ε) ≤ ∑ l, f (J l)
      · rw [if_pos h, if_neg (by linarith)]; ring
      · rw [if_neg h, if_pos (by linarith [not_le.mp h])]; ring
    -- error term 2
    set W'n := tprod fun _ : Fin n => W' with hW'n
    have hW'n2 : W'n * W'nᴴ = 1 := tprod_unitary' (eigU_mul_conj hAb)
    have he2eq : (tprod (fun _ : Fin n => σ 0) * (1 - spec W'n p)).trace.re
        = ∑ J, (1 - p J) * ∏ l, q (J l) := by
      rw [← spec_one hW'n2, spec_sub, Matrix.trace_mul_comm, trace_spec_mul, Complex.re_sum]
      have hconj : W'nᴴ * tprod (fun _ : Fin n => σ 0) * W'n = tprod (fun _ : Fin n => M0) := by
        rw [hW'n, tprod_conjTranspose, tprod_mul, tprod_mul]
      rw [hconj]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [T7.tprod_apply]
      have : ∏ l, M0 (J l) (J l) = (((∏ l, q (J l)) : ℝ) : ℂ) := by
        push_cast
        exact Finset.prod_congr rfl (fun l _ => (hqreal (J l)).symm)
      rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
    have he2 : (tprod (fun _ : Fin n => σ 0) * (1 - spec W'n p)).trace.re
        ≤ Real.exp (-(n * ε ^ 2 / (4 * R ^ 2))) := by
      rw [he2eq]
      have hch := chernoff q hq0 hq1 g' hRpos hg'R hg'mean n hε
      refine le_trans (Finset.sum_le_sum (fun J _ => ?_)) hch
      have hsum : ∑ l, g' (J l) = ∑ l, f' (J l) - n * Sb := by
        simp only [hg', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hprod0 : 0 ≤ ∏ l, q (J l) := Finset.prod_nonneg (fun l _ => hq0 _)
      simp only [hpdef]
      rw [hsum]
      by_cases hP : (∑ l, f' (J l) ≤ (n : ℝ) * (Sb + ε) ∧ ∀ l, 0 < mu (J l))
      · rw [if_pos hP, sub_self, zero_mul]
        by_cases h : (n : ℝ) * ε < ∑ l, f' (J l) - n * Sb
        · rw [if_pos h]; exact hprod0
        · rw [if_neg h]
      · rw [if_neg hP, sub_zero, one_mul]
        by_cases hpos : ∀ l, 0 < mu (J l)
        · have hn' : ¬ (∑ l, f' (J l) ≤ (n : ℝ) * (Sb + ε)) := fun h => hP ⟨h, hpos⟩
          rw [if_pos (by linarith [not_le.mp hn'])]
        · push Not at hpos
          obtain ⟨l, hl⟩ := hpos
          have hmuz : mu (J l) = 0 := le_antisymm hl (hmu0 _)
          rw [Finset.prod_eq_zero (Finset.mem_univ l) (hq_zero _ hmuz)]
          by_cases h : (n : ℝ) * ε < ∑ l, f' (J l) - n * Sb
          · rw [if_pos h]
          · rw [if_neg h]
    -- numerics
    have hcardpos : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
    have hfirst : a * b / C.card = (2 : ℝ) ^ (-((n : ℝ) * (rate C - holevoUniform σ - 2 * ε))) := by
      have hlog : (2 : ℝ) ^ (Real.logb 2 (C.card : ℝ)) = C.card :=
        Real.rpow_logb (by norm_num) (by norm_num) hcardpos
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hexp : -((n : ℝ) * (rate C - holevoUniform σ - 2 * ε))
          = (-((n : ℝ) * (S0 - ε)) + (n : ℝ) * (Sb + ε)) - Real.logb 2 (C.card : ℝ) := by
        unfold rate
        rw [hχ]
        field_simp
        ring
      rw [hexp, Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), hlog]
    set e := Real.exp (-(n * ε ^ 2 / (4 * R ^ 2))) with he
    have hsqrt_e : Real.sqrt e = Real.exp (-(n * ε ^ 2 / (8 * R ^ 2))) := by
      rw [he, ← Real.exp_half]; congr 1; ring
    have hR2 : 0 < R ^ 2 := by positivity
    have hcmp1 : Real.exp (-(n * ε ^ 2 / (8 * R ^ 2))) ≤ Real.exp (-(ε ^ 2 * n / (3 * R) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have h1' : ε ^ 2 * n / (3 * R) ^ 2 = (n * ε ^ 2) / (9 * R ^ 2) := by ring
      rw [h1']
      apply neg_le_neg
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    have hcmp2 : e ≤ Real.exp (-(n * ε ^ 2 / (8 * R ^ 2))) := by
      rw [he]
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    have hsq : Real.sqrt ((tprod (fun _ : Fin n => σ 0) * (1 - spec W'n p)).trace.re)
        ≤ Real.sqrt e := Real.sqrt_le_sqrt he2
    rw [hsqrt_e] at hsq
    have hfin : decoderSuccess σ C D ≤ a * b / C.card + ∑ J, (∏ l, lam (J l)) * (1 - k J)
        + 2 * Real.sqrt ((tprod (fun _ : Fin n => σ 0) * (1 - spec W'n p)).trace.re) := hmain
    rw [hfirst] at hfin
    have hepos := Real.exp_pos (-(ε ^ 2 * n / (3 * R) ^ 2))
    linarith [hfin, he1, hsq, hcmp1, hcmp2]
  refine ⟨3 * R, by linarith, part1, ?_⟩
  intro Δ hΔ n C hC hgap D hD hD1
  have h := part1 n C hC (Δ / 4) (by linarith) D hD hD1
  have hpow : (2 : ℝ) ^ (-((n : ℝ) * (rate C - holevoUniform σ - 2 * (Δ / 4))))
      ≤ (2 : ℝ) ^ (-((n : ℝ) * Δ / 2)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hexp : (Δ / 4) ^ 2 * n / (3 * R) ^ 2 = Δ ^ 2 * n / (16 * (3 * R) ^ 2) := by ring
  rw [hexp] at h
  linarith
