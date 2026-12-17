-- Prove2me | solution 1 for SharpQMix.eq_17_19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:28:29.879484+00:00
-- url     : https://prove2.me/submissions/3845c3bf-b98d-49a7-a445-c70941f3d947

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_9f.hex_09.Def_SharpQMix_Family17
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

set_option linter.unusedSimpArgs false

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

open SharpQMix

namespace SQM1719

/-- `diagonal` as a star-algebra homomorphism. -/
noncomputable def diagStarAlgHom (n : Type) [Fintype n] [DecidableEq n] :
    (n → ℂ) →⋆ₐ[ℂ] Matrix n n ℂ where
  toAlgHom := Matrix.diagonalAlgHom ℂ
  map_star' x := by
    show Matrix.diagonal (star x) = star (Matrix.diagonal x)
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]

/-- Functional calculus of a real diagonal matrix (the argument of the platform theorem
`QEC.Semantics.FiniteMatrixEntropy.cfc_diagonal`). -/
lemma cfc_diag {n : Type} [Fintype n] [DecidableEq n] (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i => (d i : ℂ)) = Matrix.diagonal fun i => (f (d i) : ℂ) := by
  let _ : ContinuousFunctionalCalculus ℂ (n → ℂ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  let _ : ContinuousFunctionalCalculus ℝ (n → ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let _ : ContinuousFunctionalCalculus ℂ ℂ IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  let _ : ContinuousFunctionalCalculus ℝ ℂ IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let a : n → ℂ := fun i => (d i : ℂ)
  let phi : (n → ℂ) →⋆ₐ[ℂ] Matrix n n ℂ := diagStarAlgHom n
  have hphi : Continuous phi := by
    change Continuous (fun x : n → ℂ => Matrix.diagonal x)
    exact continuous_id.matrix_diagonal
  have ha : IsSelfAdjoint a := by
    change star a = a
    ext i
    simp [a]
  have hphia : IsSelfAdjoint (phi a) := by
    dsimp [phi, diagStarAlgHom, a]
    change (Matrix.diagonal fun i => (d i : ℂ)).IsHermitian
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mp (by simp)
  have hspectrum : (spectrum ℝ a).Finite := by
    rw [Pi.spectrum_eq]
    apply Set.finite_iUnion
    intro i
    refine (Set.finite_singleton (d i)).subset ?_
    intro x hx
    have hx' := CFC.spectrum_algebraMap_subset (A := ℂ) (d i) hx
    simpa [a] using hx'
  have hcontinuity : ContinuousOn f (spectrum ℝ a) := hspectrum.continuousOn f
  have hunion : (⋃ i, spectrum ℝ (a i)).Finite := by
    rw [← Pi.spectrum_eq]
    exact hspectrum
  have hmap := phi.map_cfc f a hcontinuity hphi ha hphia
  calc
    cfc f (Matrix.diagonal fun i => (d i : ℂ)) = phi (cfc f a) := by
      simpa [phi, diagStarAlgHom, a] using hmap.symm
    _ = phi (fun i => cfc f (a i)) := by
      rw [cfc_map_pi (R := ℝ) (S := ℂ) (A := fun _ : n => ℂ)
        (p := IsSelfAdjoint) (q := fun _ => IsSelfAdjoint) f a
        (hf := hunion.continuousOn f) (ha := ha) (ha' := by
        intro i
        change IsSelfAdjoint (a i)
        exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mp (by simp [a]))]
    _ = Matrix.diagonal fun i => (f (d i) : ℂ) := by
      change Matrix.diagonal (fun i => cfc f (a i)) = _
      congr 1
      funext i
      simpa [a] using (cfc_algebraMap (p := IsSelfAdjoint) (A := ℂ) (R := ℝ) (d i) f)

lemma comm_generic (a b c d l0 l1 : ℂ) :
    SharpQMix.comm (Matrix.of ![![a, b], ![c, d]]) (Matrix.diagonal ![l0, l1]) =
      Matrix.of ![![0, b * (l1 - l0)], ![c * (l0 - l1), 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SharpQMix.comm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.vecMul_diagonal] <;> ring

lemma CC_generic (r : ℝ) :
    (Matrix.of ![![0, -(r : ℂ)], ![(r : ℂ), 0]])ᴴ * Matrix.of ![![0, -(r : ℂ)], ![(r : ℂ), 0]] =
      ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.conj_ofReal]
  all_goals ring

lemma trace_sqrt_generic (r : ℝ) (hr0 : 0 ≤ r) :
    (Matrix.trace (CFC.sqrt (((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))).re = 2 * r := by
  have hsq : CFC.sqrt (((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply CFC.sqrt_unique
    · rw [smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul, sq]
    · rw [Matrix.nonneg_iff_posSemidef]
      exact Matrix.PosSemidef.one.smul (by exact_mod_cast hr0)
  rw [hsq, Matrix.trace_smul, Matrix.trace_one]
  simp [Fintype.card_fin]
  ring


section Fixed

variable (ε : ℝ)

/-- Shorthands for the square roots in (17). -/
noncomputable def ra : ℝ := Real.sqrt (1 - ε / 2)
noncomputable def rb : ℝ := Real.sqrt (ε / 2)
noncomputable def rc : ℝ := Real.sqrt (sEps ε)
noncomputable def rd : ℝ := Real.sqrt (1 - sEps ε)

lemma s_pos (h0 : 0 < ε) (h1 : ε < 2 / 3) : 0 < sEps ε := by
  unfold sEps; apply div_pos h0; linarith

lemma s_lt_one (h0 : 0 < ε) (h1 : ε < 2 / 3) : sEps ε < 1 := by
  unfold sEps; rw [div_lt_one (by linarith)]; linarith

lemma s_mul (h0 : 0 < ε) (h1 : ε < 2 / 3) : sEps ε * (1 - ε) = ε / 2 := by
  have hne : (1 : ℝ) - ε ≠ 0 := by intro h; linarith
  unfold sEps; field_simp

lemma ra_sq (h0 : 0 < ε) (h1 : ε < 2 / 3) : ra ε * ra ε = 1 - ε / 2 :=
  Real.mul_self_sqrt (by linarith)
lemma rb_sq (h0 : 0 < ε) (h1 : ε < 2 / 3) : rb ε * rb ε = ε / 2 :=
  Real.mul_self_sqrt (by linarith)
lemma rc_sq (h0 : 0 < ε) (h1 : ε < 2 / 3) : rc ε * rc ε = sEps ε :=
  Real.mul_self_sqrt (s_pos ε h0 h1).le
lemma rd_sq (h0 : 0 < ε) (h1 : ε < 2 / 3) : rd ε * rd ε = 1 - sEps ε :=
  Real.mul_self_sqrt (by linarith [s_lt_one ε h0 h1])

lemma ra_pos (h0 : 0 < ε) (h1 : ε < 2 / 3) : 0 < ra ε := Real.sqrt_pos.mpr (by linarith)
lemma rb_pos (h0 : 0 < ε) (h1 : ε < 2 / 3) : 0 < rb ε := Real.sqrt_pos.mpr (by linarith)
lemma rc_pos (h0 : 0 < ε) (h1 : ε < 2 / 3) : 0 < rc ε := Real.sqrt_pos.mpr (s_pos ε h0 h1)
lemma rd_pos (h0 : 0 < ε) (h1 : ε < 2 / 3) : 0 < rd ε :=
  Real.sqrt_pos.mpr (by linarith [s_lt_one ε h0 h1])

/-- `A_ε = |w⟩⟨w|` with `w = B^{1/2} v`. -/
lemma hA_vec : Aeps ε = Matrix.vecMulVec ![((ra ε * rc ε : ℝ) : ℂ), ((rb ε * rd ε : ℝ) : ℂ)]
    (star ![((ra ε * rc ε : ℝ) : ℂ), ((rb ε * rd ε : ℝ) : ℂ)]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Aeps, BepsSqrt, veps, ra, rb, rc, rd, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.isValue, if_true, if_false, mul_zero, zero_mul,
      add_zero, zero_add, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ite_true, ite_false,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one] <;>
    · push_cast
      ring

lemma hB_eq : Beps ε = Matrix.diagonal (fun i => ((![1 - ε / 2, ε / 2] i : ℝ) : ℂ)) := by
  unfold Beps
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `B_ε - A_ε = |w'⟩⟨w'|` with `w' = B^{1/2} v^⊥`. -/
lemma hBA_vec (h0 : 0 < ε) (h1 : ε < 2 / 3) :
    Beps ε - Aeps ε = Matrix.vecMulVec ![((ra ε * rd ε : ℝ) : ℂ), ((-(rb ε * rc ε) : ℝ) : ℂ)]
      (star ![((ra ε * rd ε : ℝ) : ℂ), ((-(rb ε * rc ε) : ℝ) : ℂ)]) := by
  have ha := ra_sq ε h0 h1
  have hb := rb_sq ε h0 h1
  have hc := rc_sq ε h0 h1
  have hd := rd_sq ε h0 h1
  rw [hA_vec, hB_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.diagonal_apply, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.isValue, if_true, if_false, Fin.zero_eta,
      Fin.mk_one, one_ne_zero, zero_ne_one, ite_true, ite_false, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero] <;>
    norm_cast
  · linear_combination (-1 : ℝ) * ha - (ra ε * ra ε) * hc - (ra ε * ra ε) * hd
  · ring
  · ring
  · linear_combination (-1 : ℝ) * hb - (rb ε * rb ε) * hd - (rb ε * rb ε) * hc

lemma trB : (Beps ε).trace = 1 := by
  rw [hB_eq]
  simp [Matrix.trace_diagonal, Fin.sum_univ_two]

lemma trA (h0 : 0 < ε) (h1 : ε < 2 / 3) : (Aeps ε).trace = (ε : ℂ) := by
  have ha := ra_sq ε h0 h1
  have hb := rb_sq ε h0 h1
  have hc := rc_sq ε h0 h1
  have hd := rd_sq ε h0 h1
  have hs := s_mul ε h0 h1
  rw [hA_vec]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  norm_cast
  linear_combination (rc ε * rc ε) * ha + (1 - ε / 2) * hc + (rd ε * rd ε) * hb + (ε / 2) * hd + hs

lemma vBv (h0 : 0 < ε) (h1 : ε < 2 / 3) :
    star (veps ε) ⬝ᵥ (Beps ε *ᵥ veps ε) = (ε : ℂ) := by
  have hc := rc_sq ε h0 h1
  have hd := rd_sq ε h0 h1
  have hs := s_mul ε h0 h1
  rw [hB_eq]
  simp only [veps, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  norm_cast
  simp only [rc, rd] at hc hd
  linear_combination (1 - ε / 2) * hc + (ε / 2) * hd + hs


lemma hL : matLog (Beps ε) =
    Matrix.diagonal ![((Real.log (1 - ε / 2) : ℝ) : ℂ), ((Real.log (ε / 2) : ℝ) : ℂ)] := by
  rw [matLog, hB_eq, cfc_diag]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma comm_diag_entry (A : Matrix (Fin 2) (Fin 2) ℂ) (l : Fin 2 → ℂ) (i j : Fin 2) :
    SharpQMix.comm A (Matrix.diagonal l) i j = A i j * (l j - l i) := by
  simp only [SharpQMix.comm, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

lemma A01 : Aeps ε 0 1 = ((ra ε * rc ε * (rb ε * rd ε) : ℝ) : ℂ) := by
  rw [hA_vec]
  simp [Matrix.vecMulVec_apply, Complex.conj_ofReal]

lemma A10 : Aeps ε 1 0 = ((ra ε * rc ε * (rb ε * rd ε) : ℝ) : ℂ) := by
  rw [hA_vec]
  simp [Matrix.vecMulVec_apply, Complex.conj_ofReal]
  ring

lemma logdiff (h0 : 0 < ε) (h1 : ε < 2 / 3) :
    Real.log (1 - ε / 2) - Real.log (ε / 2) = Real.log ((2 - ε) / ε) := by
  rw [← Real.log_div (by linarith) (by linarith)]
  congr 1
  field_simp

/-- The commutator, explicitly. -/
lemma hcomm (h0 : 0 < ε) (h1 : ε < 2 / 3) :
    SharpQMix.comm (Aeps ε) (matLog (Beps ε)) =
      Matrix.of ![![0, -((ra ε * rc ε * (rb ε * rd ε) * Real.log ((2 - ε) / ε) : ℝ) : ℂ)],
        ![((ra ε * rc ε * (rb ε * rd ε) * Real.log ((2 - ε) / ε) : ℝ) : ℂ), 0]] := by
  rw [hL]
  ext i j
  rw [comm_diag_entry]
  have hld := logdiff ε h0 h1
  fin_cases i <;> fin_cases j
  · simp
  · simp only [A01, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    rw [← hld]
    push_cast
    ring
  · simp only [A10, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    rw [← hld]
    push_cast
    ring
  · simp

lemma r_nonneg (h0 : 0 < ε) (h1 : ε < 2 / 3) :
    0 ≤ ra ε * rc ε * (rb ε * rd ε) * Real.log ((2 - ε) / ε) := by
  have h2 : 1 ≤ (2 - ε) / ε := by rw [le_div_iff₀ h0]; linarith
  have := Real.log_nonneg h2
  have := ra_pos ε h0 h1
  have := rb_pos ε h0 h1
  have := rc_pos ε h0 h1
  have := rd_pos ε h0 h1
  positivity

lemma traceNorm_eq (h0 : 0 < ε) (h1 : ε < 2 / 3) :
    WildeQIT.traceNorm (SharpQMix.comm (Aeps ε) (matLog (Beps ε))) =
      2 * (ra ε * rc ε * (rb ε * rd ε)) * Real.log ((2 - ε) / ε) := by
  unfold WildeQIT.traceNorm
  rw [hcomm ε h0 h1, CC_generic, trace_sqrt_generic _ (r_nonneg ε h0 h1)]
  ring

lemma prod_eq (h0 : 0 < ε) (h1 : ε < 2 / 3) :
    ra ε * rc ε * (rb ε * rd ε) = ε * Real.sqrt ((2 - ε) * (2 - 3 * ε)) / (4 * (1 - ε)) := by
  have ha := ra_sq ε h0 h1
  have hb := rb_sq ε h0 h1
  have hc := rc_sq ε h0 h1
  have hd := rd_sq ε h0 h1
  have hX : 0 ≤ (2 - ε) * (2 - 3 * ε) := by nlinarith
  have hsq := Real.mul_self_sqrt hX
  have hne : (1 : ℝ) - ε ≠ 0 := by intro h; linarith
  have hlhs : 0 ≤ ra ε * rc ε * (rb ε * rd ε) := by
    have := ra_pos ε h0 h1
    have := rb_pos ε h0 h1
    have := rc_pos ε h0 h1
    have := rd_pos ε h0 h1
    positivity
  have hrhs : 0 ≤ ε * Real.sqrt ((2 - ε) * (2 - 3 * ε)) / (4 * (1 - ε)) := by
    apply div_nonneg (mul_nonneg h0.le (Real.sqrt_nonneg _))
    linarith
  have hsq2 : (ra ε * rc ε * (rb ε * rd ε)) ^ 2 =
      (ε * Real.sqrt ((2 - ε) * (2 - 3 * ε)) / (4 * (1 - ε))) ^ 2 := by
    have e1 : (ra ε * rc ε * (rb ε * rd ε)) ^ 2 =
        (ra ε * ra ε) * (rc ε * rc ε) * ((rb ε * rb ε) * (rd ε * rd ε)) := by ring
    rw [e1, ha, hb, hc, hd, div_pow, mul_pow, sq (Real.sqrt _), hsq]
    unfold sEps
    field_simp
    ring
  have := congrArg Real.sqrt hsq2
  rwa [Real.sqrt_sq hlhs, Real.sqrt_sq hrhs] at this

lemma rank_one_of (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) (hM : M = vecMulVec u v)
    (h00 : M 0 0 ≠ 0) : M.rank = 1 := by
  apply le_antisymm
  · rw [hM]; exact Matrix.rank_vecMulVec_le u v
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    unfold Matrix.rank at h0
    rw [Submodule.finrank_eq_zero] at h0
    have hmem : M *ᵥ Pi.single 0 1 ∈ LinearMap.range M.mulVecLin := ⟨Pi.single 0 1, rfl⟩
    rw [h0, Submodule.mem_bot] at hmem
    have h2 := congrFun hmem 0
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Fin.sum_univ_two] at h2
    exact h00 h2

lemma smul_vmv (t : ℂ) (u : Fin 2 → ℂ) :
    t • vecMulVec u (star u) = vecMulVec (t • u) (star u) := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_assoc]

lemma densA (h0 : 0 < ε) (h1 : ε < 2 / 3) :
    IsDensity (((ε⁻¹ : ℝ) : ℂ) • Aeps ε) ∧ (((ε⁻¹ : ℝ) : ℂ) • Aeps ε).rank = 1 := by
  have hpsd : (Aeps ε).PosSemidef := by
    rw [hA_vec]; exact Matrix.posSemidef_vecMulVec_self_star _
  have hc0 : (0 : ℂ) ≤ ((ε⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr h0.le)
  refine ⟨⟨hpsd.smul hc0, ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, trA ε h0 h1, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ h0.ne', Complex.ofReal_one]
  · apply rank_one_of _ _ _ (by rw [hA_vec, smul_vmv])
    rw [Matrix.smul_apply, hA_vec]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.cons_val_zero, smul_eq_mul]
    have := ra_pos ε h0 h1
    have := rc_pos ε h0 h1
    have hne : ε⁻¹ * (ra ε * rc ε * (ra ε * rc ε)) ≠ 0 := by positivity
    exact_mod_cast hne

lemma densBA (h0 : 0 < ε) (h1 : ε < 2 / 3) :
    IsDensity ((((1 - ε)⁻¹ : ℝ) : ℂ) • (Beps ε - Aeps ε)) ∧
      ((((1 - ε)⁻¹ : ℝ) : ℂ) • (Beps ε - Aeps ε)).rank = 1 := by
  have hpsd : (Beps ε - Aeps ε).PosSemidef := by
    rw [hBA_vec ε h0 h1]; exact Matrix.posSemidef_vecMulVec_self_star _
  have h1e : 0 < 1 - ε := by linarith
  have hc0 : (0 : ℂ) ≤ (((1 - ε)⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr h1e.le)
  refine ⟨⟨hpsd.smul hc0, ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, Matrix.trace_sub, trA ε h0 h1, trB, smul_eq_mul,
      show (1 : ℂ) - (ε : ℂ) = ((1 - ε : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
      inv_mul_cancel₀ h1e.ne', Complex.ofReal_one]
  · apply rank_one_of _ _ _ (by rw [hBA_vec ε h0 h1, smul_vmv])
    rw [Matrix.smul_apply, hBA_vec ε h0 h1]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.cons_val_zero, smul_eq_mul]
    have := ra_pos ε h0 h1
    have := rd_pos ε h0 h1
    have hne : (1 - ε)⁻¹ * (ra ε * rd ε * (ra ε * rd ε)) ≠ 0 := by positivity
    exact_mod_cast hne

end Fixed

lemma neglog_tendsto : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

lemma inv_neglog_tendsto : Tendsto (fun ε : ℝ => (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp neglog_tendsto

lemma f1_tendsto : Tendsto (fun ε : ℝ => Real.sqrt ((2 - ε) * (2 - 3 * ε)) / (2 * (1 - ε)))
    (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun ε : ℝ => Real.sqrt ((2 - ε) * (2 - 3 * ε))) := by fun_prop
  have hc2 : Continuous (fun ε : ℝ => 2 * (1 - ε)) := by fun_prop
  have h := ((hc.tendsto 0).div (hc2.tendsto 0) (by norm_num)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hv : Real.sqrt ((2 - 0) * (2 - 3 * 0)) / (2 * (1 - 0)) = (1 : ℝ) := by
    rw [show ((2 : ℝ) - 0) * (2 - 3 * 0) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hv] at h
  exact h

lemma f2_tendsto : Tendsto (fun ε : ℝ => 1 + Real.log (2 - ε) * (-Real.log ε)⁻¹)
    (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun ε : ℝ => 2 - ε) (𝓝 0) (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  have h1' : Tendsto (fun ε : ℝ => Real.log (2 - ε)) (𝓝 0) (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp h0
  have h1 : Tendsto (fun ε : ℝ => Real.log (2 - ε)) (𝓝[>] 0) (𝓝 (Real.log 2)) :=
    h1'.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h2 := h1.mul inv_neglog_tendsto
  rw [mul_zero] at h2
  have h3 := h2.const_add 1
  rw [add_zero] at h3
  exact h3

lemma limA : Tendsto (fun ε : ℝ => WildeQIT.traceNorm (SharpQMix.comm (Aeps ε) (matLog (Beps ε))) /
    (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 1) := by
  have h := f1_tendsto.mul f2_tendsto
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2 / 3)] with ε hε
  obtain ⟨h0, h1⟩ := hε
  rw [traceNorm_eq ε h0 h1, prod_eq ε h0 h1]
  have hlog : Real.log ε < 0 := Real.log_neg h0 (by linarith)
  have hlne : Real.log ε ≠ 0 := hlog.ne
  have hne1 : (1 : ℝ) - ε ≠ 0 := by intro h; linarith
  have hl1 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have hl2 : Real.log ((2 - ε) / ε) = Real.log (2 - ε) - Real.log ε :=
    Real.log_div (by linarith) h0.ne'
  rw [hl1, hl2]
  field_simp
  ring

lemma loginv_tendsto : Tendsto (fun ε : ℝ => (Real.log ε⁻¹)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have : (fun ε : ℝ => (Real.log ε⁻¹)⁻¹) = fun ε : ℝ => (-Real.log ε)⁻¹ := by
    funext ε; rw [Real.log_inv]
  rw [this]; exact inv_neglog_tendsto

lemma limB : Tendsto (fun ε : ℝ => Real.binEntropy ε / (ε * Real.log (1 / ε))) (𝓝[>] 0)
    (𝓝 1) := by
  have hg : Tendsto (fun ε : ℝ => (1 - ε) * Real.log (1 - ε)⁻¹ / (ε * Real.log ε⁻¹)) (𝓝[>] 0)
      (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds loginv_tendsto
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      obtain ⟨h0, h1⟩ := hε
      apply div_nonneg
      · apply mul_nonneg (by linarith)
        apply Real.log_nonneg
        rw [one_le_inv₀ (by linarith)]; linarith
      · apply mul_nonneg h0.le
        apply Real.log_nonneg; rw [one_le_inv₀ h0]; linarith
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      obtain ⟨h0, h1⟩ := hε
      have hLpos : 0 < Real.log ε⁻¹ := Real.log_pos (by rw [one_lt_inv₀ h0]; exact h1)
      have hD : 0 < ε * Real.log ε⁻¹ := mul_pos h0 hLpos
      have h1e : 0 < 1 - ε := by linarith
      have hN : (1 - ε) * Real.log (1 - ε)⁻¹ ≤ ε := by
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1e)
        calc (1 - ε) * Real.log (1 - ε)⁻¹ ≤ (1 - ε) * ((1 - ε)⁻¹ - 1) :=
              mul_le_mul_of_nonneg_left this h1e.le
          _ = ε := by field_simp; ring
      rw [div_le_iff₀ hD]
      have : (Real.log ε⁻¹)⁻¹ * (ε * Real.log ε⁻¹) = ε := by
        rw [mul_comm ε, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
      linarith
  have h2 := hg.const_add 1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  obtain ⟨h0, h1⟩ := hε
  have hLpos : 0 < Real.log ε⁻¹ := Real.log_pos (by rw [one_lt_inv₀ h0]; exact h1)
  have hD : ε * Real.log ε⁻¹ ≠ 0 := (mul_pos h0 hLpos).ne'
  have hL' : Real.log ε⁻¹ ≠ 0 := hLpos.ne'
  unfold Real.binEntropy
  rw [one_div, add_div, div_self hD]

lemma limC : Tendsto (fun ε : ℝ => WildeQIT.traceNorm (SharpQMix.comm (Aeps ε) (matLog (Beps ε))) /
    Real.binEntropy ε) (𝓝[>] 0) (𝓝 1) := by
  have h := limA.div limB one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  obtain ⟨h0, h1⟩ := hε
  have hLpos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_div, one_lt_inv₀ h0]; exact h1)
  have hx : ε * Real.log (1 / ε) ≠ 0 := (mul_pos h0 hLpos).ne'
  exact div_div_div_cancel_right₀ hx _ _

end SQM1719

open SQM1719 in
/-- **Eqs. (17)–(19)** (arXiv:2609.39814v1, pp. 2–3), the optimality family. For every
`0 < ε < 2/3`: `s_ε ∈ (0, 1)`; `0 ≤ A_ε ≤ B_ε`; `Tr B_ε = 1`; `Tr A_ε = ⟨v_ε, B_ε v_ε⟩ = ε`; the
commutator `[A_ε, log B_ε]` has zero diagonal and trace norm `2 |(A_ε)₁₂| log((2 − ε)/ε)`, explicitly
`ε √((2 − ε)(2 − 3ε)) / (2(1 − ε)) · log((2 − ε)/ε)` (18); and `ρ_ε = A_ε / ε`,
`σ_ε = (B_ε − A_ε)/(1 − ε)` are pure states (rank-one density matrices). As `ε → 0⁺`, both (18) and
`h₂(ε)` are asymptotic to `ε log(1/ε)`, and `‖[A_ε, log B_ε]‖₁ / h₂(ε) → 1` (19). -/
theorem solution :
    (∀ ε : ℝ, 0 < ε → ε < 2 / 3 →
      sEps ε ∈ Set.Ioo 0 1 ∧
      (Aeps ε).PosSemidef ∧ (Beps ε - Aeps ε).PosSemidef ∧
      (Beps ε).trace = 1 ∧
      (Aeps ε).trace = (ε : ℂ) ∧ star (veps ε) ⬝ᵥ (Beps ε *ᵥ veps ε) = (ε : ℂ) ∧
      comm (Aeps ε) (matLog (Beps ε)) 0 0 = 0 ∧ comm (Aeps ε) (matLog (Beps ε)) 1 1 = 0 ∧
      WildeQIT.traceNorm (comm (Aeps ε) (matLog (Beps ε))) =
        2 * ‖Aeps ε 0 1‖ * Real.log ((2 - ε) / ε) ∧
      WildeQIT.traceNorm (comm (Aeps ε) (matLog (Beps ε))) =
        ε * Real.sqrt ((2 - ε) * (2 - 3 * ε)) / (2 * (1 - ε)) * Real.log ((2 - ε) / ε) ∧
      IsDensity (((ε⁻¹ : ℝ) : ℂ) • Aeps ε) ∧ (((ε⁻¹ : ℝ) : ℂ) • Aeps ε).rank = 1 ∧
      IsDensity ((((1 - ε)⁻¹ : ℝ) : ℂ) • (Beps ε - Aeps ε)) ∧
        ((((1 - ε)⁻¹ : ℝ) : ℂ) • (Beps ε - Aeps ε)).rank = 1) ∧
    Tendsto (fun ε : ℝ => WildeQIT.traceNorm (comm (Aeps ε) (matLog (Beps ε))) /
        (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε : ℝ => Real.binEntropy ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε : ℝ => WildeQIT.traceNorm (comm (Aeps ε) (matLog (Beps ε))) /
        Real.binEntropy ε) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨?_, limA, limB, limC⟩
  intro ε h0 h1
  have hT := traceNorm_eq ε h0 h1
  have hP := prod_eq ε h0 h1
  have hA01n : ‖Aeps ε 0 1‖ = ra ε * rc ε * (rb ε * rd ε) := by
    rw [A01, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have := ra_pos ε h0 h1
    have := rb_pos ε h0 h1
    have := rc_pos ε h0 h1
    have := rd_pos ε h0 h1
    positivity
  have hc := hcomm ε h0 h1
  refine ⟨⟨s_pos ε h0 h1, s_lt_one ε h0 h1⟩, ?_, ?_, trB ε, trA ε h0 h1, vBv ε h0 h1, ?_, ?_, ?_,
    ?_, (densA ε h0 h1).1, (densA ε h0 h1).2, (densBA ε h0 h1).1, (densBA ε h0 h1).2⟩
  · rw [hA_vec]; exact Matrix.posSemidef_vecMulVec_self_star _
  · rw [hBA_vec ε h0 h1]; exact Matrix.posSemidef_vecMulVec_self_star _
  · rw [hc]; simp
  · rw [hc]; simp
  · rw [hT, hA01n]
  · rw [hT, hP]
    have hne : (1 : ℝ) - ε ≠ 0 := by intro h; linarith
    field_simp
    ring
