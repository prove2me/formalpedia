-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P09.randomness_finite_regularized
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:49:45.269889+00:00
-- url     : https://prove2.me/submissions/07e0fc5f-76d6-455a-9c69-114d3d433985

import Definitions.hex_f9.hex_07.Def_QAlgorithms_Papers_Independent_Dependency50_P09
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg
import Theorems.hex_fc.hex_dc.Thm_QuantumChannel_isCompletelyPositive_sum_krausTerm
import Theorems.hex_d1.hex_19.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone

noncomputable section

/-! ## Data processing for the matrix sandwiched divergence -/

section SandwichedDPILemmas

open scoped Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace PointFeedback

abbrev Mat (I : Type) := Matrix I I ℂ
def tr {I : Type} [Fintype I] (X : Mat I) : ℝ := X.trace.re
abbrev Dominates {I : Type} [Fintype I] [DecidableEq I] (Y X : Mat I) := SupportIncluded X Y
private abbrev spectralPower {I : Type} [Fintype I] [DecidableEq I] := @supportPower I _ _
def sandwich {I : Type} [Fintype I] [DecidableEq I] (a : ℝ) (X Y : Mat I) : Mat I :=
  spectralPower Y ((1 - a) / (2 * a)) * X * spectralPower Y ((1 - a) / (2 * a))
def rawTrace {I : Type} [Fintype I] [DecidableEq I] (a : ℝ) (X Y : Mat I) : ℝ :=
  tr (spectralPower (sandwich a X Y) a)

theorem channel_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {E : Superop I J} (hE : IsChannel E) (X : Mat I) : (E X).trace = X.trace := by
  obtain ⟨m, K, hK, happly⟩ := hE
  change ∑ j, (K j)ᴴ * K j = 1 at hK
  rw [happly, krausApply]
  simp only [Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_comm (K _ * X), ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul]

theorem channel_psd {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {E : Superop I J} (hE : IsChannel E) {X : Mat I} (hX : X.PosSemidef) :
    (E X).PosSemidef := by
  obtain ⟨m, K, _, happly⟩ := hE
  rw [happly, krausApply]
  exact Matrix.posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same (K k)

private theorem spectralPower_eq_rpow {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) {t : ℝ} (ht : t ≠ 0) : spectralPower X t = CFC.rpow X t := by
  unfold spectralPower supportPower
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hX.nonneg]
  apply cfc_congr
  intro x _
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow ht]
  · simp [hx]

theorem spectralPower_psd {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) (t : ℝ) : (spectralPower X t).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  rw [hX.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (hX.eigenvalues_nonneg i) _

-- A nonzero spectral power vanishes on exactly the same eigenspaces as the input.
private theorem spectralPower_mulVec_eq_zero_iff {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) {t : ℝ} (ht : t ≠ 0) (v : I → ℂ) :
    spectralPower X t *ᵥ v = 0 ↔ X *ᵥ v = 0 := by
  let U := hX.1.eigenvectorUnitary
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x ^ t
  have hspec : X = (U : Mat I) * diagonal (Complex.ofReal ∘ hX.1.eigenvalues) * (U : Mat I)ᴴ :=
    hX.1.spectral_theorem
  have hp : spectralPower X t =
      (U : Mat I) * diagonal (Complex.ofReal ∘ f ∘ hX.1.eigenvalues) * (U : Mat I)ᴴ := by
    unfold spectralPower supportPower
    rw [hX.1.cfc_eq]
    rfl
  have hU := Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := U))
  rw [hp, congrArg (fun M : Mat I => M *ᵥ v) hspec]
  simp only [← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_zero (U : Mat I)]
  simp only [hU.eq_iff, Matrix.mulVec_diagonal,
    funext_iff, Pi.zero_apply, mul_eq_zero, Function.comp_apply, Complex.ofReal_eq_zero]
  apply forall_congr'
  intro i
  by_cases he : hX.1.eigenvalues i = 0
  · simp [f, he]
  · simp [f, he, Real.rpow_eq_zero (hX.eigenvalues_nonneg i) ht]

private theorem mul_eq_zero_iff_mulVec {I : Type} [Fintype I] (X Y : Mat I) :
    X * Y = 0 ↔ ∀ v : I → ℂ, X *ᵥ (Y *ᵥ v) = 0 := by
  simp only [Matrix.ext_iff_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec]

private theorem hermitian_mul_eq_zero_comm {I : Type} [Fintype I] {X Y : Mat I}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : X * Y = 0 ↔ Y * X = 0 := by
  constructor <;> intro h <;>
    simpa [Matrix.conjTranspose_mul, hX.eq, hY.eq] using congrArg Matrix.conjTranspose h

private theorem sandwich_eq_zero_iff {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) {X Y : Mat I}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : sandwich a X Y = 0 ↔ X * Y = 0 := by
  let t := (1 - a) / (2 * a)
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1.symm) (by positivity)
  let S := spectralPower Y t
  have hS : S.IsHermitian := (spectralPower_psd hY t).1
  change S * X * S = 0 ↔ X * Y = 0
  have hinner : S * X * S = 0 ↔ X * S = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [Matrix.mul_assoc, h, Matrix.mul_zero]⟩
    rw [mul_eq_zero_iff_mulVec]
    intro v
    apply (hX.dotProduct_mulVec_zero_iff (S *ᵥ v)).mp
    rw [Matrix.star_mulVec, hS.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec, dotProduct_zero]
  rw [hinner, hermitian_mul_eq_zero_comm hX.1 hS, hermitian_mul_eq_zero_comm hX.1 hY.1]
  simp only [mul_eq_zero_iff_mulVec, S, spectralPower_mulVec_eq_zero_iff hY ht]

theorem sandwich_psd {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (sandwich a X Y).PosSemidef := by
  let S := spectralPower Y ((1 - a) / (2 * a))
  have hS : S.IsHermitian := (spectralPower_psd hY _).1
  simpa only [sandwich, S, hS.eq] using hX.mul_mul_conjTranspose_same S

private theorem tr_psd_nonneg {I : Type} [Fintype I] {X : Mat I}
    (hX : X.PosSemidef) : 0 ≤ tr X :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).1

private theorem tr_psd_eq_zero_iff {I : Type} [Fintype I] {X : Mat I}
    (hX : X.PosSemidef) : tr X = 0 ↔ X = 0 := by
  rw [← hX.trace_eq_zero_iff]
  constructor
  · intro h
    apply Complex.ext h
    simpa using (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm
  · intro h
    simp [tr, h]

theorem rawTrace_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ rawTrace a X Y :=
  tr_psd_nonneg (spectralPower_psd (sandwich_psd hX hY) _)

theorem rawTrace_eq_zero_iff {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) {X Y : Mat I}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : rawTrace a X Y = 0 ↔ X * Y = 0 := by
  have hS := sandwich_psd (a := a) hX hY
  rw [rawTrace, tr_psd_eq_zero_iff (spectralPower_psd hS a), ← sandwich_eq_zero_iff ha h1 hX hY]
  simp only [Matrix.ext_iff_mulVec (B := 0), Matrix.zero_mulVec,
    spectralPower_mulVec_eq_zero_iff hS ha.ne']

theorem mul_ne_zero_of_dominates {I : Type} [Fintype I] [DecidableEq I]
    {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) (h0 : X ≠ 0)
    (hD : Dominates Y X) : X * Y ≠ 0 := by
  intro h
  have hYX := (hermitian_mul_eq_zero_comm hX.1 hY.1).mp h
  apply h0
  have hXX : X * X = 0 := by
    rw [mul_eq_zero_iff_mulVec]
    intro v
    exact hD ((mul_eq_zero_iff_mulVec Y X).mp hYX v)
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa only [hX.1.eq] using hXX)

private def asOperator (I : Type) [Fintype I] [DecidableEq I] :
    Mat I ≃⋆ₐ[ℂ] QuantumState.L (EuclideanSpace ℂ I) :=
  (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℂ)).symm

private theorem asOperator_eq {I : Type} [Fintype I] [DecidableEq I] (X : Mat I) :
    asOperator I X = Matrix.toLpLin 2 2 X := rfl

private theorem operator_trace {I : Type} [Fintype I] [DecidableEq I] (X : Mat I) :
    QuantumState.Tr (asOperator I X) = X.trace := by
  rw [asOperator_eq, Matrix.toLpLin_eq_toLin, Matrix.trace_toLin_eq]

private theorem operator_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) : 0 ≤ asOperator I X :=
  map_nonneg (asOperator I) hX.nonneg

private theorem operator_power {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {X : Mat I} (hX : X.PosSemidef) {t : ℝ} (ht : t ≠ 0) :
    asOperator I (spectralPower X t) = CFC.rpow (asOperator I X) t := by
  rw [spectralPower_eq_rpow hX ht, CFC.rpow_eq_pow, CFC.rpow_eq_pow,
    CFC.rpow_eq_cfc_real hX.nonneg, CFC.rpow_eq_cfc_real (operator_nonneg hX)]
  exact StarAlgHomClass.map_cfc (asOperator I) _ X (X.finite_real_spectrum.continuousOn _)
    (asOperator I).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    hX.1 (IsSelfAdjoint.map (show IsSelfAdjoint X from hX.1) (asOperator I))

private theorem operator_rawTrace {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {a : ℝ} (ha : 1 < a) {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (SandwichedRenyiRelativeEntropy.sandwichedQuasi a (asOperator I X) (asOperator I Y)).re =
      rawTrace a X Y := by
  have heq : asOperator I (sandwich a X Y) =
      CFC.rpow (asOperator I Y) ((1 - a) / (2 * a)) * asOperator I X *
        CFC.rpow (asOperator I Y) ((1 - a) / (2 * a)) := by
    have ht : (1 - a) / (2 * a) ≠ 0 := by
      apply div_ne_zero <;> linarith
    simp only [sandwich, map_mul, operator_power hY ht]
  unfold SandwichedRenyiRelativeEntropy.sandwichedQuasi rawTrace tr
  rw [← heq, ← operator_power (sandwich_psd hX hY) (by linarith : a ≠ 0), operator_trace]

private theorem operator_support {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (X Y : Mat I) :
    SandwichedRenyiRelativeEntropy.SupportLE (asOperator I X) (asOperator I Y) ↔ Dominates Y X := by
  have hz (M : Mat I) (v : EuclideanSpace ℂ I) : asOperator I M v = 0 ↔
      M *ᵥ WithLp.ofLp v = 0 := by
    change WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) = WithLp.toLp 2 0 ↔ _
    exact (WithLp.equiv 2 (I → ℂ)).symm.injective.eq_iff
  change (∀ ⦃v⦄, v ∈ LinearMap.ker (asOperator I Y) → v ∈ LinearMap.ker (asOperator I X)) ↔
    (∀ ⦃w⦄, w ∈ LinearMap.ker Y.mulVecLin → w ∈ LinearMap.ker X.mulVecLin)
  simp only [LinearMap.mem_ker, hz, Matrix.mulVecLin_apply]
  constructor
  · intro h w hw
    exact h (v := WithLp.toLp 2 w) hw
  · intro h v hv
    exact h hv

private theorem channel_as_operator {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {E : Superop I J} (hE : IsChannel E) :
    ∃ Φ : QuantumChannel.CPTP (EuclideanSpace ℂ I) (EuclideanSpace ℂ J),
      ∀ X, Φ.toFun (asOperator I X) = asOperator J (E X) := by
  obtain ⟨m, K, hK, happly⟩ := hE
  let V (k : Fin m) := Matrix.toLpLin 2 2 (K k)
  let F : QuantumChannel.T (EuclideanSpace ℂ I) (EuclideanSpace ℂ J) :=
    ∑ k, QuantumChannel.krausTerm (V k)
  have hF (X : Mat I) : F (asOperator I X) = asOperator J (E X) := by
    simp only [F, happly, krausApply, map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    let bI := EuclideanSpace.basisFun I ℂ
    let bJ := EuclideanSpace.basisFun J ℂ
    change (K k).toLin bI.toBasis bJ.toBasis ∘ₗ X.toLin bI.toBasis bI.toBasis ∘ₗ
        ((K k).toLin bI.toBasis bJ.toBasis).adjoint =
      (K k * X * (K k)ᴴ).toLin bJ.toBasis bJ.toBasis
    rw [← Matrix.toLin_conjTranspose bI bJ, Matrix.toLin_mul bJ.toBasis bI.toBasis bJ.toBasis,
      Matrix.toLin_mul bI.toBasis bI.toBasis bJ.toBasis, LinearMap.comp_assoc]
  have hCP : QuantumChannel.IsCompletelyPositive F :=
    QuantumChannel.isCompletelyPositive_sum_krausTerm V
  let Φ : QuantumChannel.CPTP (EuclideanSpace ℂ I) (EuclideanSpace ℂ J) :=
    { toLinearMap := F
      map_cstarMatrix_nonneg' := (QuantumChannel.isCompletelyPositive_iff_cstarMatrix_nonneg F).mp hCP
      trace_map := by
        intro X
        obtain ⟨M, rfl⟩ := (asOperator I).surjective X
        change QuantumState.Tr (asOperator I M) = QuantumState.Tr (F (asOperator I M))
        rw [hF, operator_trace, operator_trace, channel_trace ⟨m, K, hK, happly⟩] }
  exact ⟨Φ, hF⟩

-- The finite values differ by a change of logarithm base. The infinite values agree
-- by the kernel criterion for either branch of the divergence.

private theorem sandwiched_operator_eq {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {a : ℝ} (ha : 1 < a) {X Y : Mat I} (hX : IsDensityMatrix X) (hY : Y.PosSemidef) :
    sandwichedD a X Y = ((1 / Real.log 2 : ℝ) : EReal) *
      SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN a (asOperator I X) (asOperator I Y) := by
  have htr : tr X = 1 := by simp [tr, hX.2]
  have hlog : 0 < 1 / Real.log 2 := by positivity
  have hn : X ≠ 0 := by
    intro h
    simp [h, tr] at htr
  by_cases hD : SupportIncluded X Y
  · have hraw : rawTrace a X Y ≠ 0 :=
      (rawTrace_eq_zero_iff (by linarith) ha.ne' hX.1 hY).not.mpr
        (mul_ne_zero_of_dominates hX.1 hY hn hD)
    have hpos := lt_of_le_of_ne (rawTrace_nonneg (a := a) hX.1 hY) (Ne.symm hraw)
    have hguard' : ¬ ((1 < a ∧ ¬ SandwichedRenyiRelativeEntropy.SupportLE
        (asOperator I X) (asOperator I Y)) ∨
        (a < 1 ∧ asOperator I X ≠ 0 ∧
          (SandwichedRenyiRelativeEntropy.sandwichedQuasi a (asOperator I X) (asOperator I Y)).re = 0)) := by
      simp [(operator_support X Y).mpr hD, ha.not_gt]
    unfold sandwichedD
    rw [if_neg (by simp [hD]), SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN,
      if_neg hguard', SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv, operator_rawTrace ha hX.1 hY,
      operator_trace, hX.2, Complex.one_re, div_one]
    change ((1 / (a - 1) : ℝ) : EReal) * logExt (rawTrace a X Y) = _
    rw [logExt, if_neg (EReal.coe_ne_top _), if_neg (by exact_mod_cast hpos.not_ge), EReal.toReal_coe,
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    simp only [Real.logb]
    ring
  · rw [sandwichedD, if_pos ⟨ha, hD⟩, SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN,
      if_pos (Or.inl ⟨ha, fun h => hD ((operator_support X Y).mp h)⟩), EReal.coe_mul_top_of_pos hlog]

theorem sandwiched_channel_mono {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {E : Superop I J} (hE : IsChannel E)
    {a : ℝ} (ha : 1 < a) {X Y : Mat I} (hX : IsDensityMatrix X) (hY : Y.PosSemidef) :
    sandwichedD a (E X) (E Y) ≤ sandwichedD a X Y := by
  have hEX : IsDensityMatrix (E X) := ⟨channel_psd hE hX.1, (channel_trace hE X).trans hX.2⟩
  have hEY := channel_psd hE hY
  have hn {K : Type} [Fintype K] {M : Mat K} (hM : IsDensityMatrix M) : Nonempty K := by
    by_contra h
    let : IsEmpty K := not_nonempty_iff.mp h
    simpa [Matrix.trace_eq_zero_of_isEmpty] using hM.2
  let : Nonempty I := hn hX
  let : Nonempty J := hn hEX
  obtain ⟨Φ, hΦ⟩ := channel_as_operator hE
  have h := SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_monotone Φ
    (by linarith : (1/2 : ℝ) ≤ a) ha.ne' (operator_nonneg hX.1) (operator_nonneg hY)
  rw [hΦ, hΦ] at h
  rw [sandwiched_operator_eq ha hEX hEY, sandwiched_operator_eq ha hX hY]
  exact mul_le_mul_of_nonneg_left h (by norm_cast; positivity)

end PointFeedback

end SandwichedDPILemmas

/-! ## Tensor additivity of finite sandwiched divergence -/

section SandwichedTensorLemmas

open scoped Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace PointFeedback

lemma cfc_real_diagonal {I : Type} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  let A := diagonal (fun i => (d i : ℂ))
  have hA : IsSelfAdjoint A := by
    change (diagonal fun i => (d i : ℂ)).IsHermitian
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    exact Complex.conj_ofReal _
  have hspec : spectrum ℝ A = Set.range d := by
    ext x
    rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
    simp [Complex.ofReal_inj]
  let p := Lagrange.interpolate (Finset.univ.image d) id f
  have hp (i : I) : p.eval (d i) = f (d i) :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (by simp)
  have h₁ : cfc f A = Polynomial.aeval A p := by
    rw [← cfc_polynomial p A hA]
    apply cfc_congr
    rw [hspec]
    rintro _ ⟨i, rfl⟩
    exact (hp i).symm
  change cfc f A = _
  rw [h₁]
  change Polynomial.aeval (Matrix.diagonalAlgHom ℝ (fun i => (d i : ℂ))) p = _
  rw [Polynomial.aeval_algHom_apply]
  apply congrArg Matrix.diagonal
  funext i
  change Pi.evalAlgHom ℝ (fun _ : I => ℂ) i (Polynomial.aeval (fun i => (d i : ℂ)) p) = _
  rw [← Polynomial.aeval_algHom_apply]
  change Polynomial.aeval ((d i : ℝ) : ℂ) p = _
  have hcast := (Polynomial.ofReal_eval (K := ℂ) p (d i)).symm
  change Polynomial.aeval ((d i : ℝ) : ℂ) p = ((p.eval (d i) : ℝ) : ℂ) at hcast
  rw [hcast, hp]

lemma cfc_unitary {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (A : Mat I) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((U : Mat I) * A * (U : Mat I)ᴴ) = (U : Mat I) * cfc f A * (U : Mat I)ᴴ := by
  let φ := Unitary.conjStarAlgAut ℂ (Mat I) U
  have hφ : Continuous φ := φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hf : ContinuousOn f (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  exact (StarAlgHomClass.map_cfc φ f A hf hφ hA.isSelfAdjoint (hA.isSelfAdjoint.map φ)).symm

private lemma supportPower_kronecker {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Mat I} {B : Mat J} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (t : ℝ) : supportPower (A ⊗ₖ B) t = supportPower A t ⊗ₖ supportPower B t := by
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x ^ t
  let x := hA.1.eigenvalues
  let y := hB.1.eigenvalues
  let U := hA.1.eigenvectorUnitary
  let V := hB.1.eigenvectorUnitary
  let W : Matrix.unitaryGroup (I × J) ℂ := ⟨(U : Mat I) ⊗ₖ (V : Mat J),
    Matrix.kronecker_mem_unitary U.property V.property⟩
  let z : I × J → ℝ := fun ij => x ij.1 * y ij.2
  have hD : (diagonal (fun ij => (z ij : ℂ))).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    exact Complex.conj_ofReal _
  have hDiag (a : I → ℝ) (b : J → ℝ) :
      (diagonal fun i => (a i : ℂ)) ⊗ₖ (diagonal fun j => (b j : ℂ)) =
      diagonal (fun ij : I × J => ((a ij.1 * b ij.2 : ℝ) : ℂ)) := by
    simp [Matrix.diagonal_kronecker_diagonal]
  have hP : A ⊗ₖ B = (W : Mat (I × J)) * diagonal (fun ij => (z ij : ℂ)) * (W : Mat (I × J))ᴴ := by
    rw [hA.1.spectral_theorem, hB.1.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, W, conjTranspose_kronecker,
      mul_kronecker_mul]
    change ((U : Mat I) ⊗ₖ (V : Mat J)) *
        ((diagonal fun i => (x i : ℂ)) ⊗ₖ (diagonal fun j => (y j : ℂ))) *
        ((U : Mat I)ᴴ ⊗ₖ (V : Mat J)ᴴ) = _
    rw [hDiag x y]
  change cfc f (A ⊗ₖ B) = cfc f A ⊗ₖ cfc f B
  rw [hP, cfc_unitary W _ hD, cfc_real_diagonal, hA.1.cfc_eq, hB.1.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, W,
    conjTranspose_kronecker, mul_kronecker_mul]
  congr 2
  change (diagonal fun i => (f (z i) : ℂ)) =
    (diagonal fun i => (f (x i) : ℂ)) ⊗ₖ (diagonal fun j => (f (y j) : ℂ))
  rw [hDiag]
  congr 1
  funext ij
  change (f (x ij.1 * y ij.2) : ℂ) = (f (x ij.1) * f (y ij.2) : ℝ)
  rcases eq_or_ne (x ij.1) 0 with hx | hx
  · simp [f, hx]
  rcases eq_or_ne (y ij.2) 0 with hy | hy
  · simp [f, hy]
  simp only [f, hx, hy, mul_ne_zero hx hy, if_false, Complex.ofReal_inj]
  exact Real.mul_rpow (hA.eigenvalues_nonneg _) (hB.eigenvalues_nonneg _)

private lemma support_factor {I : Type} [Fintype I] [DecidableEq I] {X Y : Mat I}
    (hY : Y.PosSemidef) (h : SupportIncluded X Y) : ∃ L : Mat I, X = L * Y := by
  let A := supportPower Y (-1)
  have hYAYA : Y * (1 - A * Y) = 0 := by
    unfold A supportPower
    have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ Y) := by
      intro f
      rw [hY.1.spectrum_real_eq_range_eigenvalues]
      exact (Set.finite_range _).continuousOn _
    have hid : cfc (fun x : ℝ => x) Y = Y := cfc_id' ℝ Y hY.1.isSelfAdjoint
    nth_rw 1 3 [← hid]
    rw [← cfc_mul _ _ Y (hc _) (hc _), ← cfc_const_one ℝ Y,
      ← cfc_sub _ _ Y (hc _) (hc _), ← cfc_mul _ _ Y (hc _) (hc _), ← cfc_const_zero ℝ Y]
    apply cfc_congr
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, Real.rpow_neg_one]
  have hzero : X * (1 - A * Y) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, Matrix.zero_mulVec]
    apply h
    change Y *ᵥ ((1 - A * Y) *ᵥ Pi.single i 1) = 0
    rw [mulVec_mulVec, hYAYA, Matrix.zero_mulVec]
  refine ⟨X * A, ?_⟩
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero
  simpa [Matrix.mul_assoc] using hzero

lemma support_kronecker {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {X Y : Mat I} {U V : Mat J}
    (hY : Y.PosSemidef) (hV : V.PosSemidef) (hXY : SupportIncluded X Y)
    (hUV : SupportIncluded U V) : SupportIncluded (X ⊗ₖ U) (Y ⊗ₖ V) := by
  obtain ⟨L, rfl⟩ := support_factor hY hXY
  obtain ⟨K, rfl⟩ := support_factor hV hUV
  rw [Matrix.mul_kronecker_mul, SupportIncluded, Matrix.mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp _ _

private lemma rawTrace_kronecker {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {X Y : Mat I} {U V : Mat J}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hU : U.PosSemidef) (hV : V.PosSemidef) (a : ℝ) :
    rawTrace a (X ⊗ₖ U) (Y ⊗ₖ V) = rawTrace a X Y * rawTrace a U V := by
  have hS : sandwich a (X ⊗ₖ U) (Y ⊗ₖ V) = sandwich a X Y ⊗ₖ sandwich a U V := by
    simp only [sandwich, supportPower_kronecker hY hV, mul_kronecker_mul]
  change (supportPower (sandwich a (X ⊗ₖ U) (Y ⊗ₖ V)) a).trace.re =
    (supportPower (sandwich a X Y) a).trace.re * (supportPower (sandwich a U V) a).trace.re
  rw [hS, supportPower_kronecker (sandwich_psd hX hY) (sandwich_psd hU hV), Matrix.trace_kronecker,
    Complex.mul_re, (Complex.nonneg_iff.mp (spectralPower_psd (sandwich_psd (a := a) hX hY) a).trace_nonneg).2.symm]
  ring

lemma sandwichedD_of_support {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 1 < a) {X Y : Mat I} (hX : IsDensityMatrix X) (hY : Y.PosSemidef)
    (hs : SupportIncluded X Y) :
    0 < rawTrace a X Y ∧ sandwichedD a X Y = ((Real.logb 2 (rawTrace a X Y) / (a - 1) : ℝ) : EReal) := by
  have hn : X ≠ 0 := by
    intro h
    simpa [h] using hX.2
  have hne : rawTrace a X Y ≠ 0 := (rawTrace_eq_zero_iff (by linarith : 0 < a) ha.ne' hX.1 hY).not.mpr
    (mul_ne_zero_of_dominates hX.1 hY hn hs)
  have hp := lt_of_le_of_ne (rawTrace_nonneg (a := a) hX.1 hY) hne.symm
  refine ⟨hp, ?_⟩
  unfold sandwichedD
  rw [if_neg (by simp [hs])]
  change ((1 / (a - 1) : ℝ) : EReal) * logExt (rawTrace a X Y) = _
  rw [logExt, if_neg (EReal.coe_ne_top _), if_neg (by exact_mod_cast hp.not_ge), EReal.toReal_coe,
    ← EReal.coe_mul, EReal.coe_eq_coe_iff, one_div, div_eq_mul_inv, mul_comm]

lemma sandwichedD_kronecker_of_support {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {a : ℝ} (ha : 1 < a) {X Y : Mat I} {U V : Mat J}
    (hX : IsDensityMatrix X) (hY : Y.PosSemidef) (hU : IsDensityMatrix U) (hV : V.PosSemidef)
    (hs : SupportIncluded X Y) (ht : SupportIncluded U V) :
    sandwichedD a (X ⊗ₖ U) (Y ⊗ₖ V) = sandwichedD a X Y + sandwichedD a U V := by
  have hT : IsDensityMatrix (X ⊗ₖ U) := ⟨hX.1.kronecker hU.1, by simp [Matrix.trace_kronecker, hX.2, hU.2]⟩
  obtain ⟨hp, he⟩ := sandwichedD_of_support ha hX hY hs
  obtain ⟨hq, hf⟩ := sandwichedD_of_support ha hU hV ht
  rw [(sandwichedD_of_support ha hT (hY.kronecker hV) (support_kronecker hY hV hs ht)).2,
    he, hf, rawTrace_kronecker hX.1 hY hU.1 hV, Real.logb_mul hp.ne' hq.ne', ← EReal.coe_add, add_div]

end PointFeedback

end SandwichedTensorLemmas

/-! ## The binary testing bound -/

section BinaryBoundLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

def diagonalState (p q : ℝ) : Mat (Fin 2) := diagonal (fun i => (if i = 0 then p else q : ℝ))

private lemma diagonalState_density {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDensityMatrix (diagonalState p (1-p)) := by
  refine ⟨Matrix.PosSemidef.diagonal (fun i => ?_), ?_⟩
  · change (0 : ℂ) ≤ ((if i = 0 then p else 1-p : ℝ) : ℂ)
    split_ifs
    · exact_mod_cast hp
    · exact_mod_cast sub_nonneg.mpr hp1
  · simp [diagonalState, Matrix.trace, Fin.sum_univ_two]

private lemma diagonalState_psd {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (diagonalState q r).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ ((if i = 0 then q else r : ℝ) : ℂ)
  split_ifs <;> assumption_mod_cast

private lemma power_diagonal (d : Fin 2 → ℝ) (t : ℝ) :
    supportPower (diagonal (fun i => (d i : ℂ))) t =
      diagonal (fun i => ((if d i = 0 then 0 else d i ^ t : ℝ) : ℂ)) := by
  exact cfc_real_diagonal d _

lemma binary_sandwiched_bound {a p q r : ℝ} (ha : 1 < a) (hp : 0 < p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hr : 0 ≤ r) {M : ℕ} (hqM : q ≤ (M : ℝ)⁻¹) :
    ((Real.logb 2 M + a / (a-1) * Real.logb 2 p : ℝ) : EReal) ≤
      sandwichedD a (diagonalState p (1-p)) (diagonalState q r) := by
  let X := diagonalState p (1-p)
  let Y := diagonalState q r
  change _ ≤ sandwichedD a X Y
  by_cases hs : SupportIncluded X Y
  · have hq' : 0 < q := by
      refine lt_of_le_of_ne hq ?_
      intro heq
      have hY : Pi.single (0 : Fin 2) (1 : ℂ) ∈ LinearMap.ker Y.mulVecLin := by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Y, diagonalState]
        ext k
        fin_cases k <;> simp [heq.symm]
      have hX := hs hY
      have h0 := congrFun (LinearMap.mem_ker.mp hX) 0
      have hzero : p = 0 := by
        exact_mod_cast (by simpa [X, diagonalState, Matrix.mulVec_diagonal] using h0 : (p : ℂ) = 0)
      exact hp.ne' hzero
    obtain ⟨hT, hS⟩ := sandwichedD_of_support ha (diagonalState_density hp.le hp1) (diagonalState_psd hq hr) hs
    have hexp : ((1-a) / (2*a)) * 2 * a = 1-a := by field_simp
    have hpow : (q ^ ((1-a)/(2*a)) * p * q ^ ((1-a)/(2*a))) ^ a = q ^ (1-a) * p ^ a := by
      rw [show q ^ ((1-a)/(2*a)) * p * q ^ ((1-a)/(2*a)) =
        (q ^ ((1-a)/(2*a))) ^ (2 : ℝ) * p by rw [Real.rpow_two, pow_two]; ring,
        Real.mul_rpow (by positivity) hp.le, ← Real.rpow_mul hq, ← Real.rpow_mul hq, hexp]
    have htest : q ^ (1-a) * p ^ a ≤ rawTrace a X Y := by
      let f := fun z : ℝ => if z = 0 then 0 else z ^ ((1-a)/(2*a))
      let d := fun i : Fin 2 => f (if i = 0 then q else r) *
        (if i = 0 then p else 1-p) * f (if i = 0 then q else r)
      have hD : sandwich a X Y = diagonal (fun i => (d i : ℂ)) := by
        unfold sandwich
        change supportPower Y ((1-a)/(2*a)) * X * supportPower Y ((1-a)/(2*a)) = _
        simp [X, Y, diagonalState, power_diagonal, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, f, d]
      change q ^ (1-a) * p ^ a ≤ (supportPower (sandwich a X Y) a).trace.re
      rw [hD, power_diagonal]
      simp only [Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
      have d0 : d 0 = q ^ ((1-a)/(2*a)) * p * q ^ ((1-a)/(2*a)) := by simp [d, f, hq'.ne']
      have hd0 : 0 < d 0 := by rw [d0]; positivity
      rw [Fin.sum_univ_two, if_neg hd0.ne', d0, hpow]
      apply le_add_of_nonneg_right
      split_ifs
      · rfl
      · apply Real.rpow_nonneg
        simp only [d, f]
        positivity
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < q ^ (1-a) * p ^ a) htest
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hq',
      Real.logb_rpow_eq_mul_logb_of_pos hp] at hlog
    have hm := Real.logb_le_logb_of_le (b := 2) (by norm_num) hq' hqM
    rw [Real.logb_inv] at hm
    rw [hS, EReal.coe_le_coe_iff]
    apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
    have hh : a - 1 ≠ 0 := sub_ne_zero.mpr ha.ne'
    rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hh]
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ a-1 by linarith)]
  · simp [sandwichedD, ha, hs]

end PointFeedback

end BinaryBoundLemmas

/-! ## Positive and partially transposed orders -/

section BetaWitnessLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq
variable {A B : Type} [Fintype A] [Fintype B]

lemma trace_pair_nonneg {T X : Mat A} (hT : T.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (T * X).trace.re := by
  let R := CFC.sqrt X
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have hRR : R * R = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hH : (R * T * R).PosSemidef := by
    simpa [hR.1.eq] using hT.mul_mul_conjTranspose_same R
  rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (T * R) R, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp hH.trace_nonneg).1


end PointFeedback
end BetaWitnessLemmas

/-! ## Implementation of the binary test -/

section MeasurementLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I : Type} [Fintype I]

private def measureKraus (T : Mat I) (i : Fin 2 × I) : Matrix (Fin 2) I ℂ :=
  fun b j => if b = i.1 then (CFC.sqrt (if b = 0 then T else 1 - T)) i.2 j else 0

private lemma sum_measureKraus (T : Mat I) (hT : IsEffect T) :
    ∑ i, (measureKraus T i)ᴴ * measureKraus T i = 1 := by
  have hp (b : Fin 2) : (if b = 0 then T else 1 - T).PosSemidef := by
    split_ifs
    · exact hT.1
    · exact hT.2
  have hroot (b : Fin 2) : (CFC.sqrt (if b = 0 then T else 1 - T)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hsq (b : Fin 2) : (CFC.sqrt (if b = 0 then T else 1 - T))ᴴ *
        CFC.sqrt (if b = 0 then T else 1 - T) = (if b = 0 then T else 1 - T) := by
    rw [(hroot b).eq, CFC.sqrt_mul_sqrt_self _ (hp b).nonneg]
  have hsum (b : Fin 2) : ∑ j, (measureKraus T (b,j))ᴴ * measureKraus T (b,j) =
      (CFC.sqrt (if b = 0 then T else 1 - T))ᴴ * CFC.sqrt (if b = 0 then T else 1 - T) := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ h
      simp [h]
    · simp
  rw [Fintype.sum_prod_type]
  simp [hsum, hsq, Fin.sum_univ_two]

lemma measureKraus_channel (T : Mat I) (hT : IsEffect T) : IsChannel (krausApply (measureKraus T)) := by
  let e := Fintype.equivFin (Fin 2 × I)
  refine ⟨_, fun i => measureKraus T (e.symm i), ?_, ?_⟩
  · exact (e.symm.sum_comp (fun i => (measureKraus T i)ᴴ * measureKraus T i)).trans (sum_measureKraus T hT)
  · intro X
    exact (e.symm.sum_comp (fun i => measureKraus T i * X * (measureKraus T i)ᴴ)).symm

lemma measureKraus_value (T : Mat I) (hT : IsEffect T) (X : Mat I) (hX : X.PosSemidef) :
    krausApply (measureKraus T) X =
      diagonal (fun b => ((effectProb (if b = 0 then T else 1 - T) X : ℝ) : ℂ)) := by
  have hpsd (b : Fin 2) : (if b = 0 then T else 1 - T).PosSemidef := by
    split_ifs
    · exact hT.1
    · exact hT.2
  have hsq (b : Fin 2) : (CFC.sqrt (if b = 0 then T else 1 - T))ᴴ *
        CFC.sqrt (if b = 0 then T else 1 - T) = (if b = 0 then T else 1 - T) := by
    have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (if b = 0 then T else 1 - T))).1
    rw [hh.eq, CFC.sqrt_mul_sqrt_self _ (hpsd b).nonneg]
  have heval (b b' : Fin 2) (j : I) (c : Fin 2) :
      (measureKraus T (c,j) * X * (measureKraus T (c,j))ᴴ) b b' =
        if b = c ∧ b' = c then (CFC.sqrt (if c = 0 then T else 1 - T) * X *
          (CFC.sqrt (if c = 0 then T else 1 - T))ᴴ) j j else 0 := by
    by_cases hb : b = c <;> by_cases hb' : b' = c
    · subst b
      subst b'
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus, hb']
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus, hb]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, measureKraus, hb]
  ext b b'
  simp only [krausApply, Fintype.sum_prod_type, Matrix.sum_apply, heval, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases h : b = b'
  · subst b'
    simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.diagonal_apply_eq]
    change (CFC.sqrt (if b = 0 then T else 1 - T) * X * (CFC.sqrt (if b = 0 then T else 1 - T))ᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hsq]
    let V := CFC.sqrt (if b = 0 then T else 1 - T)
    have hv : (V * X * Vᴴ).PosSemidef := hX.mul_mul_conjTranspose_same V
    have ht : (V * X * Vᴴ).trace = ((Vᴴ * V) * X).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hi : (((if b = 0 then T else 1 - T) * X).trace).im = 0 := by
      rw [← hsq, ← ht]
      exact (Complex.nonneg_iff.mp hv.trace_nonneg).2.symm
    apply Complex.ext
    · simp [effectProb]
    · rw [Complex.ofReal_im]
      exact hi
  · have hn (c : Fin 2) : ¬ (b = c ∧ b' = c) := fun h' => h (h'.1.trans h'.2.symm)
    simp [hn, Matrix.diagonal_apply_ne _ h]


lemma measured_lower_bound {X Y T : Mat I} (hX : IsDensityMatrix X) (hY : Y.PosSemidef)
    (hT : IsEffect T) {a : ℝ} (ha : 1 < a) {M : ℕ}
    (hp : 0 < effectProb T X) (hqM : effectProb T Y ≤ (M : ℝ)⁻¹) :
    ((Real.logb 2 M + a / (a-1) * Real.logb 2 (effectProb T X) : ℝ) : EReal) ≤
      sandwichedD a X Y := by
  have hx : effectProb (1 - T) X = 1 - effectProb T X := by
    simp [effectProb, sub_mul, hX.2]
  have hT' := trace_pair_nonneg hT.2 hX.1
  change 0 ≤ effectProb (1 - T) X at hT'
  rw [hx] at hT'
  have hp1 : effectProb T X ≤ 1 := by linarith
  have h := sandwiched_channel_mono (measureKraus_channel T hT) ha hX hY
  rw [measureKraus_value T hT X hX.1, measureKraus_value T hT Y hY] at h
  have hg (Z : Mat I) : (diagonal (fun b : Fin 2 => (effectProb (if b = 0 then T else 1 - T) Z : ℂ))) =
      diagonalState (effectProb T Z) (effectProb (1 - T) Z) := by
    unfold diagonalState
    apply congrArg Matrix.diagonal
    funext b
    by_cases hb : b = 0 <;> simp [hb]
  rw [hg X, hg Y, hx] at h
  exact (binary_sandwiched_bound ha hp hp1 (trace_pair_nonneg hT.1 hY)
    (trace_pair_nonneg hT.2 hY) hqM).trans h

end PointFeedback

end MeasurementLemmas

/-! ## Calculus for Kraus maps -/

section KrausToolsLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

set_option linter.unusedSectionVars false

attribute [local instance] Classical.propDecidable Classical.decEq

section Kraus
variable {I J L H R K : Type} [Fintype I] [Fintype J] [Fintype L]
  [Fintype H] [Fintype R] [Fintype K]

lemma uniform_kraus_channel [DecidableEq I] (A : K → Matrix J I ℂ)
    (hA : ∑ k, (A k)ᴴ * A k = 1) : IsChannel (krausApply A) := by
  let e := (Fintype.equivFin K).symm
  exact ⟨_, fun k => A (e k), (e.sum_comp (fun k => (A k)ᴴ * A k)).trans hA,
    fun X => (e.sum_comp (fun k => A k * X * (A k)ᴴ)).symm⟩

lemma channel_cp {M : Superop I J} (hM : IsChannel M) : CP M := by
  obtain ⟨m, K, _, hK⟩ := hM
  exact ⟨m, K, hK⟩

lemma kraus_apply_add (A : K → Matrix J I ℂ) (X Y : Mat I) :
    krausApply A (X+Y) = krausApply A X + krausApply A Y := by
  simp only [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma kraus_apply_sub (A : K → Matrix J I ℂ) (X Y : Mat I) :
    krausApply A (X-Y) = krausApply A X - krausApply A Y := by
  simp only [krausApply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma kraus_apply_smul (A : K → Matrix J I ℂ) (c : ℂ) (X : Mat I) :
    krausApply A (c • X) = c • krausApply A X := by
  simp only [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma kraus_apply_psd (A : K → Matrix J I ℂ) {X : Mat I} (hX : X.PosSemidef) :
    (krausApply A X).PosSemidef :=
  Matrix.posSemidef_sum _ (fun k _ => hX.mul_mul_conjTranspose_same (A k))

lemma map_support {M : Superop I J} (hM : CP M) {X Y : Mat I} (hX : X.PosSemidef)
    (hY : Y.PosSemidef)
    (h : QAlgorithms.Papers.Independent.Information100.P71.SupportIncluded X Y) :
    QAlgorithms.Papers.Independent.Information100.P71.SupportIncluded (M X) (M Y) := by
  obtain ⟨k, A, hA⟩ := hM
  rw [hA X, hA Y]
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  apply (kraus_apply_psd A hX).dotProduct_mulVec_zero_iff v |>.mp
  have hneg (Z : Mat I) (hZ : Z.PosSemidef) (i : Fin k) :
      0 ≤ star v ⬝ᵥ ((A i * Z * (A i)ᴴ) *ᵥ v) :=
    (hZ.mul_mul_conjTranspose_same (A i)).dotProduct_mulVec_nonneg v
  have hz : (∑ i, star v ⬝ᵥ ((A i * Y * (A i)ᴴ) *ᵥ v)) = 0 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec]
    exact show _ = 0 from by rw [← krausApply, hv, dotProduct_zero]
  have hz' (i : Fin k) : star v ⬝ᵥ ((A i * Y * (A i)ᴴ) *ᵥ v) = 0 := by
    exact le_antisymm (hz ▸ Finset.single_le_sum (f := fun i => star v ⬝ᵥ ((A i * Y * (A i)ᴴ) *ᵥ v))
      (fun i _ => hneg Y hY i) (Finset.mem_univ i)) (hneg Y hY i)
  have hh (i : Fin k) : ((A i * X * (A i)ᴴ) *ᵥ v) = 0 := by
    have hzY : star ((A i)ᴴ *ᵥ v) ⬝ᵥ (Y *ᵥ ((A i)ᴴ *ᵥ v)) = 0 := by
      simpa only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc] using hz' i
    have hvY := (hY.dotProduct_mulVec_zero_iff _).mp hzY
    have hvX := h (LinearMap.mem_ker.mpr hvY)
    simp only [← Matrix.mulVec_mulVec, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hvX ⊢
    rw [hvX, Matrix.mulVec_zero]
  simp only [krausApply, Matrix.sum_mulVec, hh, dotProduct_zero, Finset.sum_const_zero]

lemma kraus_composition (A : H → Matrix L J ℂ) (B : K → Matrix J I ℂ) (X : Mat I) :
    krausApply A (krausApply B X) = krausApply (fun i : H × K => A i.1 * B i.2) X := by
  simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma channel_composition [DecidableEq I] [DecidableEq J] {E : Superop I J} {F : Superop J L} (hE : IsChannel E) (hF : IsChannel F) :
    IsChannel (F ∘ E) := by
  obtain ⟨m, B, hB, hE⟩ := hE
  obtain ⟨n, A, hA, hF⟩ := hF
  simp only [IsKrausFamily] at hA hB
  have hK : ∑ i : Fin n × Fin m, (A i.1 * B i.2)ᴴ * (A i.1 * B i.2) = 1 := by
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ b, (B b)ᴴ * (∑ a, (A a)ᴴ * A a) * B b := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by simp [hA, hB]
  have heq : F ∘ E = krausApply (fun i : Fin n × Fin m => A i.1 * B i.2) := by
    funext X
    simp only [Function.comp_apply, hF, hE, kraus_composition]
  rw [heq]
  exact uniform_kraus_channel _ hK

set_option maxHeartbeats 1200000 in
lemma kraus_tensor_eval (A : K → Matrix J I ℂ) (B : H → Matrix L R ℂ) (X : Mat (I × R)) :
    tensorAction (krausApply A) (krausApply B) X =
      krausApply (fun i : K × H => (A i.1) ⊗ₖ (B i.2)) X := by
  let w := fun (p : J × L) (q : J × L) (i : I) (i' : I) (j : R) (j' : R) (a : K) (b : H) =>
    X (i,j) (i',j') * ((A a) p.1 i * star ((A a) q.1 i')) * ((B b) p.2 j * star ((B b) q.2 j'))
  have hs {P Q : Type} [Fintype P] (C : Matrix Q P ℂ) (i j : P) (p q : Q) :
      (C * Matrix.single i j (1 : ℂ) * Cᴴ) p q = C p i * star (C q j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
    · intro k _ hk
      rw [Matrix.mul_single_apply_of_ne 1 i j p k hk, zero_mul]
    · simp
  ext p q
  calc
    _ = ∑ i, ∑ i', ∑ j, ∑ j', ∑ a, ∑ b, w p q i i' j j' a b := by
      simp only [tensorAction, krausApply, Matrix.sum_apply, hs, w]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      let FA := fun a : K => A a p.1 i * star (A a q.1 i')
      let FB := fun b : H => B b p.2 j * star (B b q.2 j')
      change X (i,j) (i',j') * (∑ a, FA a) * (∑ b, FB b) =
        ∑ a, ∑ b, X (i,j) (i',j') * FA a * FB b
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      symm
      let e : K × (H × (I × (R × (I × R)))) ≃ I × (I × (R × (R × (K × H)))) :=
        { toFun := fun ⟨a,b,i,j,i',j'⟩ => (i,i',j,j',a,b)
          invFun := fun ⟨i,i',j,j',a,b⟩ => (a,b,i,j,i',j')
          left_inv := by rintro ⟨a,b,i,j,i',j'⟩; rfl
          right_inv := by rintro ⟨i,i',j,j',a,b⟩; rfl }
      let f := fun z : K × (H × (I × (R × (I × R)))) =>
        let (a,b,i,j,i',j') := z
        ((A a) p.1 i * (B b) p.2 j) * X (i,j) (i',j') *
          star ((A a) q.1 i' * (B b) q.2 j')
      let g := fun z : I × (I × (R × (R × (K × H)))) =>
        let (i,i',j,j',a,b) := z
        w p q i i' j j' a b
      have h := Fintype.sum_equiv e f g (by rintro ⟨a,b,i,j,i',j'⟩; dsimp [f,g,e,w]; rw [map_mul]; ring)
      have hL : krausApply (fun i : K × H => (A i.1) ⊗ₖ (B i.2)) X p q = ∑ z, f z := by
        simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, f]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        let v (i j : I × R) := (A a p.1 i.1 * B b p.2 i.2) * X i j *
          star (A a q.1 j.1 * B b q.2 j.2)
        have hv : (∑ j, ∑ i, v i j) = ∑ i, ∑ j, v i j := Finset.sum_comm
        simpa only [Fintype.sum_prod_type, v] using hv
      rw [hL, h]
      simp only [Fintype.sum_prod_type, g]

lemma local_tensor_channel {E : Superop I J} {F : Superop R L} (hE : IsChannel E) (hF : IsChannel F) :
    IsChannel (tensorAction E F) := by
  obtain ⟨m, A, hA, hE⟩ := hE
  obtain ⟨n, B, hB, hF⟩ := hF
  rw [show E = krausApply A from funext hE, show F = krausApply B from funext hF]
  rw [show tensorAction (krausApply A) (krausApply B) = _ from funext (kraus_tensor_eval A B)]
  apply uniform_kraus_channel
  unfold IsKrausFamily at hA hB
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  calc
    _ = (∑ a, (A a)ᴴ * A a) ⊗ₖ (∑ b, (B b)ᴴ * B b) := by
      ext p q
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by rw [hA, hB, Matrix.one_kronecker_one]

end Kraus

end PointFeedback

end KrausToolsLemmas

/-! ## Ancillary registers and changes of wire order -/

section RegistersLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

section Wires
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

private def permutationMatrix (e : J ≃ I) : Matrix J I ℂ := fun j i => if i = e j then 1 else 0

lemma reindex_channel [DecidableEq I] (e : J ≃ I) : IsChannel (fun X : Mat I => X.submatrix e e) := by
  let P := permutationMatrix e
  have h (X : Mat I) : P * X = X.submatrix e id := by
    ext j i
    simp [P, permutationMatrix, Matrix.mul_apply, ite_mul]
  have ht (X : Mat I) : P * X * Pᴴ = X.submatrix e e := by
    rw [h]
    ext j j'
    simp [P, permutationMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite]
  have hk : Pᴴ * P = 1 := by
    ext i i'
    have hf (x : J) : (Pᴴ i x) * (P x i') =
        (fun y : I => if i = y ∧ i' = y then (1 : ℂ) else 0) (e x) := by
      by_cases h : i = e x <;> by_cases h' : i' = e x <;> simp [P, permutationMatrix, h, h']
    rw [Matrix.mul_apply]
    trans ∑ j : I, if i = j ∧ i' = j then (1 : ℂ) else 0
    · exact (Finset.sum_congr rfl fun j _ => hf j).trans (e.sum_comp (fun y : I => if i = y ∧ i' = y then (1 : ℂ) else 0))
    rw [Finset.sum_eq_single i]
    · by_cases h : i = i'
      · simp [Matrix.one_apply, h]
      · simp [h, Ne.symm h]
    · intro j _ h
      simp [Ne.symm h]
    · simp
  refine ⟨1, fun _ => P, ?_, ?_⟩
  · unfold IsKrausFamily
    simp [hk]
  · intro X
    simpa [krausApply] using (ht X).symm

lemma extend_channel [DecidableEq I] [DecidableEq K] {E : Superop I J} (hE : IsChannel E) :
    IsChannel (idTensorSuperop (R := K) E) := by
  obtain ⟨m, A, hA, he⟩ := hE
  let L (a : Fin m) := (1 : Mat K) ⊗ₖ A a
  refine ⟨m, L, ?_, ?_⟩
  · change ∑ a, (L a)ᴴ * L a = 1
    change ∑ a, (A a)ᴴ * A a = 1 at hA
    have heq : (∑ a, (L a)ᴴ * L a) = (1 : Mat K) ⊗ₖ (∑ a, (A a)ᴴ * A a) := by
      simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      ext p q
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [heq, hA, Matrix.one_kronecker_one]
  · intro X
    ext ⟨a,c⟩ ⟨b,d⟩
    have hleft (k : Fin m) (a' : K) (j : I) :
        (L k * X) (a,c) (a',j) = ∑ i, A k c i * X (a,i) (a',j) := by
      simp [L, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
    change E (Matrix.of fun i j => X (a,i) (b,j)) c d = krausApply L X (a,c) (b,d)
    rw [he]
    simp only [krausApply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp [Matrix.mul_apply (M := A _), Fintype.sum_prod_type, hleft, L,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      apply_ite (starRingEnd ℂ), mul_ite]

lemma grouped_call_channel {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {E : Superop (A × B) (C × D)} (hE : IsChannel E) :
    IsChannel (memoryCall (E := I) (F := J) E) := by
  let ein := Equiv.prodProdProdComm I A J B
  let eout := Equiv.prodProdProdComm I C J D
  have h := channel_composition (channel_composition (reindex_channel ein.symm)
    (extend_channel (K := I × J) hE)) (reindex_channel eout)
  exact h

lemma reindex_trace {X : Mat I} (e : J ≃ I) : (X.submatrix e e).trace = X.trace :=
  e.sum_comp fun i => X i i

end Wires

end PointFeedback

end RegistersLemmas

/-! ## Partial transposition of product Kraus operators -/

section PPTKrausLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B C D U : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype U]

set_option maxHeartbeats 1000000 in
/-- Local Kraus operators remain local after moving the Bob transpose across the map. -/
lemma transposeBob_conj_kronecker (L : Matrix C A ℂ) (R : Matrix D B ℂ) (X : Mat (A × B)) :
    transposeBob (conjSuperop (L ⊗ₖ R) X) =
      conjSuperop (L ⊗ₖ R.map (starRingEnd ℂ)) (transposeBob X) := by
  ext p q
  let e : A × (B × (A × B)) ≃ A × (B × (A × B)) :=
    { toFun := fun ⟨a,b,a',b'⟩ => (a,b',a',b)
      invFun := fun ⟨a,b',a',b⟩ => (a,b,a',b')
      left_inv := by rintro ⟨a,b,a',b'⟩; rfl
      right_inv := by rintro ⟨a,b,a',b'⟩; rfl }
  let f := fun z : A × (B × (A × B)) =>
    let (a,b,a',b') := z
    ((L p.1 a * R q.2 b) * X (a,b) (a',b')) * star (L q.1 a' * R p.2 b')
  let g := fun z : A × (B × (A × B)) =>
    let (a,b,a',b') := z
    ((L p.1 a * star (R p.2 b)) * X (a,b') (a',b)) * star (L q.1 a' * star (R q.2 b'))
  have h := Fintype.sum_equiv e f g (by
    rintro ⟨a,b,a',b'⟩
    dsimp [f, g, e]
    simp only [map_mul, starRingEnd_apply, star_star]
    ring)
  have hswap (F : A × (B × (A × B)) → ℂ) :
      (∑ a' : A, ∑ b' : B, ∑ a : A, ∑ b : B, F (a,b,a',b')) = ∑ z, F z := by
    let E : (A × B) × (A × B) ≃ A × (B × (A × B)) :=
      (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)
    simpa only [Fintype.sum_prod_type, E, Equiv.trans_apply, Equiv.prodComm_apply,
      Equiv.prodAssoc_apply, Prod.swap_prod_mk] using E.sum_comp F
  calc
    _ = ∑ z, f z := by
      simpa only [transposeBob, conjSuperop, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, f] using hswap f
    _ = ∑ z, g z := h
    _ = _ := by
      symm
      simpa only [transposeBob, conjSuperop, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.map_apply, Fintype.sum_prod_type, Finset.sum_mul,
        starRingEnd_apply, g] using hswap g

lemma transposeBob_kraus_kronecker (L : U → Matrix C A ℂ) (R : U → Matrix D B ℂ) (X : Mat (A × B)) :
    transposeBob (krausApply (fun i => L i ⊗ₖ R i) X) =
      krausApply (fun i => L i ⊗ₖ (R i).map (starRingEnd ℂ)) (transposeBob X) := by
  ext p q
  change (∑ i, conjSuperop (L i ⊗ₖ R i) X) (p.1,q.2) (q.1,p.2) = _
  simp only [krausApply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun Z : Mat (C × D) => Z p q) (transposeBob_conj_kronecker (L i) (R i) X)

lemma localKraus_ppt (L : U → Matrix C A ℂ) (R : U → Matrix D B ℂ) {X : Mat (A × B)}
    (hX : (transposeBob X).PosSemidef) :
    (transposeBob (krausApply (fun i => L i ⊗ₖ R i) X)).PosSemidef := by
  rw [transposeBob_kraus_kronecker]
  exact kraus_apply_psd _ hX

end PointFeedback

end PPTKrausLemmas
section ChoiKrausLemmas

open scoped Matrix Kronecker ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq
section Choi
variable {A B : Type} [Fintype A] [Fintype B]

omit [Fintype B] in
lemma choi_kraus {m : ℕ} (K : Fin m → Matrix B A ℂ) :
    choi (krausApply K) = ∑ k, vecMulVec (fun p : A × B => K k p.2 p.1)
      (star (fun p : A × B => K k p.2 p.1)) := by
  ext p q
  simp only [choi, krausApply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, Finset.sum_eq_single q.1]
  · rw [Matrix.mul_single_apply_same, mul_one]
    rfl
  · intro i _ hi
    have hz : (K k * Matrix.single p.1 q.1 (1 : ℂ)) p.2 i = 0 := by
      apply Matrix.mul_single_apply_of_ne
      exact hi
    rw [hz, zero_mul]
  · simp

omit [Fintype B] in
private lemma fromChoi_kraus {m : ℕ} (K : Fin m → Matrix B A ℂ) :
    fromChoi (choi (krausApply K)) = krausApply K := by
  funext X
  ext b b'
  rw [choi_kraus]
  simp only [fromChoi, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    krausApply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun (i : A) (j : A) => ∑ k : Fin m, X i j * (K k b i * star (K k b' j)))]
  calc
    _ = ∑ j : A, ∑ k : Fin m, ∑ i : A, X i j * (K k b i * star (K k b' j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm (f := fun (i : A) (k : Fin m) => X i j * (K k b i * star (K k b' j)))
    _ = ∑ k : Fin m, ∑ j : A, ∑ i : A, K k b i * X i j * star (K k b' j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring


lemma fromChoi_cp_eq {M : Superop A B} (hM : CP M) : fromChoi (choi M) = M := by
  obtain ⟨m,K,hK⟩ := hM
  rw [show M = krausApply K from funext hK, fromChoi_kraus]

end Choi

end PointFeedback
end ChoiKrausLemmas

section FeedbackKrausLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

lemma local_tensor_bob_marginal (E : Superop A C) (F : Superop B D)
    (hE : IsChannel E) (hF : IsChannel F) (X : Mat (A × B)) :
    discardAlice (tensorAction E F X) = F (discardAlice X) := by
  obtain ⟨m, L, hL0, hL⟩ := hE
  obtain ⟨n, K, _, hK⟩ := hF
  have htrace (a a' : A) : (E (Matrix.single a a' 1)).trace = if a = a' then 1 else 0 := by
    have t := channel_trace (I := A) (J := C) ⟨m,L,hL0,hL⟩ (Matrix.single a a' 1)
    rw [t]
    by_cases h : a = a'
    · subst a'
      simp
    · simp [Matrix.trace, Matrix.diag_single_of_ne _ _ _ h, h]
  have hsum (X : Mat B) : F X = ∑ b, ∑ b', X b b' • F (Matrix.single b b' 1) := by
    rw [hK]
    conv_rhs => simp only [hK, ← kraus_apply_smul]
    let T : Mat B →ₗ[ℂ] Mat D :=
      { toFun := krausApply K
        map_add' := kraus_apply_add K
        map_smul' := kraus_apply_smul K }
    calc
      _ = T (∑ b, ∑ b', Matrix.single b b' (X b b')) := by
        rw [← Matrix.matrix_eq_sum_single X]
        rfl
      _ = _ := by simp [T, Matrix.smul_single, smul_eq_mul]
  ext d d'
  change (∑ c : C, tensorAction E F X (c,d) (c,d')) = F (discardAlice X) d d'
  rw [hsum]
  simp only [tensorAction, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, discardAlice]
  have he (a a' : A) : ∑ c : C, E (Matrix.single a a' 1) c c = (if a = a' then 1 else 0) := htrace a a'
  have hr (a a' : A) (b b' : B) :
    (∑ c : C, X (a,b) (a',b') * E (Matrix.single a a' 1) c c * F (Matrix.single b b' 1) d d') =
      if a = a' then X (a,b) (a',b') * F (Matrix.single b b' 1) d d' else 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, he]
    split_ifs <;> simp
  rw [Finset.sum_comm]
  have hR (a : A) : ∑ c : C, ∑ a' : A, ∑ b : B, ∑ b' : B,
      X (a,b) (a',b') * E (Matrix.single a a' 1) c c * F (Matrix.single b b' 1) d d' =
    ∑ b : B, ∑ b' : B, X (a,b) (a,b') * F (Matrix.single b b' 1) d d' := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simp_rw [Finset.sum_comm (f := fun (c : C) (b : B) => ∑ b' : B,
        X (a,b) (a,b') * E (Matrix.single a a 1) c c * F (Matrix.single b b' 1) d d')]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_comm]
      simp only [hr, if_true]
    · intro a' _ han
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero (fun b' _ => by rw [hr, if_neg han.symm])
    · simp
  simp only [hR, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

end PointFeedback

end FeedbackKrausLemmas

section CodeOutputLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B : Type} [Fintype A] [Fintype B]

private def discardKraus (a : A) : Matrix B (A × B) ℂ :=
  fun b p => if p = (a,b) then 1 else 0

lemma discardAlice_channel : IsChannel (discardAlice (A := A) (B := B)) := by
  have heq : discardAlice (A := A) (B := B) = krausApply discardKraus := by
    funext X
    ext b b'
    change (∑ a : A, X (a,b) (a,b')) = (krausApply (discardKraus (A := A) (B := B)) X) b b'
    unfold krausApply
    simp only [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, discardKraus,
      apply_ite, star_one, star_zero, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq']
    simp
  rw [heq]
  apply uniform_kraus_channel
  ext p q
  have h (a : A) : (((discardKraus (B := B) a)ᴴ * (discardKraus (B := B) a)) : Mat (A × B)) p q =
      if p = q ∧ p.1 = a then 1 else 0 := by
    rcases p with ⟨a₁,b₁⟩
    rcases q with ⟨a₂,b₂⟩
    rw [Matrix.mul_apply]
    by_cases ha : a₁ = a <;> by_cases ha' : a₂ = a <;> by_cases hb : b₁ = b₂
    all_goals
      simp [discardKraus, Matrix.conjTranspose_apply, ha, ha', hb, show b₁ = b₂ ↔ b₂ = b₁ from eq_comm,
        ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq',
        show a₁ = a₂ ↔ a₂ = a₁ from eq_comm] <;> aesop
  simp only [Matrix.sum_apply, h, Matrix.one_apply]
  by_cases hp : p = q <;> simp [hp, Finset.sum_ite_eq]

lemma discardAlice_sub (X Y : Mat (A × B)) : discardAlice (Y-X) = discardAlice Y - discardAlice X := by
  ext i j
  simp only [discardAlice, Matrix.sub_apply, Finset.sum_sub_distrib]

lemma discardAlice_psd_of_ppt {X : Mat (A × B)} (hX : (transposeBob X).PosSemidef) :
    (discardAlice X).PosSemidef := by
  have h := channel_psd discardAlice_channel hX
  exact h.transpose

lemma channel_sub {I J : Type} [Fintype I] [Fintype J] {F : Superop I J} (hF : IsChannel F)
    (X Y : Mat I) : F (Y-X) = F Y - F X := by
  obtain ⟨_, K, _, hK⟩ := hF
  rw [hK, hK, hK, kraus_apply_sub]

/-- A binary effect evaluated on a traceless Hermitian difference is bounded by half its trace norm. -/
lemma traceNorm_effect {I : Type} [Fintype I] {H T : Mat I} (hH : H.IsHermitian)
    (htr : H.trace = 0) (hT : IsEffect T) : effectProb T H ≤ traceNorm H / 2 := by
  let A := CFC.abs H
  have hnorm : traceNorm H = A.trace.re := by
    unfold traceNorm A CFC.abs
    rw [CFC.sqrt_eq_real_sqrt (star H * H) (star_mul_self_nonneg H),
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn (by simp), Matrix.star_eq_conjTranspose]
  have hplus : (A + H).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    dsimp only [A]
    rw [CFC.abs_add_self H hH.isSelfAdjoint, two_smul]
    exact add_nonneg (CFC.posPart_nonneg H) (CFC.posPart_nonneg H)
  have hminus : (A - H).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    dsimp only [A]
    rw [CFC.abs_sub_self H hH.isSelfAdjoint, two_smul]
    exact add_nonneg (CFC.negPart_nonneg H) (CFC.negPart_nonneg H)
  have hl := trace_pair_nonneg hT.1 hminus
  have hr := trace_pair_nonneg hT.2 hplus
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hl
  simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, Matrix.trace_add, Complex.sub_re,
    Complex.add_re, Matrix.mul_add, htr, Complex.zero_re, add_zero] at hr
  rw [hnorm]
  unfold effectProb
  linarith

end PointFeedback
end CodeOutputLemmas

section ChoiProbeLemmas

open scoped Matrix Kronecker MatrixOrder ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace PointFeedback

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B : Type} [Fintype A] [Fintype B]

section Reindex
variable {I J : Type} [Fintype I] [Fintype J]

lemma cp_reindex (ein : I ≃ A) (eout : J ≃ B) {M : Superop A B} (hM : CP M) :
    CP (fun X : Mat I => (M (X.submatrix ein.symm ein.symm)).submatrix eout eout) := by
  obtain ⟨m,K,hK⟩ := hM
  refine ⟨m, fun j => (K j).submatrix eout ein, ?_⟩
  intro X
  dsimp only
  rw [hK]
  ext p q
  simp only [krausApply, Matrix.sum_apply, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro j _
  let L := K j
  have hh : (L * X.submatrix ein.symm ein.symm * Lᴴ).submatrix eout eout =
      L.submatrix eout ein * X * (L.submatrix eout ein)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv _ _ eout ein eout,
      ← Matrix.submatrix_mul_equiv _ _ eout ein ein, Matrix.conjTranspose_submatrix]
    congr 2
    ext x y
    simp
  exact congrArg (fun T : Mat J => T p q) hh

end Reindex

/-- Write the matrix divergence with a uniform choice of decidable equality. -/
def simD {I : Type} [Fintype I] (alpha : ℝ) (X Y : Mat I) : EReal :=
  @sandwichedD alpha I _ (Classical.decEq I) X Y

lemma simD_eq {I : Type} [Fintype I] [d : DecidableEq I] (alpha : ℝ) (X Y : Mat I) :
    simD alpha X Y = @sandwichedD alpha I _ d X Y := by
  unfold simD
  rw [show Classical.decEq I = d from Subsingleton.elim _ _]

lemma as_channel {I J : Type} [Fintype I] [Fintype J] {d₁ d₂ : DecidableEq I}
    {F : Superop I J} (h : @IsChannel I J _ _ d₁ F) : @IsChannel I J _ _ d₂ F := by
  rwa [show d₂ = d₁ from Subsingleton.elim _ _]


end PointFeedback
end ChoiProbeLemmas


noncomputable section

open scoped Matrix MatrixOrder Kronecker ComplexOrder ComplexConjugate
open Matrix QAlgorithms PointFeedback
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P06 (traceOutput)
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P71 (SupportIncluded supportPower)

namespace RandomnessRegularized

attribute [local instance] Classical.propDecidable Classical.decEq

private lemma density_map {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {F : Superop I J} (hF : IsChannel F) {X : Mat I} (hX : IsDensityMatrix X) :
    IsDensityMatrix (F X) :=
  ⟨channel_psd hF hX.1, (channel_trace hF X).trans hX.2⟩

private lemma density_single {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    IsDensityMatrix (Matrix.single i i 1) :=
  ⟨by
      have h : Matrix.single i i (1 : ℂ) = vecMulVec (Pi.single i (1 : ℂ))
          (star (Pi.single i (1 : ℂ))) := by
        ext x y
        simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
        by_cases hx : i = x <;> by_cases hy : i = y <;> simp [hx, hy, eq_comm]
      rw [h]
      exact Matrix.posSemidef_vecMulVec_self_star _, by simp⟩

private abbrev Schedule {a b c d : ℕ} (N : Superop (Fin a × Fin b) (Fin c × Fin d)) :=
  fun _ : ℕ => fixedSlot N

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)

private abbrev Input (j : ℕ) := (Fin (P.ma j) × Fin a) × (Fin (P.mb j) × Fin b)
private abbrev Output (j : ℕ) := (Fin (P.ma j) × Fin c) × (Fin (P.mb j) × Fin d)

private def run (L : Superop (Fin a × Fin b) (Fin c × Fin d)) (m : Fin M) :
    (j : ℕ) → Mat (Input P j)
  | 0 => P.state m 0
  | j+1 => tensorAction (P.alice j) (P.bob j) (memoryCall L (run L m j))

private lemma run_real (m : Fin M) (j : ℕ) : run P N m j = P.state m j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run, ih]; rfl

private def stepLocal (j : ℕ) : Superop (Output P j) (Input P (j+1)) :=
  tensorAction (P.alice j) (P.bob j)

private lemma stepLocal_channel (hP : P.Valid) {j : ℕ} (hj : j < n) :
    IsChannel (stepLocal P j) :=
  as_channel (local_tensor_channel (as_channel (hP.2.2.2.2 j hj).2.1)
    (as_channel (hP.2.2.2.2 j hj).2.2))

private lemma run_initial_density (hP : P.Valid) (m : Fin M) :
    IsDensityMatrix (P.state m 0) := by
  have he := density_map hP.2.1 (density_single m)
  have hb := hP.2.2.1
  change IsDensityMatrix ((P.encode (Matrix.single m m 1)) ⊗ₖ P.bobInitial)
  exact ⟨he.1.kronecker hb.1, by rw [Matrix.trace_kronecker, he.2, hb.2, one_mul]⟩

private lemma run_density (hP : P.Valid) (m : Fin M) (j : ℕ) (hj : j ≤ n) :
    IsDensityMatrix (run P N m j) := by
  induction j with
  | zero => exact run_initial_density P hP m
  | succ j ih =>
    change IsDensityMatrix (stepLocal P j (memoryCall N (run P N m j)))
    have hj' : j < n := by omega
    exact density_map (stepLocal_channel P hP hj')
      (density_map (as_channel (grouped_call_channel (as_channel (hP.2.2.2.2 j hj').1)))
        (ih (by omega)))

private def decoder : Superop (Input P n) (Fin M) := P.decode ∘ discardAlice

private lemma decoder_channel (hP : P.Valid) : IsChannel (decoder P) := by
  letI : DecidableEq (Fin (P.ma n) × Fin a) := Classical.decEq _
  letI : DecidableEq (Fin (P.mb n) × Fin b) := Classical.decEq _
  have hE := discardAlice_channel (A := Fin (P.ma n) × Fin a)
    (B := Fin (P.mb n) × Fin b)
  exact as_channel (channel_composition hE (as_channel hP.2.2.2.1))

private lemma output_density (hP : P.Valid) (m : Fin M) :
    IsDensityMatrix (P.output m) := by
  have h := density_map (decoder_channel P hP) (run_density P hP m n le_rfl)
  rw [run_real] at h
  exact h

end Code

section Cq

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {m : ℕ}

private def classicalEnsemble (p : Fin m → ℝ) (X : Fin m → Mat I) : Mat (Fin m × I) :=
  ∑ i, (p i : ℂ) • ((Matrix.single i i 1) ⊗ₖ X i)

private lemma classicalEnsemble_psd {p : Fin m → ℝ} {X : Fin m → Mat I}
    (hp : ∀ i, 0 ≤ p i) (hX : ∀ i, (X i).PosSemidef) :
    (classicalEnsemble p X).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  exact ((density_single i).1.kronecker (hX i)).smul (Complex.nonneg_iff.mpr ⟨by simpa using hp i, by simp⟩)

private lemma classicalEnsemble_trace {p : Fin m → ℝ} {X : Fin m → Mat I}
    (hX : ∀ i, (X i).trace = 1) : (classicalEnsemble p X).trace = ∑ i, (p i : ℂ) := by
  simp [classicalEnsemble, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, hX]

private lemma ensemble_block (p : Fin m → ℝ) (X : Fin m → Mat I) (i i' : Fin m) :
    (Matrix.of fun u v => classicalEnsemble p X (i,u) (i',v)) =
      if i = i' then (p i : ℂ) • X i else 0 := by
  ext u v
  by_cases h : i = i'
  · subst i'
    simp [classicalEnsemble, Matrix.sum_apply, Matrix.single_apply, Matrix.kroneckerMap_apply,
      Finset.sum_ite_eq', Finset.sum_ite_eq, eq_comm]
  · simp [classicalEnsemble, Matrix.sum_apply, Matrix.single_apply, Matrix.kroneckerMap_apply,
      h, show ∀ k : Fin m, ¬ (k = i ∧ k = i') from fun k hk => h (hk.1.symm.trans hk.2),
      show ∀ k : Fin m, ¬ (i = k ∧ i' = k) from fun k hk => h (hk.1.trans hk.2.symm)]

private lemma cp_smul {F : Superop I J} (hF : CP F) (c : ℂ) (X : Mat I) :
    F (c • X) = c • F X := by
  obtain ⟨k,K,hK⟩ := hF
  rw [hK, hK, kraus_apply_smul]

private lemma idTensor_ensemble {F : Superop I J} (hF : CP F)
    (p : Fin m → ℝ) (X : Fin m → Mat I) :
    idTensorSuperop F (classicalEnsemble p X) = classicalEnsemble p (fun i => F (X i)) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  change F (of fun x y => classicalEnsemble p X (i,x) (j,y)) u v = _
  rw [ensemble_block]
  have h' := congrArg (fun Y : Mat J => Y u v) (ensemble_block p (fun t => F (X t)) i j)
  change classicalEnsemble p (fun t => F (X t)) (i,u) (j,v) = _ at h'
  rw [h']
  split
  · rw [cp_smul hF]
  · exact congrFun (congrFun (show F 0 = 0 from by simpa using cp_smul hF 0 (0 : Mat I)) u) v

end Cq

private lemma comparator_effect {m : ℕ} : @IsEffect (Fin m × Fin m) _ (Classical.decEq _) comparator := by
  have h : (comparator : Mat (Fin m × Fin m)) = diagonal (fun i => if i.1 = i.2 then 1 else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [comparator]
    · simp [comparator, Matrix.diagonal_apply_ne _ hij, hij]
  constructor
  · rw [h]
    exact Matrix.posSemidef_diagonal_iff.mpr (fun i => by split_ifs <;> simp)
  · letI : DecidableEq (Fin m × Fin m) := Classical.decEq _
    have h' : @OfNat.ofNat (Mat (Fin m × Fin m)) 1 (inferInstance) - (comparator : Mat (Fin m × Fin m)) =
        diagonal (fun i => if i.1 = i.2 then 0 else 1) := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i.1 = i.2 <;> simp [comparator, Matrix.one_apply, hi]
      · simp [comparator, Matrix.one_apply, hij]
    convert (Matrix.posSemidef_diagonal_iff.mpr (fun i : Fin m × Fin m => by
      show 0 ≤ (if i.1 = i.2 then (0 : ℂ) else 1)
      split_ifs <;> simp)) using 1

private lemma error_to_success {m : ℕ} {eps : ℝ} {X Y : Mat (Fin m × Fin m)}
    (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y)
    (hIdeal : effectProb comparator Y = 1)
    (herr : traceNorm (X - Y) / 2 ≤ eps) :
    1 - eps ≤ effectProb comparator X := by
  have htr : (X - Y).trace = 0 := by rw [Matrix.trace_sub, hX.2, hY.2, sub_self]
  letI : DecidableEq (Fin m × Fin m) := Classical.decEq _
  have hT := comparator_effect (m := m)
  have hc : IsEffect (1 - (comparator : Mat (Fin m × Fin m))) := by
    refine ⟨hT.2, ?_⟩
    simpa only [sub_sub_cancel] using hT.1
  have h := traceNorm_effect (hX.1.1.sub hY.1.1) htr hc
  have he : effectProb (1 - (comparator : Mat (Fin m × Fin m))) (X - Y) =
      1 - effectProb comparator X := by
    unfold effectProb at hIdeal ⊢
    simp only [sub_mul, one_mul, mul_sub, Matrix.trace_sub, Complex.sub_re, hX.2, hY.2,
      sub_self, zero_sub, hIdeal]
    ring
  rw [he] at h
  have hh : traceNorm (X - Y) / 2 ≤ eps := by
    convert herr using 3
  exact sub_le_comm.mp (h.trans hh)

private lemma effect_ensemble {m : ℕ} (p : Fin m → ℝ) (X : Fin m → Mat (Fin m)) :
    effectProb comparator (classicalEnsemble p X) = ∑ i, p i * (X i i i).re := by
  have hdiag : (comparator : Mat (Fin m × Fin m)) =
      diagonal (fun i => if i.1 = i.2 then 1 else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [comparator]
    · simp [comparator, hij]
  unfold effectProb
  rw [hdiag]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fintype.sum_prod_type]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum, Finset.sum_eq_single i]
  · have hi := congrArg (fun Z : Mat (Fin m) => Z i i) (ensemble_block p X i i)
    simp only [Matrix.of_apply, if_true, Matrix.smul_apply, smul_eq_mul] at hi
    simp [hi, Complex.mul_re]
  · intro j _ hij
    simp [hij.symm]
  · simp

private lemma uniform_sum {m : ℕ} (hm : 0 < m) :
    (∑ _ : Fin m, ((m : ℝ)⁻¹ : ℂ)) = 1 := by
  simp [show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne']

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)

private abbrev uniform (M : ℕ) : Fin M → ℝ := fun _ => (M : ℝ)⁻¹

private lemma cq_success (hP : P.Valid) (hM : 0 < M) {eps : ℝ}
    (herr : P.ErrorAtMost eps true) : 1 - eps ≤ effectProb comparator (P.cq (uniform M)) := by
  have hp : ∀ i : Fin M, 0 ≤ uniform M i := fun _ => by simp [uniform]
  have hpsum : (∑ i : Fin M, (uniform M i : ℂ)) = 1 := by
    simpa only [uniform, Complex.ofReal_inv] using uniform_sum hM
  change traceNorm (P.cq (uniform M) - idealCQ (uniform M)) / 2 ≤ eps at herr
  apply error_to_success (Y := idealCQ (uniform M)) _ _ _ herr
  · exact ⟨classicalEnsemble_psd hp (fun i => (output_density P hP i).1),
      (classicalEnsemble_trace (fun i => (output_density P hP i).2)).trans hpsum⟩
  · exact ⟨classicalEnsemble_psd hp (fun i => (density_single i).1),
      (classicalEnsemble_trace (fun i => (density_single i).2)).trans hpsum⟩
  · change effectProb comparator (classicalEnsemble (uniform M) (fun i => single i i 1)) = 1
    rw [effect_ensemble]
    have h := congrArg Complex.re hpsum
    simpa [Complex.re_sum, uniform] using h

end Code

end RandomnessRegularized


noncomputable section

open scoped Matrix MatrixOrder Kronecker ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Matrix QAlgorithms PointFeedback
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P06 (traceOutput)
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace RandomnessRegularized

attribute [local instance] Classical.propDecidable Classical.decEq

private lemma fromChoi_positive {I J : Type} [Fintype I] [Fintype J]
    {W : Mat (I × J)} (hW : W.PosSemidef) : CP (fromChoi W) := by
  let U := CFC.sqrt W
  let e := Fintype.equivFin (I × J)
  let K (k : Fin (Fintype.card (I × J))) : Matrix J I ℂ :=
    Matrix.of (fun y x => U (x,y) (e.symm k))
  have hU : U.IsHermitian := (CFC.sqrt_nonneg W).posSemidef.1
  have hs : U * U = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  have hK : choi (krausApply K) = W := by
    rw [choi_kraus, ← hs]
    ext p q
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, K, Matrix.of_apply, Matrix.mul_apply]
    rw [← e.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [hU.apply]
  exact ⟨_, K, fun X => congrFun (hK ▸ fromChoi_cp_eq ⟨_, K, fun _ => rfl⟩) X⟩

private def callLin {A B C D E F : Type} [Fintype A] [Fintype B]
    (W : Mat ((A × B) × (C × D))) : Mat ((E × A) × (F × B)) →ₗ[ℂ] Mat ((E × C) × (F × D)) where
  toFun := memoryCall (fromChoi W)
  map_add' X Y := by
    ext p q
    simp [memoryCall, fromChoi, add_mul, Finset.sum_add_distrib]
  map_smul' z X := by
    ext p q
    simp [memoryCall, fromChoi, Finset.mul_sum, mul_assoc]

private lemma callLin_add {A B C D E F : Type} [Fintype A] [Fintype B]
    (V W : Mat ((A × B) × (C × D))) :
    callLin (E := E) (F := F) (V + W) = callLin V + callLin W := by
  ext X p q
  simp [callLin, memoryCall, fromChoi, mul_add, Finset.sum_add_distrib]

private lemma callLin_sub {A B C D E F : Type} [Fintype A] [Fintype B]
    (V W : Mat ((A × B) × (C × D))) :
    callLin (E := E) (F := F) (V - W) = callLin V - callLin W := by
  ext X p q
  simp [callLin, memoryCall, fromChoi, mul_sub, Finset.sum_sub_distrib]

private lemma extend_positive {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
    {T : Superop I J} (hT : CP T) {X : Mat (R × I)} (hX : X.PosSemidef) :
    (idTensorSuperop T X).PosSemidef := by
  obtain ⟨k,K,hK⟩ := hT
  have h : T = krausApply K := funext hK
  rw [h]
  have eq : idTensorSuperop (krausApply K) X =
      krausApply (fun i : Fin k => (1 : Mat R) ⊗ₖ K i) X := by
    ext ⟨r,p⟩ ⟨s,q⟩
    simp [idTensorSuperop, krausApply, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ),
      ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [eq]
  exact kraus_apply_psd _ hX

private lemma callLin_positive {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] {W : Mat ((A × B) × (C × D))} (hW : W.PosSemidef)
    {X : Mat ((E × A) × (F × B))} (hX : X.PosSemidef) :
    (callLin W X).PosSemidef := by
  let ei := Equiv.prodProdProdComm E A F B
  let eo := Equiv.prodProdProdComm E C F D
  have h := (extend_positive (fromChoi_positive hW) (hX.submatrix ei.symm)).submatrix eo
  exact h

private def Cone (ppt : Bool) {A B : Type} [Fintype A] [Fintype B] (X : Mat (A × B)) : Prop :=
  (if ppt then transposeBob X else X).PosSemidef

private def Band (ppt : Bool) {A B : Type} [Fintype A] [Fintype B] (X Y : Mat (A × B)) : Prop :=
  Cone ppt (Y + X) ∧ Cone ppt (Y - X)

private lemma half_psd {I : Type} [Fintype I] {X : Mat I} (hX : X.PosSemidef) :
    ((2 : ℂ)⁻¹ • X).PosSemidef := hX.smul (by rw [Complex.nonneg_iff]; norm_num)

private lemma callLin_band {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] {V W : Mat ((A × B) × (C × D))}
    (hplus : (W + V).PosSemidef) (hminus : (W - V).PosSemidef)
    {X Y : Mat ((E × A) × (F × B))} (hXY : Band false X Y) :
    Band false (callLin V X) (callLin W Y) := by
  have hXplus : (Y + X).PosSemidef := hXY.1
  have hXminus : (Y - X).PosSemidef := hXY.2
  have hp := half_psd ((callLin_positive hplus hXplus).add (callLin_positive hminus hXminus))
  have hm := half_psd ((callLin_positive hplus hXminus).add (callLin_positive hminus hXplus))
  simp only [callLin_add, callLin_sub, LinearMap.add_apply, LinearMap.sub_apply,
    map_add, map_sub] at hp hm
  constructor
  · change (callLin W Y + callLin V X).PosSemidef
    convert hp using 1
    module
  · change (callLin W Y - callLin V X).PosSemidef
    convert hm using 1
    module

private lemma choi_transpose_call {A B C D E F : Type} [Fintype A] [Fintype B]
    (W : Mat ((A × B) × (C × D))) (X : Mat ((E × A) × (F × B))) :
    callLin (transposeBobChoi W) (transposeBob X) = transposeBob (callLin W X) := by
  ext ⟨⟨e,c⟩,⟨f,d⟩⟩ ⟨⟨e',c'⟩,⟨f',d'⟩⟩
  simp only [callLin, LinearMap.coe_mk, AddHom.coe_mk, memoryCall, fromChoi, transposeBob, transposeBobChoi,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  let term (a' : A) (b b' : B) :=
    X ((e,a),(f',b')) ((e',a'),(f,b)) * W ((a,b'),(c,d')) ((a',b),(c',d))
  change (∑ b, ∑ a', ∑ b', term a' b b') = ∑ b, ∑ a', ∑ b', term a' b' b
  rw [Finset.sum_comm (f := fun b a' => ∑ b', term a' b b'),
    Finset.sum_comm (f := fun b a' => ∑ b', term a' b' b)]
  refine Finset.sum_congr rfl fun a' _ => ?_
  exact Finset.sum_comm (f := term a')

private lemma callLin_pptBand {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] {V W : Mat ((A × B) × (C × D))}
    (hplus : (transposeBobChoi (W + V)).PosSemidef)
    (hminus : (transposeBobChoi (W - V)).PosSemidef)
    {X Y : Mat ((E × A) × (F × B))} (hXY : Band true X Y) :
    Band true (callLin V X) (callLin W Y) := by
  have he : Band false (transposeBob X) (transposeBob Y) := hXY
  have h := callLin_band (V := transposeBobChoi V) (W := transposeBobChoi W) hplus hminus he
  rw [choi_transpose_call, choi_transpose_call] at h
  exact h

private lemma local_tensor_band {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ppt : Bool) {E : Superop A C} {F : Superop B D} (hE : IsChannel E) (hF : IsChannel F)
    {X Y : Mat (A × B)} (hXY : Band ppt X Y) :
    Band ppt (tensorAction E F X) (tensorAction E F Y) := by
  obtain ⟨m,L,_,hL⟩ := hE
  obtain ⟨l,K,_,hK⟩ := hF
  rw [show E = krausApply L from funext hL, show F = krausApply K from funext hK,
    kraus_tensor_eval, kraus_tensor_eval]
  unfold Band
  rw [← kraus_apply_add, ← kraus_apply_sub]
  cases ppt
  · exact ⟨kraus_apply_psd _ hXY.1, kraus_apply_psd _ hXY.2⟩
  · exact ⟨localKraus_ppt (fun i : Fin m × Fin l => L i.1) (fun i => K i.2) hXY.1,
      localKraus_ppt (fun i : Fin m × Fin l => L i.1) (fun i => K i.2) hXY.2⟩

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)

private lemma initial_ppt (hP : P.Valid) (msg : Fin M) :
    (transposeBob (P.state msg 0)).PosSemidef := by
  have hE := (density_map hP.2.1 (density_single msg)).1
  exact hE.kronecker hP.2.2.1.1.transpose

private lemma run_band (hP : P.Valid) (ppt : Bool)
    {V W : Mat ((Fin a × Fin b) × (Fin c × Fin d))}
    (hplus : (if ppt then transposeBobChoi (W + V) else W + V).PosSemidef)
    (hminus : (if ppt then transposeBobChoi (W - V) else W - V).PosSemidef)
    (msg : Fin M) (j : ℕ) (hj : j ≤ n) :
    Band ppt (run P (fromChoi V) msg j) (run P (fromChoi W) msg j) := by
  induction j with
  | zero =>
    change Band ppt (P.state msg 0) (P.state msg 0)
    constructor
    · cases ppt
      · exact (run_initial_density P hP msg).1.add (run_initial_density P hP msg).1
      · exact (initial_ppt P hP msg).add (initial_ppt P hP msg)
    · change Cone ppt (P.state msg 0 - P.state msg 0)
      rw [sub_self]
      cases ppt <;> exact Matrix.PosSemidef.zero
  | succ j ih =>
    have hstate := ih (by omega)
    have hstep : Band ppt (callLin V (run P (fromChoi V) msg j))
        (callLin W (run P (fromChoi W) msg j)) := by
      cases ppt
      · exact callLin_band hplus hminus hstate
      · exact callLin_pptBand hplus hminus hstate
    obtain ⟨_, hAl, hBo⟩ := hP.2.2.2.2 j (by omega)
    exact local_tensor_band ppt (as_channel hAl) (as_channel hBo) hstep

private lemma comparison_decoded_le (hP : P.Valid)
    {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L)
    {S V : Mat ((Fin a × Fin b) × (Fin c × Fin d))} (h : BetaFeasible L S V)
    (msg : Fin M) : (decoder P (run P (fromChoi S) msg n) msg msg).re ≥
      (decoder P (run P L msg n) msg msg).re := by
  have hv := (run_band P hP true h.2.2.1 h.2.2.2.1 msg n le_rfl).2
  have hs := (run_band P hP false h.2.2.2.2.1 h.2.2.2.2.2.1 msg n le_rfl).2
  have hconvert (dec : DecidableEq (Fin a × Fin b)) :
      fromChoi (@choi _ _ dec L) = L := by
    rw [show dec = Classical.decEq _ from Subsingleton.elim _ _]
    exact fromChoi_cp_eq hL
  rw [hconvert] at hv
  have h1 := discardAlice_psd_of_ppt hv
  change (run P (fromChoi S) msg n - run P (fromChoi V) msg n).PosSemidef at hs
  have h2 := channel_psd (as_channel discardAlice_channel) hs
  let D : Superop (Fin (P.mb n) × Fin b) (Fin M) := P.decode
  have hD : IsChannel D := hP.2.2.2.1
  have h3 := (channel_psd hD h1).diag_nonneg (i := msg)
  have h4 := (channel_psd hD h2).diag_nonneg (i := msg)
  have hsub (X Y : Mat (Fin (P.mb n) × Fin b)) : D (X - Y) = D X - D Y :=
    channel_sub (as_channel hD) Y X
  rw [discardAlice_sub, hsub, Matrix.sub_apply] at h3 h4
  exact (Complex.re_le_re (sub_nonneg.mp h3)).trans (Complex.re_le_re (sub_nonneg.mp h4))

end Code

section Marginal

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable [Fintype E] [Fintype F]

private def bobChoi (S : Mat ((A × B) × (C × D))) : Mat (B × D) :=
  fun p q => (Fintype.card A : ℂ)⁻¹ * ∑ a : A, ∑ c : C, S ((a,p.1),(c,p.2)) ((a,q.1),(c,q.2))

private lemma bob_call (S : Mat ((A × B) × (C × D))) (hS : ChoiNS S)
    (X : Mat ((E × A) × (F × B))) :
    discardAlice (callLin S X) = idTensorSuperop (fromChoi (bobChoi S)) (discardAlice X) := by
  ext ⟨f,d⟩ ⟨f',d'⟩
  simp only [discardAlice, callLin, LinearMap.coe_mk, AddHom.coe_mk,
    memoryCall, fromChoi, idTensorSuperop, Matrix.of_apply, Fintype.sum_prod_type]
  let term (e : E) (a a' : A) (b b' : B) (c : C) :=
    X ((e,a),(f,b)) ((e,a'),(f',b')) * S ((a,b),(c,d)) ((a',b'),(c,d'))
  change (∑ e, ∑ c, ∑ a, ∑ b, ∑ a', ∑ b', term e a a' b b' c) = _
  have horder (e : E) : (∑ c, ∑ a, ∑ b, ∑ a', ∑ b', term e a a' b b' c) =
      ∑ b, ∑ b', ∑ a, ∑ a', ∑ c, term e a a' b b' c := by
    rw [Finset.sum_comm (f := fun c a => ∑ b, ∑ a', ∑ b', term e a a' b b' c)]
    simp_rw [Finset.sum_comm (f := fun c b => ∑ a', ∑ b', term e _ a' b b' c)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.sum_comm (f := fun c a' => ∑ b', term e _ a' b b' c),
      Finset.sum_comm (f := fun c b' => term e _ _ b b' c),
      Finset.sum_comm (f := fun a' b' => ∑ c, term e _ a' b b' c)]
    exact Finset.sum_comm
  simp_rw [horder]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm (a' : A) : (∑ c, term e a a' b b' c) =
      if a = a' then X ((e,a),(f,b)) ((e,a),(f',b')) * bobChoi S (b,d) (b',d') else 0 := by
    simp only [term, ← Finset.mul_sum, hS a a' b b' d d', bobChoi]
    split
    · next h => subst a'; simp [mul_assoc]
    · simp
  simp [hterm, Finset.sum_ite_eq']

end Marginal

private lemma feasible_S_psd {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {L : Superop (A × B) (C × D)} {S V : Mat ((A × B) × (C × D))}
    (h : BetaFeasible L S V) : S.PosSemidef := by
  have hp := half_psd (h.2.2.2.2.1.add h.2.2.2.2.2.1)
  convert hp using 1
  module

private lemma trace_callLin {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] (S : Mat ((A × B) × (C × D))) (X : Mat ((E × A) × (F × B))) :
    (callLin S X).trace = ∑ e : E, ∑ f : F,
      (((traceOutput S)ᵀ) * (Matrix.of fun p q : A × B => X ((e,p.1),(f,p.2)) ((e,q.1),(f,q.2)))).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, callLin, LinearMap.coe_mk,
    AddHom.coe_mk, memoryCall, fromChoi, traceOutput, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  let t (e : E) (f : F) (c : C) (d : D) (a a' : A) (b b' : B) :=
    X ((e,a),(f,b)) ((e,a'),(f,b')) * S ((a,b),(c,d)) ((a',b'),(c,d))
  have he (e : E) : (∑ c, ∑ f, ∑ d, ∑ a, ∑ b, ∑ a', ∑ b', t e f c d a a' b b') =
      ∑ f, ∑ a, ∑ b, ∑ a', ∑ b', ∑ c, ∑ d, t e f c d a a' b b' := by
    rw [Finset.sum_comm (f := fun c f => ∑ d, ∑ a, ∑ b, ∑ a', ∑ b', t e f c d a a' b b')]
    apply Finset.sum_congr rfl
    intro f _
    calc
      _ = ∑ p : (C × D), ∑ q : (A × B) × (A × B),
          t e f p.1 p.2 q.1.1 q.2.1 q.1.2 q.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := by rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
  change (∑ e, ∑ c, ∑ f, ∑ d, ∑ a, ∑ b, ∑ a', ∑ b', t e f c d a a' b b') = _
  simp_rw [he]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  symm
  calc
    _ = ∑ p : A × B, ∑ q : A × B, ∑ z : C × D, t e f z.1 z.2 q.1 p.1 q.2 p.2 := by
      simp only [Fintype.sum_prod_type, Finset.sum_mul, t]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
    _ = _ := by rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]

private lemma trace_call_bound {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] {S : Mat ((A × B) × (C × D))} (hS : S.PosSemidef)
    {X : Mat ((E × A) × (F × B))} (hX : X.PosSemidef) :
    (callLin S X).trace.re ≤ specNorm (traceOutput S) * X.trace.re := by
  let T := traceOutput S
  have hT : T.PosSemidef := by
    have hEq : T = ∑ o : C × D, S.submatrix (fun i => (i,o)) (fun i => (i,o)) := by
      ext i j
      simp [T, traceOutput, Matrix.sum_apply]
    change T.PosSemidef
    rw [hEq]
    exact Matrix.posSemidef_sum _ (fun o _ => hS.submatrix _)
  letI : DecidableEq (A × B) := Classical.decEq _
  have hTle := hT.1.isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hTle
  have hTtle : ((specNorm T : ℝ) • (1 : Mat (A × B)) - Tᵀ).PosSemidef := by
    have h := (Matrix.le_iff.mp hTle).transpose
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one] at h
    have hn : ‖T‖ = specNorm T := by unfold specNorm; congr 1
    simpa only [hn] using h
  let W (e : E) (f : F) : Mat (A × B) := Matrix.of fun p q => X ((e,p.1),(f,p.2)) ((e,q.1),(f,q.2))
  have hW (e : E) (f : F) : (W e f).PosSemidef := hX.submatrix _
  have htrace : X.trace = ∑ e, ∑ f, (W e f).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, W, Matrix.of_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
  rw [trace_callLin S X, htrace]
  simp only [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
  have hx := trace_pair_nonneg hTtle (hW e f)
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at hx
  exact hx

private lemma tr_local_map {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {L : Superop A C} {K : Superop B D} (hL : IsChannel L) (hK : IsChannel K) (X : Mat (A × B)) :
    (tensorAction L K X).trace = X.trace := by
  have h := local_tensor_channel hL hK
  exact channel_trace h X

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)
variable {S : Mat ((Fin a × Fin b) × (Fin c × Fin d))}

private lemma shadow_bob_independent (hP : P.Valid) (hS : ChoiNS S) (m m' : Fin M) (j : ℕ) (hj : j ≤ n) :
    discardAlice (run P (fromChoi S) m j) = discardAlice (run P (fromChoi S) m' j) := by
  induction j with
  | zero =>
    have h (i : Fin M) : discardAlice (run P (fromChoi S) i 0) = P.bobInitial := by
      have htr := (density_map hP.2.1 (density_single i)).2
      ext p q
      let Y : Mat (Fin (P.ma 0) × Fin a) := P.encode (single i i 1)
      change (∑ x, Y x x * P.bobInitial p q) = P.bobInitial p q
      rw [← Finset.sum_mul, show (∑ x, Y x x) = 1 from htr, one_mul]
    rw [h m, h m']
  | succ j ih =>
    obtain ⟨_,hAl,hBo⟩ := hP.2.2.2.2 j (by omega)
    let A : Superop (Fin (P.ma j) × Fin c) (Fin (P.ma (j+1)) × Fin a) := P.alice j
    let B : Superop (Fin (P.mb j) × Fin d) (Fin (P.mb (j+1)) × Fin b) := P.bob j
    change discardAlice (tensorAction A B (callLin S (run P (fromChoi S) m j))) =
      discardAlice (tensorAction A B (callLin S (run P (fromChoi S) m' j)))
    have hA : IsChannel A := hAl
    have hB : IsChannel B := hBo
    rw [local_tensor_bob_marginal A B (as_channel hA) (as_channel hB),
      local_tensor_bob_marginal A B (as_channel hA) (as_channel hB), bob_call S hS, bob_call S hS,
      ih (by omega)]

private lemma shadow_trace_bound (hP : P.Valid) (hS : S.PosSemidef) (m : Fin M) (j : ℕ) (hj : j ≤ n) :
    (run P (fromChoi S) m j).PosSemidef ∧ (run P (fromChoi S) m j).trace.re ≤ (specNorm (traceOutput S)) ^ j := by
  induction j with
  | zero =>
    have h := run_initial_density P hP m
    exact ⟨h.1, by change (P.state m 0).trace.re ≤ _; simp [h.2]⟩
  | succ j ih =>
    obtain ⟨hX, ht⟩ := ih (by omega)
    let X := run P (fromChoi S) m j
    have hlocal := stepLocal_channel P hP (show j < n by omega)
    have hpsd := callLin_positive hS hX
    change (stepLocal P j (callLin S X)).PosSemidef ∧
      (stepLocal P j (callLin S X)).trace.re ≤ (specNorm (traceOutput S)) ^ (j + 1)
    refine ⟨channel_psd hlocal hpsd, ?_⟩
    rw [channel_trace hlocal, pow_succ']
    exact (trace_call_bound hS hX).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

private lemma decoded_comp_score (hP : P.Valid) {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L)
    {V : Mat ((Fin a × Fin b) × (Fin c × Fin d))} (h : BetaFeasible L S V) (m : Fin M) :
    (∑ i, (decoder P (run P L i n) i i).re) ≤ (specNorm (traceOutput S)) ^ n := by
  calc
    _ ≤ ∑ i, (decoder P (run P (fromChoi S) i n) i i).re :=
      Finset.sum_le_sum (fun i _ => comparison_decoded_le P hP hL h i)
    _ = (decoder P (run P (fromChoi S) m n)).trace.re := by
      simp only [Matrix.trace, Complex.re_sum, Matrix.diag_apply]
      apply Finset.sum_congr rfl
      intro i _
      let D : Superop (Fin (P.mb n) × Fin b) (Fin M) := P.decode
      exact congrArg (fun X => (D X i i).re) (shadow_bob_independent P hP h.2.2.2.2.2.2 i m n le_rfl)
    _ ≤ _ := by
      rw [channel_trace (decoder_channel P hP)]
      exact (shadow_trace_bound P hP (feasible_S_psd h) m n le_rfl).2

end Code

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)

private lemma beta_score (hP : P.Valid) (hM : 0 < M)
    {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L) (hbeta : bipartiteBeta L ≤ 1) :
    ∑ i, (decoder P (run P L i n) i i).re ≤ 1 := by
  let m : Fin M := ⟨0,hM⟩
  let score := ∑ i, (decoder P (run P L i n) i i).re
  have hbound (t : ℝ) (ht : 1 < t) : score ≤ t ^ n := by
    have hInf : bipartiteBeta L < (t : EReal) := hbeta.trans_lt (by exact_mod_cast ht)
    obtain ⟨r,hr,hlt⟩ := sInf_lt_iff.mp hInf
    obtain ⟨S,V,hSV,rfl⟩ := hr
    have hn : 0 ≤ specNorm (traceOutput S) := by unfold specNorm; exact norm_nonneg _
    have hrr : specNorm (traceOutput S) ≤ t := EReal.coe_le_coe_iff.mp hlt.le
    exact (decoded_comp_score P hP hL hSV m).trans (pow_le_pow_left₀ hn hrr _)
  have hlim : Filter.Tendsto (fun t : ℝ => t ^ n) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => t ^ n) 1 := (continuous_id.pow n).continuousAt
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 1)
  exact ge_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin hbound)

private lemma cq_comparison_score (hP : P.Valid) (hM : 0 < M)
    {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L) (hbeta : bipartiteBeta L ≤ 1) :
    effectProb comparator (classicalEnsemble (uniform M) (fun i => decoder P (run P L i n))) ≤ (M : ℝ)⁻¹ := by
  rw [effect_ensemble]
  simp only [uniform, ← Finset.mul_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (beta_score P hP hM hL hbeta)
    (inv_nonneg.mpr (Nat.cast_nonneg M) : 0 ≤ (M : ℝ)⁻¹)

end Code

end RandomnessRegularized


noncomputable section

open scoped Matrix MatrixOrder Kronecker ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Matrix QAlgorithms PointFeedback Filter
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)

namespace RandomnessRegularized

/-- Entrywise description of a tensor power on the finite product basis. -/
private def copies {I : Type} (m : ℕ) (X : Mat I) : Mat (Fin m → I) :=
  Matrix.of fun x y => ∏ i, X (x i) (y i)

section MatrixPower

variable {I : Type} [Fintype I] [DecidableEq I]

private def realDiag (a : I → ℝ) : Mat I := diagonal fun i => (a i : ℂ)

private def conjugate (U : unitaryGroup I ℂ) (X : Mat I) : Mat I :=
  Unitary.conjStarAlgAut ℝ (Mat I) U X

private lemma conjugate_eq (U : unitaryGroup I ℂ) (X : Mat I) :
    conjugate U X = (U : Mat I) * X * (U : Mat I)ᴴ := rfl

private lemma conjugate_psd (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef) :
    (conjugate U X).PosSemidef := by
  rw [conjugate_eq]
  exact hX.mul_mul_conjTranspose_same _

private lemma conjugate_trace (U : unitaryGroup I ℂ) (X : Mat I) : (conjugate U X).trace = X.trace := by
  rw [conjugate_eq, Matrix.trace_mul_comm, ← mul_assoc]
  change ((star (U : Mat I) * (U : Mat I)) * X).trace = _
  rw [Unitary.coe_star_mul_self, one_mul]

private lemma realDiag_psd (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) : (realDiag a).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr (fun i => RCLike.ofReal_nonneg.mpr (ha i))

private lemma spectral_conjugate {X : Mat I} (hX : X.PosSemidef) :
    X = conjugate hX.1.eigenvectorUnitary (realDiag hX.1.eigenvalues) :=
  hX.1.spectral_theorem

private lemma supportPower_conjugate (U : unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef)
    (r : ℝ) : supportPower (conjugate U X) r = conjugate U (supportPower X r) := by
  unfold supportPower
  exact cfc_unitary U X hX.1 _

private lemma supportPower_diag (a : I → ℝ) (r : ℝ) :
    supportPower (realDiag a) r = realDiag (fun i => if a i = 0 then 0 else a i ^ r) := by
  unfold supportPower realDiag
  exact cfc_real_diagonal _ _

omit [DecidableEq I] in
private lemma copies_mul (n : ℕ) (A B : Mat I) : copies n (A * B) = copies n A * copies n B := by
  ext x y
  simp only [copies, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun k j => A (x k) j * B j (y k))

omit [Fintype I] in
private lemma copies_diag (n : ℕ) (a : I → ℝ) :
    copies n (realDiag a) = realDiag (fun x => ∏ k, a (x k)) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [copies, realDiag, Complex.ofReal_prod]
  · have hxy : ∃ k, x k ≠ y k := by
      by_contra! hnone
      exact h (funext hnone)
    obtain ⟨k, hk⟩ := hxy
    simp only [realDiag, Matrix.diagonal_apply_ne _ h, copies, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ hk)

omit [Fintype I] [DecidableEq I] in
private lemma copies_adjoint (n : ℕ) (A : Mat I) : copies n Aᴴ = (copies n A)ᴴ := by
  ext i j
  simp only [copies, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

omit [Fintype I] in
private lemma copies_one (n : ℕ) : copies n (1 : Mat I) = 1 := by
  have h (I : Type) [DecidableEq I] : realDiag (fun _ : I => 1) = (1 : Mat I) := by
    simp [realDiag, ← Matrix.diagonal_one]
  rw [← h I, copies_diag]
  simpa using h (Fin n → I)

private def copiesU (n : ℕ) (U : unitaryGroup I ℂ) : unitaryGroup (Fin n → I) ℂ :=
  ⟨copies n (U : Mat I), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, ← copies_adjoint, ← copies_mul,
      show (U : Mat I) * (U : Mat I)ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.2, copies_one])⟩

private lemma copies_conjugate (n : ℕ) (U : unitaryGroup I ℂ) (A : Mat I) :
    copies n (conjugate U A) = conjugate (copiesU n U) (copies n A) := by
  simp only [conjugate_eq, copies_mul, copies_adjoint, copiesU]

private lemma copies_psd (n : ℕ) {A : Mat I} (hA : A.PosSemidef) : (copies n A).PosSemidef := by
  rw [spectral_conjugate hA, copies_conjugate, copies_diag]
  exact conjugate_psd _ (realDiag_psd _ fun i => Finset.prod_nonneg fun k _ => hA.eigenvalues_nonneg (i k))

private lemma supported_prod_power {K : Type} [Fintype K] (x : K → ℝ) (hx : ∀ k, 0 ≤ x k) (r : ℝ) :
    (∏ k, if x k = 0 then 0 else x k ^ r) =
      if (∏ k, x k) = 0 then 0 else (∏ k, x k) ^ r := by
  classical
  by_cases h : ∃ k, x k = 0
  · obtain ⟨k,hk⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]),
      if_pos (Finset.prod_eq_zero (Finset.mem_univ k) hk)]
  · push Not at h
    simp only [h, if_false, if_neg (Finset.prod_ne_zero_iff.mpr (fun k _ => h k))]
    exact (Real.finsetProd_rpow Finset.univ x (fun k _ => hx k) r)

private lemma copies_supportPower (n : ℕ) {A : Mat I} (hA : A.PosSemidef) (r : ℝ) :
    copies n (supportPower A r) = supportPower (copies n A) r := by
  rw [spectral_conjugate hA, supportPower_conjugate _ (realDiag_psd _ hA.eigenvalues_nonneg),
    supportPower_diag, copies_conjugate, copies_conjugate, copies_diag, copies_diag,
    supportPower_conjugate _ (realDiag_psd _ fun i =>
      Finset.prod_nonneg fun k _ => hA.eigenvalues_nonneg (i k)), supportPower_diag]
  congr 2
  funext i
  exact supported_prod_power _ (fun k => hA.eigenvalues_nonneg (i k)) r

omit [DecidableEq I] in
private lemma copies_trace (n : ℕ) (A : Mat I) : (copies n A).trace = A.trace ^ n := by
  exact (Fintype.sum_pow (fun i => A i i) n).symm

private lemma copies_density (n : ℕ) {A : Mat I} (hA : IsDensityMatrix A) :
    IsDensityMatrix (copies n A) :=
  ⟨copies_psd n hA.1, by rw [copies_trace, hA.2, one_pow]⟩

private lemma copies_rawTrace (a : ℝ) (n : ℕ) {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    rawTrace a (copies n X) (copies n Y) = (rawTrace a X Y) ^ n := by
  have hS : sandwich a (copies n X) (copies n Y) = copies n (sandwich a X Y) := by
    let t := (1 - a) / (2 * a)
    change supportPower (copies n Y) t * copies n X * supportPower (copies n Y) t =
      copies n (supportPower Y t * X * supportPower Y t)
    rw [← copies_supportPower n hY]
    simp only [copies_mul]
  change (supportPower (sandwich a (copies n X) (copies n Y)) a).trace.re =
    (supportPower (sandwich a X Y) a).trace.re ^ n
  rw [hS, ← copies_supportPower n (sandwich_psd hX hY), copies_trace]
  let z := (supportPower (sandwich a X Y) a).trace
  have hz := (Complex.nonneg_iff.mp (spectralPower_psd (sandwich_psd (a := a) hX hY) a).trace_nonneg).2
  have hreal : ((z.re : ℝ) : ℂ) = z := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · simpa only [Complex.ofReal_im] using hz
  change (z ^ n).re = z.re ^ n
  calc
    (z ^ n).re = (((z.re : ℂ) ^ n) : ℂ).re := congrArg (fun w : ℂ => (w ^ n).re) hreal.symm
    _ = z.re ^ n := by rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma copies_support (n : ℕ) {X Y : Mat I} (hY : Y.PosSemidef) (h : SupportIncluded X Y) :
    SupportIncluded (copies n X) (copies n Y) := by
  let U := hY.1.eigenvectorUnitary
  let p := supportPower Y (-1)
  have hp : Y * (1 - p * Y) = 0 := by
    let a := hY.1.eigenvalues
    have hYeq : Y = conjugate U (realDiag a) := spectral_conjugate hY
    have hpeq : p = conjugate U (realDiag (fun i => if a i = 0 then 0 else (a i) ^ (-1 : ℝ))) := by
      dsimp only [p]
      rw [hYeq, supportPower_conjugate _ (realDiag_psd _ hY.eigenvalues_nonneg), supportPower_diag]
    let f := Unitary.conjStarAlgAut ℝ (Mat I) U
    rw [hYeq, hpeq]
    change f (realDiag a) * (1 - f (realDiag _ ) * f (realDiag a)) = 0
    rw [← map_one f, ← map_mul, ← map_sub, ← map_mul, ← map_zero f]
    have hd : realDiag a * (1 - realDiag (fun i => if a i = 0 then 0 else a i ^ (-1 : ℝ)) * realDiag a) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : a i = 0
        · simp [realDiag, Matrix.diagonal_mul, hi]
        · simp [realDiag, Matrix.diagonal_mul, hi, Real.rpow_neg_one, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hi]
      · simp [realDiag, Matrix.diagonal_mul, Matrix.one_apply, hij]
    exact congrArg f hd
  have hz : X * (1 - p * Y) = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    apply h
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hp, Matrix.zero_mulVec]
  have hfactor : X = (X * p) * Y := by
    simpa only [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, Matrix.mul_assoc] using hz
  rw [show copies n X = (copies n (X * p)) * copies n Y by
    rw [← copies_mul, ← hfactor]]
  rw [SupportIncluded, Matrix.mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp _ _

end MatrixPower

section TensorWires

variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R] [DecidableEq I]

private lemma cp_matrix_unit_expansion {F : Superop I J} (hF : CP F) (X : Mat I) :
    F X = ∑ a, ∑ b, X a b • F (Matrix.single a b 1) := by
  obtain ⟨q,K,hK⟩ := hF
  rw [hK]
  conv_rhs => simp only [hK, ← kraus_apply_smul]
  let L : Mat I →ₗ[ℂ] Mat J :=
    { toFun := krausApply K, map_add' := kraus_apply_add K, map_smul' := kraus_apply_smul K }
  calc
    _ = L (∑ a, ∑ b, Matrix.single a b (X a b)) := by
      rw [← Matrix.matrix_eq_sum_single X]
      rfl
    _ = _ := by simp [L, Matrix.smul_single, smul_eq_mul]

private def tensorWire (n : ℕ) (R I : Type) : ((Fin n → R) × (Fin n → I)) ≃ (Fin n → R × I) :=
  { toFun := fun p k => (p.1 k,p.2 k)
    invFun := fun x => (fun k => (x k).1, fun k => (x k).2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private lemma product_call (n : ℕ) {F : Superop I J} (hF : CP F) (X : Mat (R × I)) :
    idTensorSuperop (piSuperop (fun _ : Fin n => F))
      ((copies n X).submatrix (tensorWire n R I) (tensorWire n R I)) =
    (copies n (idTensorSuperop F X)).submatrix (tensorWire n R J) (tensorWire n R J) := by
  ext ⟨p,y⟩ ⟨q,z⟩
  simp only [idTensorSuperop, piSuperop, Matrix.of_apply, Matrix.submatrix_apply, copies]
  change (∑ x : Fin n → I, ∑ w : Fin n → I,
    (∏ k, X (p k,x k) (q k,w k)) *
      ∏ k, F (Matrix.single (x k) (w k) 1) (y k) (z k)) =
    ∏ k, F (Matrix.of fun i j => X (p k,i) (q k,j)) (y k) (z k)
  have hx (k : Fin n) : F (Matrix.of fun i j => X (p k,i) (q k,j)) (y k) (z k) =
    ∑ i : I, ∑ j : I, X (p k,i) (q k,j) * F (single i j 1) (y k) (z k) := by
    rw [cp_matrix_unit_expansion hF]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  simp_rw [hx]
  rw [Fintype.prod_sum]
  simp_rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private lemma product_kraus_eval {K : Type} [Fintype K] (n : ℕ)
    (A : K → Matrix J I ℂ) (X : Mat (Fin n → I)) :
    piSuperop (fun _ : Fin n => krausApply A) X =
      krausApply (fun k : Fin n → K => (Matrix.of fun y x => ∏ j, A (k j) (y j) (x j)) :
        (Fin n → K) → Matrix (Fin n → J) (Fin n → I) ℂ) X := by
  have hSingle (y z : J) (i j : I) :
      krausApply A (single i j 1) y z = ∑ k, A k y i * star (A k z j) := by
    simp only [krausApply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
    · intro l _ hl
      rw [Matrix.mul_single_apply_of_ne _ i j y l hl (A k), zero_mul]
    · simp
  ext y z
  simp only [piSuperop, Matrix.of_apply, hSingle]
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  conv_rhs => simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul,
    Matrix.conjTranspose_apply, Matrix.of_apply, ← Complex.star_def, map_prod]
  let T (x w : Fin n → I) (k : Fin n → K) :=
    X x w * ∏ j, A (k j) (y j) (x j) * star (A (k j) (z j) (w j))
  change (∑ x, ∑ w, ∑ k, T x w k) = _
  simp_rw [Finset.sum_comm (f := fun (w : Fin n → I) (k : Fin n → K) => T _ w k)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [T, Finset.prod_mul_distrib]
  rw [star_prod]
  ring

private lemma product_cp (n : ℕ) {F : Superop I J} (hF : CP F) :
    CP (piSuperop (fun _ : Fin n => F)) := by
  obtain ⟨m,K,hK⟩ := hF
  rw [show F = krausApply K from funext hK]
  let A (k : Fin n → Fin m) : Matrix (Fin n → J) (Fin n → I) ℂ :=
    Matrix.of fun y x => ∏ j, K (k j) (y j) (x j)
  let e := (Fintype.equivFin (Fin n → Fin m)).symm
  refine ⟨_, A ∘ e, fun X => ?_⟩
  rw [product_kraus_eval]
  exact (e.sum_comp fun k => A k * X * (A k)ᴴ).symm

private lemma product_channel (n : ℕ) {F : Superop I J} (hF : IsChannel F) :
    IsChannel (piSuperop (fun _ : Fin n => F)) := by
  obtain ⟨m,K,hNorm,hK⟩ := hF
  rw [show F = krausApply K from funext hK]
  let A (k : Fin n → Fin m) : Matrix (Fin n → J) (Fin n → I) ℂ :=
    Matrix.of fun y x => ∏ j, K (k j) (y j) (x j)
  have ha : ∑ k, (A k)ᴴ * A k = 1 := by
    ext x y
    change (∑ k, (A k)ᴴ * A k) x y = _
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply,
      star_prod, ← Finset.prod_mul_distrib]
    let t (i : Fin n) (k : Fin m) (j : J) := star (K k j (x i)) * K k j (y i)
    change (∑ c : Fin n → Fin m, ∑ j : Fin n → J, ∏ i, t i (c i) (j i)) = _
    have hInner (c : Fin n → Fin m) :
        (∑ j : Fin n → J, ∏ i, t i (c i) (j i)) = ∏ i, ∑ j, t i (c i) j :=
      (Fintype.prod_sum (fun i j => t i (c i) j)).symm
    simp_rw [hInner]
    rw [← Fintype.prod_sum (fun i k => ∑ j, t i k j)]
    dsimp only [t]
    have hNorm' (i j : I) : ∑ k : Fin m, ∑ o : J, star (K k o i) * K k o j = (1 : Mat I) i j := by
      have h := congrArg (fun M : Mat I => M i j) hNorm
      simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    simp_rw [hNorm']
    exact congrFun (congrFun (copies_one (I := I) n) x) y
  have hEq : piSuperop (fun _ : Fin n => krausApply K) = krausApply A :=
    funext (product_kraus_eval n K)
  rw [hEq]
  exact uniform_kraus_channel A ha

end TensorWires

section SpectralBounds

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma re_diag_conj (U : unitaryGroup I ℂ) (a : I → ℝ) (i : I) :
    (conjugate U (realDiag a) i i).re = ∑ j, ‖(U : Mat I) i j‖ ^ 2 * a j := by
  rw [conjugate_eq]
  rw [Matrix.mul_apply]
  simp only [realDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    show (fun z : ℂ => z.re) = Complex.reCLM from rfl, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((U : Mat I) i j * (a j : ℂ)) * star ((U : Mat I) i j)).re = _
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma row_weights_sum (U : unitaryGroup I ℂ) (i : I) :
    (∑ j, ‖(U : Mat I) i j‖ ^ 2) = 1 := by
  have h := re_diag_conj U (fun _ => 1) i
  have hdiag : realDiag (fun _ : I => 1) = 1 := by simp [realDiag, ← Matrix.diagonal_one]
  simpa [hdiag, conjugate, Matrix.one_apply] using h.symm

private lemma trace_supportPower_diag {X : Mat I} (hX : X.PosSemidef) {a : ℝ} (ha : 0 < a) :
    (supportPower X a).trace.re = ∑ i, hX.1.eigenvalues i ^ a := by
  conv_lhs => rw [spectral_conjugate hX, supportPower_conjugate _ (realDiag_psd _ hX.eigenvalues_nonneg),
    supportPower_diag, conjugate_trace]
  simp only [realDiag, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : hX.1.eigenvalues i = 0 <;> simp [h, Real.zero_rpow ha.ne']

private lemma diag_rpow_le_supportPower {X : Mat I} (hX : X.PosSemidef) {a : ℝ} (ha : 1 ≤ a) (i : I) :
    (X i i).re ^ a ≤ (supportPower X a i i).re := by
  rw [spectral_conjugate hX, supportPower_conjugate _ (realDiag_psd _ hX.eigenvalues_nonneg),
    supportPower_diag, re_diag_conj, re_diag_conj]
  have hpow (j : I) : (if hX.1.eigenvalues j = 0 then 0 else hX.1.eigenvalues j ^ a) =
      hX.1.eigenvalues j ^ a := by
    by_cases h : hX.1.eigenvalues j = 0 <;> simp [h, Real.zero_rpow (by linarith : a ≠ 0)]
  simp only [hpow]
  exact (convexOn_rpow ha).map_sum_le (fun j _ => sq_nonneg _)
    (row_weights_sum _ i) (fun j _ => hX.eigenvalues_nonneg j)

private lemma conjugate_comp (U V : unitaryGroup I ℂ) (X : Mat I) :
    conjugate U (conjugate V X) = conjugate (U * V) X := by
  have h : ((U * V : unitaryGroup I ℂ) : Mat I) = (U : Mat I) * (V : Mat I) := rfl
  simp only [conjugate_eq, h, Matrix.conjTranspose_mul, mul_assoc]

private lemma trace_supportPower_mono {X Y : Mat I} (hX : X.PosSemidef) (hXY : X ≤ Y)
    {a : ℝ} (ha : 1 ≤ a) : (supportPower X a).trace.re ≤ (supportPower Y a).trace.re := by
  have hY := (hX.nonneg.trans hXY).posSemidef
  let U := hX.1.eigenvectorUnitary
  let Z := conjugate (star U) Y
  have hZ := conjugate_psd (star U) hY
  have hle : realDiag hX.1.eigenvalues ≤ Z := by
    have h := conjugate_psd (star U) (Matrix.le_iff.mp hXY)
    apply Matrix.le_iff.mpr
    change (conjugate (star U) Y - realDiag hX.1.eigenvalues).PosSemidef
    have heq : conjugate (star U) X = realDiag hX.1.eigenvalues := by
      conv_lhs => rw [spectral_conjugate hX]
      change conjugate (star U) (conjugate U (realDiag hX.1.eigenvalues)) = _
      rw [conjugate_comp, Unitary.star_mul_self]
      simp [conjugate_eq]
    have hsub : conjugate (star U) (Y - X) = Z - conjugate (star U) X :=
      map_sub (Unitary.conjStarAlgAut ℝ (Mat I) (star U)) Y X
    rw [hsub, heq] at h
    exact h
  rw [trace_supportPower_diag hX (by linarith : 0 < a)]
  have htrace : (supportPower Z a).trace = (supportPower Y a).trace := by
    unfold Z
    rw [supportPower_conjugate _ hY, conjugate_trace]
  rw [← htrace]
  change _ ≤ (∑ i, supportPower Z a i i).re
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hd := Complex.re_le_re ((Matrix.le_iff.mp hle).diag_nonneg (i := i))
  have hh : hX.1.eigenvalues i ≤ (Z i i).re := by
    simpa [realDiag, sub_nonneg] using hd
  exact (Real.rpow_le_rpow (hX.eigenvalues_nonneg i) hh (by linarith)).trans
    (diag_rpow_le_supportPower hZ ha i)

private lemma supportPower_pos_smul {X : Mat I} (hX : X.PosSemidef) {c : ℝ} (hc : 0 < c)
    (r : ℝ) : supportPower (c • X) r = (c ^ r) • supportPower X r := by
  let U := hX.1.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℝ (Mat I) U
  let x := hX.1.eigenvalues
  have hd : c • realDiag x = realDiag (fun i => c * x i) := by
    ext i j
    by_cases h : i = j <;> simp [realDiag, Matrix.diagonal, h, Complex.real_smul]
  rw [spectral_conjugate hX]
  change supportPower (c • f (realDiag x)) r = c ^ r • supportPower (f (realDiag x)) r
  rw [← show f (c • realDiag x) = c • f (realDiag x) from
    f.toAlgEquiv.toLinearEquiv.map_smul c _, hd]
  change supportPower (conjugate U (realDiag (fun i => c * x i))) r =
    c ^ r • supportPower (conjugate U (realDiag x)) r
  rw [supportPower_conjugate _ (realDiag_psd _ (fun i => mul_nonneg hc.le (hX.eigenvalues_nonneg i))),
    supportPower_conjugate _ (realDiag_psd _ hX.eigenvalues_nonneg), supportPower_diag, supportPower_diag]
  let g (v : ℝ) := if v = 0 then 0 else v ^ r
  change f (realDiag (fun i => g (c * x i))) = c ^ r • f (realDiag (fun i => g (x i)))
  rw [← show f (c ^ r • realDiag (fun i => g (x i))) = c ^ r • f (realDiag (fun i => g (x i))) from
    f.toAlgEquiv.toLinearEquiv.map_smul (c ^ r) _]
  apply congrArg f
  ext i j
  by_cases h : i = j
  · subst j
    have hx : 0 ≤ x i := hX.eigenvalues_nonneg i
    by_cases hz : x i = 0 <;> simp [realDiag, g, hc.ne', hz, Real.mul_rpow hc.le hx, Complex.real_smul]
  · simp [realDiag, Matrix.diagonal, h]

private lemma rawTrace_mono_left {X X' Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : X ≤ X') {a : ℝ} (ha : 1 ≤ a) : rawTrace a X Y ≤ rawTrace a X' Y := by
  let S := supportPower Y ((1-a)/(2*a))
  have hS : S.IsHermitian := (spectralPower_psd hY _).1
  have hle : S * X * S ≤ S * X' * S := by
    apply Matrix.le_iff.mpr
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    simpa only [hS.eq] using (Matrix.le_iff.mp h).mul_mul_conjTranspose_same S
  exact trace_supportPower_mono (sandwich_psd (a := a) hX hY) hle ha

private lemma rawTrace_scale {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 1 < a) :
    rawTrace a (p • X) (q • Y) = (p ^ a * q ^ (1-a)) * rawTrace a X Y := by
  let t := (1-a)/(2*a)
  let S := supportPower Y t
  change (supportPower (supportPower (q • Y) t * (p • X) * supportPower (q • Y) t) a).trace.re = _
  rw [supportPower_pos_smul hY hq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  let c := q ^ t * (p * q ^ t)
  change (supportPower (c • sandwich a X Y) a).trace.re = _
  rw [supportPower_pos_smul (sandwich_psd hX hY) (by dsimp [c]; positivity),
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hqa : (q ^ t * q ^ t) ^ a = q ^ (1-a) := by
    rw [← Real.rpow_add hq, ← Real.rpow_mul hq.le]
    congr 1
    dsimp [t]
    field_simp
    ring
  rw [show c = p * (q ^ t * q ^ t) by dsimp [c]; ring, Real.mul_rpow hp.le (by positivity), hqa]
  rfl

end SpectralBounds

section Pinching

variable {I K : Type} [Fintype I] [DecidableEq I]

private lemma realDiag_smul (a : I → ℝ) (c : ℝ) : c • realDiag a = realDiag (fun i => c * a i) := by
  ext i j
  by_cases h : i = j <;> simp [realDiag, Matrix.diagonal, h, Complex.real_smul]

private lemma conjugate_smul (U : unitaryGroup I ℂ) (X : Mat I) (c : ℝ) :
    conjugate U (c • X) = c • conjugate U X :=
  (Unitary.conjStarAlgAut ℝ (Mat I) U).toAlgEquiv.toLinearEquiv.map_smul c X

private def pinched [DecidableEq K] (g : I → K) (B : Mat I) : Mat I :=
  Matrix.of fun i j => if g i = g j then B i j else 0

private lemma block_diagonalization [Fintype K] [DecidableEq K] (g : I → K) (a : K → ℝ) {B : Mat I}
    (hB : B.PosSemidef) : ∃ (U : unitaryGroup I ℂ) (b : I → ℝ), (∀ i, 0 ≤ b i) ∧
      pinched g B = conjugate U (realDiag b) ∧ realDiag (a ∘ g) = conjugate U (realDiag (a ∘ g)) ∧
      ∀ i j, g i ≠ g j → (U : Mat I) i j = 0 := by
  classical
  let F (k : K) := {i : I // g i = k}
  let e : (Σ k, F k) ≃ I := Equiv.sigmaFiberEquiv g
  let Bk (k : K) : Mat (F k) := B.submatrix Subtype.val Subtype.val
  have hBk (k : K) : (Bk k).PosSemidef := hB.submatrix _
  let V (k : K) := (hBk k).1.eigenvectorUnitary
  let b₀ (x : Σ k, F k) := (hBk x.1).1.eigenvalues x.2
  let R := reindexAlgEquiv ℂ ℂ e
  have hR (X : Mat (Σ k, F k)) (i j : I) : R X i j = X (e.symm i) (e.symm j) := rfl
  have hRstar (X : Mat (Σ k, F k)) : R Xᴴ = (R X)ᴴ := by
    ext i j
    simp only [hR, Matrix.conjTranspose_apply]
  have hRdiag (t : (Σ k, F k) → ℝ) : R (realDiag t) = realDiag (t ∘ e.symm) := by
    ext i j
    simp only [hR, realDiag, Matrix.diagonal, Function.comp_apply, Matrix.of_apply,
      Equiv.apply_eq_iff_eq]
  have hV : (blockDiagonal' (fun k => (V k : Mat (F k)))) *
      (blockDiagonal' (fun k => (V k : Mat (F k))))ᴴ = 1 := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have h : (fun k => (V k : Mat (F k)) * (V k : Mat (F k))ᴴ) = 1 := by
      funext k
      exact Matrix.mem_unitaryGroup_iff.mp (V k).2
    rw [h, Matrix.blockDiagonal'_one]
  let U : unitaryGroup I ℂ := ⟨R (blockDiagonal' fun k => (V k : Mat (F k))),
    Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose, ← hRstar, ← map_mul, hV, map_one])⟩
  have hcast (k l : K) (h : k = l) (x : F k) :
      ((cast (congrArg F h) x : F l) : I) = (x : I) := by
    subst l
    rfl
  have hpinch : R (blockDiagonal' Bk) = pinched g B := by
    ext i j
    rw [hR, Matrix.blockDiagonal'_apply]
    change (if h : g i = g j then B i (((cast (congrArg F h.symm) (⟨j, rfl⟩ : F (g j))) : F (g i)) : I)
      else 0) = (if g i = g j then B i j else 0)
    split
    · rename_i h
      rw [hcast _ _ h.symm]
    · rfl
  have hconj (d : (k : K) → F k → ℝ) :
      R (blockDiagonal' fun k => conjugate (V k) (realDiag (d k))) =
      conjugate U (realDiag (fun i => d (e.symm i).1 (e.symm i).2)) := by
    have hdiag : blockDiagonal' (fun k => realDiag (d k)) =
        realDiag (fun x : Σ k, F k => d x.1 x.2) := Matrix.blockDiagonal'_diagonal _
    simp only [conjugate_eq, Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_conjTranspose,
      map_mul, hRstar, hdiag, hRdiag, Function.comp_def, U]
  refine ⟨U, b₀ ∘ e.symm, fun i => (hBk (e.symm i).1).eigenvalues_nonneg _, ?_, ?_, ?_⟩
  · rw [← hpinch]
    change R (blockDiagonal' Bk) = conjugate U (realDiag (fun i => (hBk (e.symm i).1).1.eigenvalues (e.symm i).2))
    rw [← hconj (fun k => (hBk k).1.eigenvalues)]
    have h : Bk = fun k => conjugate (V k) (realDiag fun j => (hBk k).1.eigenvalues j) := by
      funext k
      exact spectral_conjugate (hBk k)
    exact congrArg (fun M => R (blockDiagonal' M)) h
  · have hconst (k : K) : realDiag (fun _ : F k => a k) = (a k) • (1 : Mat (F k)) := by
      simpa [realDiag, ← Matrix.diagonal_one] using (realDiag_smul (fun _ : F k => 1) (a k)).symm
    have heq (k : K) : conjugate (V k) (realDiag fun _ : F k => a k) = realDiag fun _ => a k := by
      rw [hconst, conjugate_smul]
      simp [conjugate]
    have h := hconj (fun k _ => a k)
    simp only [heq] at h
    have hdiag : blockDiagonal' (fun k => realDiag (fun _ : F k => a k)) =
        realDiag (fun x : Σ k, F k => a x.1) := Matrix.blockDiagonal'_diagonal _
    rw [hdiag] at h
    rw [hRdiag] at h
    exact h
  · intro i j hij
    change R (blockDiagonal' fun k => (V k : Mat (F k))) i j = 0
    rw [hR, Matrix.blockDiagonal'_apply]
    exact dif_neg hij

private lemma gram_sum_le [Fintype K] (M : K → Mat I) :
    (∑ k, M k)ᴴ * (∑ k, M k) ≤ (Fintype.card K : ℝ) • ∑ k, (M k)ᴴ * M k := by
  let G (i j : K) := (M i - M j)ᴴ * (M i - M j)
  have hG : (∑ i, ∑ j, G i j).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ =>
      Matrix.posSemidef_conjTranspose_mul_self _
  have h₁ : (∑ i : K, ∑ _j : K, (M i)ᴴ * M i) =
      (Fintype.card K : ℝ) • ∑ i, (M i)ᴴ * M i := by
    simp only [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul, Finset.sum_nsmul]
  have h₂ : (∑ _i : K, ∑ j : K, (M j)ᴴ * M j) =
      (Fintype.card K : ℝ) • ∑ i, (M i)ᴴ * M i := by
    rw [Finset.sum_comm, h₁]
  have h₃ : (∑ i, ∑ j, (M i)ᴴ * M j) = (∑ i, M i)ᴴ * (∑ j, M j) := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have h₄ : (∑ i, ∑ j, (M j)ᴴ * M i) = (∑ i, M i)ᴴ * (∑ j, M j) := by
    rw [Finset.sum_comm, h₃]
  have hEq : (∑ i, ∑ j, G i j) = (2 : ℝ) •
      ((Fintype.card K : ℝ) • (∑ i, (M i)ᴴ * M i) - (∑ i, M i)ᴴ * (∑ j, M j)) := by
    simp only [G, Matrix.conjTranspose_sub, sub_mul, mul_sub, Finset.sum_sub_distrib,
      h₁, h₂, h₃, h₄, two_smul]
    abel
  rw [hEq] at hG
  have h := hG.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h

private lemma pinched_psd_and_bound [Fintype K] [DecidableEq K] (g : I → K) {B : Mat I} (hB : B.PosSemidef) :
    (pinched g B).PosSemidef ∧ B ≤ (Fintype.card K : ℝ) • pinched g B := by
  classical
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change B = Mᴴ * M at hM
  let E (k : K) : Mat I := diagonal fun i => if g i = k then 1 else 0
  have hE : (∑ k, E k) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [E, Matrix.sum_apply]
    · simp [E, Matrix.sum_apply, hij]
  have hsum : (∑ k, M * E k) = M := by rw [← Finset.mul_sum, hE, mul_one]
  have hp : (∑ k, (M * E k)ᴴ * (M * E k)) = pinched g B := by
    have hstar (k : K) : (E k)ᴴ = E k := by
      simp [E, Matrix.diagonal_conjTranspose, apply_ite]
    have hterm (k : K) : (M * E k)ᴴ * (M * E k) = E k * (B * E k) := by
      rw [Matrix.conjTranspose_mul, hstar, mul_assoc, ← mul_assoc Mᴴ, ← hM]
    simp only [hterm]
    ext i j
    by_cases hij : g i = g j
    · simp [pinched, Matrix.sum_apply, E, Matrix.diagonal_mul, Matrix.mul_diagonal, hij,
        ite_mul, mul_ite]
    · have hz (k : K) : (E k * (B * E k)) i j = 0 := by
        simp only [E, Matrix.diagonal_mul, Matrix.mul_diagonal]
        split_ifs with hi hj <;> simp_all
      simp [pinched, Matrix.sum_apply, hz, hij]
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self _
  · simpa only [hsum, hp, ← hM] using gram_sum_le (fun k => M * E k)

private def multiplicities (n : ℕ) (x : Fin n → I) : I → Fin (n + 1) :=
  fun i => ⟨(Finset.univ.filter fun k => x k = i).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k => x k = i))⟩

private lemma tensor_realDiag_multiplicities (n : ℕ) (a : I → ℝ) :
    copies n (realDiag a) = realDiag ((fun c : I → Fin (n + 1) => ∏ i, a i ^ (c i).val) ∘ multiplicities n) := by
  rw [copies_diag]
  congr 1
  funext x
  simpa only [Function.comp_apply, multiplicities, Finset.prod_const] using
    (Finset.prod_fiberwise' Finset.univ x a).symm

private def pinchingProjector [DecidableEq K] (g : I → K) (k : K) : Mat I :=
  diagonal (fun i => if g i = k then 1 else 0)

private lemma pinchingProjector_star [DecidableEq K] (g : I → K) (k : K) :
    (pinchingProjector g k)ᴴ = pinchingProjector g k := by
  rw [pinchingProjector, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  split_ifs <;> simp_all

private lemma pinching_channel [Fintype K] [DecidableEq K] (g : I → K) : IsChannel (pinched g) := by
  have hEq : pinched g = krausApply (pinchingProjector g) := by
    funext X
    ext i j
    simp only [krausApply, pinchingProjector_star, Matrix.sum_apply]
    conv_rhs => simp only [pinchingProjector, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : g i = g j
    · simp [pinched, h, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]
    · have hz (k : K) : ¬ (g j = k ∧ g i = k) := fun hk => h (hk.2.trans hk.1.symm)
      simp [pinched, h, mul_ite, ite_mul, ← ite_and, hz]
  rw [hEq]
  apply uniform_kraus_channel
  ext i j
  by_cases h : i = j
  · subst j
    simp [pinchingProjector_star, pinchingProjector, Matrix.diagonal_mul_diagonal,
      Matrix.sum_apply, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · simp [pinchingProjector_star, pinchingProjector, Matrix.diagonal_mul_diagonal, Matrix.sum_apply,
      Matrix.diagonal_apply_ne _ h, Matrix.one_apply, h]

private lemma pinching_keeps_diag [DecidableEq K] (g : I → K) (a : I → ℝ) :
    pinched g (realDiag a) = realDiag a := by
  ext i j
  by_cases h : i = j
  · subst j; simp [pinched]
  · simp [pinched, realDiag, Matrix.diagonal_apply_ne _ h]

end Pinching

section Flagged

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

private def flagHom : (K → Mat I) →⋆ₐ[ℝ] Mat (I × K) where
  toRingHom := Matrix.blockDiagonalRingHom I K ℂ
  commutes' c := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases h : k = l <;> by_cases h' : i = j <;>
      simp [Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply, h, h']
  map_star' X := (Matrix.blockDiagonal_conjTranspose X).symm

private lemma flag_psd (X : K → Mat I) (hX : ∀ k, (X k).PosSemidef) :
    (Matrix.blockDiagonal X).PosSemidef := by
  let Y : K → Mat I := fun k => CFC.sqrt (X k)
  have hroot (k : K) : (Y k)ᴴ * Y k = X k := by
    have hH := (CFC.sqrt_nonneg (X k)).posSemidef.1
    exact hH.eq ▸ CFC.sqrt_mul_sqrt_self _ (hX k).nonneg
  have hY : (star Y) * Y = X := by
    funext k
    exact hroot k
  have h : flagHom (star Y * Y) = star (flagHom Y) * flagHom Y := by rw [map_mul, map_star]
  rw [hY] at h
  rw [show Matrix.blockDiagonal X = flagHom X from rfl, h, Matrix.star_eq_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma flag_supportPower (X : K → Mat I) (hX : ∀ k, (X k).PosSemidef) (r : ℝ) :
    supportPower (Matrix.blockDiagonal X) r = Matrix.blockDiagonal (fun i => supportPower (X i) r) := by
  let u (k : K) := (hX k).1.eigenvectorUnitary
  let d (k : K) := (hX k).1.eigenvalues
  let V : K → Mat I := fun k => u k
  let U : unitaryGroup (I × K) ℂ := ⟨flagHom V, Matrix.mem_unitaryGroup_iff.mpr (by
    change flagHom V * star (flagHom V) = 1
    rw [← map_star, ← map_mul, ← map_one flagHom]
    congr 1
    funext k
    exact Matrix.mem_unitaryGroup_iff.mp (u k).2)⟩
  have hspec (p : K → I → ℝ) : Matrix.blockDiagonal (fun k => conjugate (u k) (realDiag (p k))) =
      conjugate U (realDiag (fun ik => p ik.2 ik.1)) := by
    simp only [conjugate_eq, Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_conjTranspose]
    congr 2
    exact Matrix.blockDiagonal_diagonal _
  have h1 : Matrix.blockDiagonal X = conjugate U (realDiag (fun ik => d ik.2 ik.1)) := by
    rw [← hspec]
    congr 1
    funext k
    exact spectral_conjugate (hX k)
  have hp : (realDiag (fun ik : I × K => d ik.2 ik.1)).PosSemidef :=
    realDiag_psd _ fun ik => (hX ik.2).eigenvalues_nonneg ik.1
  rw [h1, supportPower_conjugate _ hp, supportPower_diag,
    ← hspec (fun k i => if d k i = 0 then 0 else d k i ^ r)]
  congr 1
  funext k
  have hp' : (realDiag (d k)).PosSemidef := realDiag_psd _ (hX k).eigenvalues_nonneg
  rw [show X k = conjugate (u k) (realDiag (d k)) from spectral_conjugate (hX k),
    supportPower_conjugate _ hp', supportPower_diag]

private lemma flag_rawTrace (a : ℝ) (X Y : K → Mat I)
    (hX : ∀ k, (X k).PosSemidef) (hY : ∀ k, (Y k).PosSemidef) :
    rawTrace a (Matrix.blockDiagonal X) (Matrix.blockDiagonal Y) = ∑ k, rawTrace a (X k) (Y k) := by
  have hs : sandwich a (Matrix.blockDiagonal X) (Matrix.blockDiagonal Y) =
      Matrix.blockDiagonal (fun k => sandwich a (X k) (Y k)) := by
    change supportPower (Matrix.blockDiagonal Y) _ * Matrix.blockDiagonal X * supportPower (Matrix.blockDiagonal Y) _ = _
    rw [flag_supportPower Y hY, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    rfl
  change (supportPower (sandwich a _ _) a).trace.re = _
  rw [hs, flag_supportPower _ (fun k => sandwich_psd (hX k) (hY k)),
    Matrix.trace_blockDiagonal, Complex.re_sum]
  rfl

private lemma flag_support {X Y : K → Mat I} (h : ∀ k, SupportIncluded (X k) (Y k)) :
    SupportIncluded (Matrix.blockDiagonal X) (Matrix.blockDiagonal Y) := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have hm (M : K → Mat I) (i : I) (k : K) :
      (Matrix.blockDiagonal M *ᵥ v) (i,k) = (M k *ᵥ fun j => v (j,k)) i := by
    simp [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type, ite_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq']
  have h0 (k : K) : Y k *ᵥ (fun i => v (i,k)) = 0 := by
    funext i
    rw [← hm Y i k, hv]
    rfl
  funext ⟨i,k⟩
  rw [hm]
  have hk := h k (LinearMap.mem_ker.mpr (h0 k))
  rw [show X k *ᵥ (fun i => v (i,k)) = 0 from LinearMap.mem_ker.mp hk]
  rfl

private lemma flag_discard_eq (X : K → Mat I) :
    discardAlice ((Matrix.blockDiagonal X).submatrix (Equiv.prodComm K I) (Equiv.prodComm K I)) = ∑ k, X k := by
  ext i j
  simp [discardAlice, Matrix.blockDiagonal_apply, Matrix.sum_apply]

private lemma flag_discard_channel : IsChannel (fun X : Mat (I × K) =>
    discardAlice (X.submatrix (Equiv.prodComm K I) (Equiv.prodComm K I))) := by
  letI : DecidableEq (I × K) := inferInstance
  letI : DecidableEq (K × I) := Classical.decEq _
  have h := reindex_channel (Equiv.prodComm K I)
  exact channel_composition h (as_channel discardAlice_channel)

end Flagged

section DivergenceCalculus

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private lemma cp_psd {F : Superop I J} (hF : CP F) {X : Mat I} (hX : X.PosSemidef) :
    (F X).PosSemidef := by
  obtain ⟨m,K,hK⟩ := hF
  rw [hK]
  exact kraus_apply_psd K hX

private def cpLinearMap {F : Superop I J} (hF : CP F) : Mat I →ₗ[ℂ] Mat J where
  toFun := F
  map_add' X Y := by
    obtain ⟨m,K,hK⟩ := hF
    simp only [hK, kraus_apply_add]
  map_smul' c X := by
    obtain ⟨m,K,hK⟩ := hF
    simp only [hK, kraus_apply_smul, RingHom.id_apply]

private lemma cp_mono {F : Superop I J} (hF : CP F) {X Y : Mat I} (h : X ≤ Y) : F X ≤ F Y := by
  apply Matrix.le_iff.mpr
  have hP := cp_psd hF (Matrix.le_iff.mp h)
  change (cpLinearMap hF (Y - X)).PosSemidef at hP
  rw [map_sub] at hP
  exact hP

private lemma support_of_le {X Y : Mat I} (hX : X.PosSemidef) (h : X ≤ Y) : SupportIncluded X Y := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  apply (hX.dotProduct_mulVec_zero_iff v).mp
  have hq := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, hv, zero_sub, dotProduct_neg, neg_nonneg] at hq
  exact hq.antisymm (hX.dotProduct_mulVec_nonneg _)

private lemma sandwiched_not_bot {a : ℝ} (ha : 1 < a) {X Y : Mat I}
    (hX : IsDensityMatrix X) (hY : Y.PosSemidef) : sandwichedD a X Y ≠ ⊥ := by
  by_cases hs : SupportIncluded X Y
  · rw [(sandwichedD_of_support ha hX hY hs).2]
    exact EReal.coe_ne_bot _
  · simp [sandwichedD, ha, hs]

private lemma support_of_div_le_real {a u : ℝ} (ha : 1 < a) {X Y : Mat I}
    (h : sandwichedD a X Y ≤ (u : EReal)) : SupportIncluded X Y := by
  by_contra hn
  simp [sandwichedD, ha, hn] at h

private lemma rawTrace_le_of_div_le {a u : ℝ} (ha : 1 < a) {X Y : Mat I}
    (hX : IsDensityMatrix X) (hY : Y.PosSemidef) (h : sandwichedD a X Y ≤ (u : EReal)) :
    rawTrace a X Y ≤ (2 : ℝ) ^ ((a - 1) * u) := by
  obtain ⟨hp,he⟩ := sandwichedD_of_support ha hX hY (support_of_div_le_real ha h)
  rw [he, EReal.coe_le_coe_iff, div_le_iff₀ (sub_pos.mpr ha), mul_comm u] at h
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
  rwa [Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1) hp] at hh

private lemma rawTrace_mono_of_div_le {a : ℝ} (ha : 1 < a) {X Y : Mat I} {U V : Mat J}
    (hX : IsDensityMatrix X) (hY : Y.PosSemidef) (hs : SupportIncluded X Y)
    (hU : IsDensityMatrix U) (hV : V.PosSemidef) (h : sandwichedD a U V ≤ sandwichedD a X Y) :
    rawTrace a U V ≤ rawTrace a X Y := by
  obtain ⟨hp,he⟩ := sandwichedD_of_support ha hX hY hs
  rw [he] at h
  have hh := rawTrace_le_of_div_le ha hU hV h
  rwa [mul_div_cancel₀ _ (sub_ne_zero.mpr ha.ne'), Real.rpow_logb (by norm_num : 0 < (2 : ℝ))
    (by norm_num : (2 : ℝ) ≠ 1) hp] at hh

private lemma support_zero (Y : Mat I) : SupportIncluded (0 : Mat I) Y := by
  intro v _
  simp [LinearMap.mem_ker, Matrix.mulVecLin_apply]

private lemma rawTrace_zero_left (a : ℝ) (Y : Mat I) : rawTrace a 0 Y = 0 := by
  have h : supportPower (0 : Mat I) a = 0 := by
    unfold supportPower
    rw [cfc_apply_zero]
    simp
  change (supportPower (supportPower Y _ * 0 * supportPower Y _) a).trace.re = _
  simp [h]

private lemma extend_cp {R : Type} [Fintype R] [DecidableEq R] {F : Superop I J} (hF : CP F) :
    CP (idTensorSuperop (R := R) F) := by
  obtain ⟨k,K,hK⟩ := hF
  have h : F = krausApply K := funext hK
  rw [h]
  refine ⟨k, fun i => (1 : Mat R) ⊗ₖ K i, fun X => ?_⟩
  ext ⟨r,p⟩ ⟨s,q⟩
  simp [idTensorSuperop, krausApply, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ),
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma div_reindex {a : ℝ} (ha : 1 < a) (e : J ≃ I) {X Y : Mat I}
    (hX : IsDensityMatrix X) (hY : Y.PosSemidef) :
    sandwichedD a (X.submatrix e e) (Y.submatrix e e) = sandwichedD a X Y := by
  have hX' : IsDensityMatrix (X.submatrix e e) := ⟨hX.1.submatrix e, (reindex_trace e).trans hX.2⟩
  have h := sandwiched_channel_mono (reindex_channel e.symm) ha hX' (hY.submatrix e)
  have hx (T : Mat I) : (T.submatrix e e).submatrix e.symm e.symm = T := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact le_antisymm (sandwiched_channel_mono (reindex_channel e) ha hX hY)
    (by simpa only [hx] using h)

private lemma arbitrary_probe_le {R : Type} [Fintype R] [DecidableEq R] {a : ℝ} (ha : 1 < a)
    {E F : Superop I J} (hE : IsChannel E) (hF : CP F) {X : Mat (R × I)} (hX : IsDensityMatrix X) :
    sandwichedD a (idTensorSuperop E X) (idTensorSuperop F X) ≤ channelD (sandwichedD a) E F := by
  let e := Fintype.equivFin R
  let ei := Equiv.prodCongr e.symm (Equiv.refl I)
  let ej := Equiv.prodCongr e.symm (Equiv.refl J)
  let Y := X.submatrix ei ei
  have hY : IsDensityMatrix Y := ⟨hX.1.submatrix ei, (reindex_trace ei).trans hX.2⟩
  have hZ : IsDensityMatrix (idTensorSuperop E X) :=
    ⟨channel_psd (extend_channel hE) hX.1, (channel_trace (extend_channel hE) X).trans hX.2⟩
  have hW := cp_psd (extend_cp (R := R) hF) hX.1
  have h := div_reindex ha ej hZ hW
  have h' (T : Superop I J) : idTensorSuperop T Y = (idTensorSuperop T X).submatrix ej ej := rfl
  rw [← h, ← h' E, ← h' F]
  unfold channelD
  apply le_iSup_of_le (Fintype.card R)
  let z : {X : Mat (Fin (Fintype.card R) × I) // IsDensityMatrix X} := ⟨Y,hY⟩
  letI : DecidableEq J := Classical.decEq J
  have hDec (δ δ' : DecidableEq (Fin (Fintype.card R) × J)) (A B : Mat (Fin (Fintype.card R) × J)) :
      @sandwichedD a _ _ δ A B = @sandwichedD a _ _ δ' A B :=
    congrArg (fun d => @sandwichedD a _ _ d A B) (Subsingleton.elim _ _)
  have hh := le_iSup (fun ρ : {X : Mat (Fin (Fintype.card R) × I) // IsDensityMatrix X} =>
    sandwichedD a (idTensorSuperop E ρ.1) (idTensorSuperop F ρ.1)) z
  exact (hDec _ _ _ _).le.trans hh

end DivergenceCalculus

section ClassicalInput

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private lemma realDiag_basis (p : I → ℝ) :
    realDiag p = ∑ i, (p i : ℂ) • single i i 1 := by
  ext j k
  by_cases h : j = k
  · subst k; simp [realDiag, Matrix.sum_apply, Matrix.single_apply, Finset.sum_ite_eq, eq_comm]
  · simp [realDiag, Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply_ne _ h,
      show ∀ i, ¬ (i = j ∧ i = k) from fun i hi => h (hi.1.symm.trans hi.2)]

private lemma density_basis (i : I) : IsDensityMatrix (single i i (1 : ℂ)) := by
  have h : single i i (1 : ℂ) = realDiag (fun j => if j = i then 1 else 0) := by
    ext j k
    by_cases hj : j = k
    · subst k; by_cases hi : i = j <;> simp [realDiag, Matrix.single_apply, hi, eq_comm]
    · simp [realDiag, Matrix.diagonal, Matrix.single_apply, hj, show ¬ (i = j ∧ i = k) from fun h => hj (h.1.symm.trans h.2)]
  refine ⟨?_, by simp⟩
  rw [h]
  exact realDiag_psd _ (fun j => by split_ifs <;> norm_num)

private lemma support_diag_pos {p q : I → ℝ} (h : SupportIncluded (realDiag p) (realDiag q))
    {i : I} (hp : 0 < p i) (hq : 0 ≤ q i) : 0 < q i := by
  refine lt_of_le_of_ne hq ?_
  intro hzero
  have hv : (realDiag q).mulVecLin (Pi.single i 1) = 0 := by
    ext j
    by_cases hji : j = i <;> simp [realDiag, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, hji, hzero.symm]
  have hs := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr hv))
  have hi := congrFun hs i
  have hz : p i = 0 := by
    simpa [realDiag, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal] using hi
  exact hp.ne' hz

private lemma support_reindex_conj {U : unitaryGroup I ℂ} {X Y : Mat I}
    (h : SupportIncluded (conjugate U X) (conjugate U Y)) : SupportIncluded X Y := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  let w := (U : Mat I) *ᵥ v
  have hu : (U : Mat I)ᴴ * (U : Mat I) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hW (T : Mat I) : conjugate U T *ᵥ w = (U : Mat I) *ᵥ (T *ᵥ v) := by
    rw [conjugate_eq, Matrix.mul_assoc]
    dsimp only [w]
    simp only [← Matrix.mulVec_mulVec]
    have hw : (U : Mat I)ᴴ *ᵥ ((U : Mat I) *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
    rw [hw]
  have hz : conjugate U Y *ᵥ w = 0 := by rw [hW, hv, Matrix.mulVec_zero]
  have he := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr hz))
  change conjugate U X *ᵥ w = 0 at he
  rw [hW] at he
  have hV := congrArg (fun x => (U : Mat I)ᴴ *ᵥ x) he
  rwa [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec, Matrix.mulVec_zero] at hV

private lemma rawTrace_diagonal {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {a : ℝ} (ha : 1 < a) : rawTrace a (realDiag p) (realDiag q) = ∑ i, p i ^ a * q i ^ (1-a) := by
  let t := (1-a)/(2*a)
  let s (i : I) := if q i = 0 then 0 else q i ^ t
  have hd : supportPower (realDiag q) t = realDiag s := supportPower_diag q t
  have hZ : sandwich a (realDiag p) (realDiag q) = realDiag (fun i => s i * p i * s i) := by
    change supportPower (realDiag q) t * realDiag p * supportPower (realDiag q) t = _
    rw [hd]
    simp only [realDiag, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]
  change (supportPower (sandwich a _ _) a).trace.re = _
  rw [hZ, supportPower_diag]
  simp only [realDiag, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : q i = 0
  · simp [s, hi, Real.zero_rpow (by linarith : 1-a ≠ 0)]
  · have hqi := lt_of_le_of_ne (hq i) (Ne.symm hi)
    have hs : 0 ≤ s i := by simp [s, hi, Real.rpow_nonneg (hq i)]
    rw [show (if s i * p i * s i = 0 then 0 else (s i * p i * s i) ^ a) =
      (s i * p i * s i) ^ a by split_ifs with hz <;> simp [hz, Real.zero_rpow (by linarith : a ≠ 0)]]
    rw [show s i * p i * s i = p i * (s i * s i) by ring, Real.mul_rpow (hp i) (mul_nonneg hs hs)]
    congr 1
    rw [show s i = q i ^ t from if_neg hi, ← Real.rpow_add hqi, ← Real.rpow_mul hqi.le]
    congr 1
    dsimp [t]
    field_simp
    ring

private lemma rawTrace_conjugate {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (a : ℝ) (U : unitaryGroup I ℂ) :
    rawTrace a (conjugate U X) (conjugate U Y) = rawTrace a X Y := by
  let f := Unitary.conjStarAlgAut ℝ (Mat I) U
  have he : sandwich a (conjugate U X) (conjugate U Y) = conjugate U (sandwich a X Y) := by
    change supportPower (conjugate U Y) _ * conjugate U X * supportPower (conjugate U Y) _ = _
    rw [supportPower_conjugate U hY]
    change f _ * f _ * f _ = f _
    rw [← map_mul, ← map_mul]
    rfl
  change (supportPower (sandwich a (conjugate U X) (conjugate U Y)) a).trace.re = _
  rw [he, supportPower_conjugate _ (sandwich_psd hX hY), conjugate_trace]
  rfl

private lemma div_chain_commuting {E F : Superop I J} (hE : IsChannel E) (hF : CP F)
    {a u : ℝ} (ha : 1 < a) (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (U : unitaryGroup I ℂ) (X Y : Mat I)
    (hX : IsDensityMatrix X) (hs : SupportIncluded X Y)
    (hXp : X = conjugate U (realDiag p)) (hYq : Y = conjugate U (realDiag q))
    (hbound : ∀ rho : Mat I, IsDensityMatrix rho → sandwichedD a (E rho) (F rho) ≤ (u : EReal)) :
    SupportIncluded (E X) (F Y) ∧ rawTrace a (E X) (F Y) ≤ (2 : ℝ) ^ ((a - 1) * u) * rawTrace a X Y := by
  let V (i : I) := conjugate U (single i i (1 : ℂ))
  have hV (i : I) : IsDensityMatrix (V i) :=
    ⟨conjugate_psd _ (density_basis i).1, (conjugate_trace _ _).trans (density_basis i).2⟩
  have hYM : Y.PosSemidef := hYq ▸ conjugate_psd U (realDiag_psd q hq)
  have hbase : SupportIncluded (realDiag p) (realDiag q) := by
    rw [hXp, hYq] at hs
    exact support_reindex_conj hs
  let EX (i : I) := p i • E (V i)
  let FY (i : I) := q i • F (V i)
  let A := Matrix.blockDiagonal EX
  let B := Matrix.blockDiagonal FY
  have hEX (i : I) : (EX i).PosSemidef :=
    (smul_nonneg (hp i) (channel_psd hE (hV i).1).nonneg).posSemidef
  have hFY (i : I) : (FY i).PosSemidef :=
    (smul_nonneg (hq i) (cp_psd hF (hV i).1).nonneg).posSemidef
  have hEeq : ∑ i, EX i = E X := by
    rw [hXp, realDiag_basis]
    change _ = cpLinearMap (channel_cp (as_channel hE)) ((Unitary.conjStarAlgAut ℂ _ U) (∑ i, (p i : ℂ) • single i i 1))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    rfl
  have hFeq : ∑ i, FY i = F Y := by
    rw [hYq, realDiag_basis]
    change _ = cpLinearMap hF ((Unitary.conjStarAlgAut ℂ _ U) (∑ i, (q i : ℂ) • single i i 1))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    rfl
  have hAs : IsDensityMatrix A := by
    refine ⟨flag_psd EX hEX, ?_⟩
    change (Matrix.blockDiagonal EX).trace = _
    rw [Matrix.trace_blockDiagonal, ← Matrix.trace_sum, hEeq, channel_trace hE, hX.2]
  have hBs : B.PosSemidef := flag_psd FY hFY
  have hcomponents (i : I) : SupportIncluded (EX i) (FY i) ∧
      rawTrace a (EX i) (FY i) ≤ (2 : ℝ) ^ ((a - 1) * u) * (p i ^ a * q i ^ (1-a)) := by
    by_cases hz : p i = 0
    · have h0 : EX i = 0 := by simp [EX,hz]
      rw [h0, rawTrace_zero_left]
      exact ⟨support_zero _, mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _))⟩
    · have hpi := lt_of_le_of_ne (hp i) (Ne.symm hz)
      have hqi := support_diag_pos hbase hpi (hq i)
      have hi := hbound _ (hV i)
      have hEV : IsDensityMatrix (E (V i)) := ⟨channel_psd hE (hV i).1, (channel_trace hE _).trans (hV i).2⟩
      have hFV := cp_psd hF (hV i).1
      refine ⟨?_, ?_⟩
      · have hs' := support_of_div_le_real ha hi
        intro v hv
        simp only [EX, FY, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
          smul_eq_zero, hpi.ne', hqi.ne', false_or] at hv ⊢
        exact LinearMap.mem_ker.mp (hs' (LinearMap.mem_ker.mpr hv))
      · change rawTrace a (p i • E (V i)) (q i • F (V i)) ≤ _
        rw [rawTrace_scale hEV.1 hFV hpi hqi ha, mul_comm ((2 : ℝ) ^ _) _]
        exact mul_le_mul_of_nonneg_left (rawTrace_le_of_div_le ha hEV hFV hi) (by positivity)
  have hU := flag_discard_channel (I := J) (K := I)
  have hAC : discardAlice (A.submatrix (Equiv.prodComm I J) (Equiv.prodComm I J)) = E X :=
    (flag_discard_eq EX).trans hEeq
  have hBC : discardAlice (B.submatrix (Equiv.prodComm I J) (Equiv.prodComm I J)) = F Y :=
    (flag_discard_eq FY).trans hFeq
  have hD := sandwiched_channel_mono hU ha hAs hBs
  rw [hAC, hBC] at hD
  have hsupport := flag_support (fun i => (hcomponents i).1)
  obtain ⟨_,he⟩ := sandwichedD_of_support ha hAs hBs hsupport
  have hEY : IsDensityMatrix (E X) := ⟨channel_psd hE hX.1, (channel_trace hE _).trans hX.2⟩
  have hFY' := cp_psd hF hYM
  refine ⟨support_of_div_le_real ha (he ▸ hD), (rawTrace_mono_of_div_le ha hAs hBs hsupport hEY hFY' hD).trans ?_⟩
  change rawTrace a (Matrix.blockDiagonal EX) (Matrix.blockDiagonal FY) ≤ _
  rw [flag_rawTrace _ _ _ hEX hFY]
  calc
    _ ≤ ∑ i, (2 : ℝ) ^ ((a - 1) * u) * (p i ^ a * q i ^ (1-a)) :=
      Finset.sum_le_sum fun i _ => (hcomponents i).2
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      rw [hXp, hYq, rawTrace_conjugate (realDiag_psd p hp) (realDiag_psd q hq), rawTrace_diagonal hp hq ha]

end ClassicalInput

section ChainRegularization

variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R] [DecidableEq I] [DecidableEq J] [DecidableEq R]

private lemma support_of_copies {k : ℕ} (hk : 0 < k) {X Y : Mat I}
    (h : SupportIncluded (copies k X) (copies k Y)) : SupportIncluded X Y := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  let w (x : Fin k → I) := ∏ j, v (x j)
  have hmv (T : Mat I) (x : Fin k → I) : (copies k T *ᵥ w) x = ∏ j, (T *ᵥ v) (x j) := by
    simp only [mulVec, dotProduct, copies, Matrix.of_apply, w, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i z => T (x i) z * v z)).symm
  have hy : copies k Y *ᵥ w = 0 := by
    funext x
    rw [hmv, hv]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,hk⟩ : Fin k)) rfl
  have hx := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr hy))
  funext i
  have hzero : (copies k X *ᵥ w) (fun _ => i) = 0 := congrFun hx _
  rw [hmv, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hzero
  exact eq_zero_of_pow_eq_zero hzero

private lemma support_conjugate (U : unitaryGroup I ℂ) {X Y : Mat I} (h : SupportIncluded X Y) :
    SupportIncluded (conjugate U X) (conjugate U Y) := by
  have h' : SupportIncluded (conjugate (star U) (conjugate U X)) (conjugate (star U) (conjugate U Y)) := by
    have h1 (Z : Mat I) : conjugate 1 Z = Z := by simp [conjugate_eq]
    simpa only [conjugate_comp, Unitary.star_mul_self, h1] using h
  exact support_reindex_conj h'

private lemma unitary_conj_channel (U : unitaryGroup I ℂ) : IsChannel (conjugate U) := by
  have h (X : Mat I) : conjugate U X = krausApply (fun _ : Fin 1 => (U : Mat I)) X := by
    simp [conjugate_eq, krausApply, Fin.sum_univ_one]
  rw [funext h]
  apply uniform_kraus_channel
  simpa only [Fin.sum_univ_one, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)

private lemma power_chain_bound {a s : ℝ} (ha : 1 < a) (m : ℕ) (hm : 0 < m)
    {E F : Superop I J} (hE : IsChannel E) (hF : CP F)
    {X Y : Mat (R × I)} (hX : IsDensityMatrix X) (hY : Y.PosSemidef) (hs : SupportIncluded X Y)
    (hbound : channelD (sandwichedD a) (piSuperop (fun _ : Fin m => E))
      (piSuperop (fun _ : Fin m => F)) ≤ ((m : ℝ) * s : ℝ)) :
    SupportIncluded (idTensorSuperop E X) (idTensorSuperop F Y) ∧
    (rawTrace a (idTensorSuperop E X) (idTensorSuperop F Y)) ^ m ≤
      ((m+1 : ℕ) : ℝ) ^ ((Fintype.card (R × I) : ℝ) * a) *
        (2 : ℝ) ^ ((a - 1) * ((m : ℝ) * s)) * (rawTrace a X Y) ^ m := by
  let W := hY.1.eigenvectorUnitary
  let Wm := copiesU m W
  let g := multiplicities (I := R × I) m
  let b (k : (R × I) → Fin (m+1)) : ℝ := ∏ i, hY.1.eigenvalues i ^ (k i).val
  let H := conjugate (star Wm) (copies m X)
  let P := conjugate Wm (pinched g H)
  let T := copies m Y
  have hT : T = conjugate Wm (realDiag (b ∘ g)) := by
    conv_lhs => unfold T; rw [spectral_conjugate hY]
    change copies m (conjugate W (realDiag hY.1.eigenvalues)) = _
    rw [copies_conjugate, tensor_realDiag_multiplicities]
  have hH := conjugate_psd (star Wm) (copies_psd m hX.1)
  have hback (Z : Mat (Fin m → R × I)) : conjugate Wm (conjugate (star Wm) Z) = Z := by
    rw [conjugate_comp, Unitary.mul_star_self]
    simp [conjugate_eq]
  let Pinch (Z : Mat (Fin m → R × I)) := conjugate Wm (pinched g (conjugate (star Wm) Z))
  have hPinch : IsChannel Pinch := by
    have h1 := channel_composition (unitary_conj_channel (star Wm)) (pinching_channel g)
    have h2 := channel_composition h1 (unitary_conj_channel Wm)
    exact h2
  have hPinchT : Pinch T = T := by
    have hW (Z : Mat (Fin m → R × I)) : conjugate (star Wm) (conjugate Wm Z) = Z := by
      rw [conjugate_comp, Unitary.star_mul_self]; simp [conjugate_eq]
    change conjugate Wm (pinched g (conjugate (star Wm) T)) = T
    rw [hT, hW, pinching_keeps_diag]
  have hP : IsDensityMatrix P := by
    change IsDensityMatrix (Pinch (copies m X))
    have hx := copies_density m hX
    exact ⟨channel_psd hPinch hx.1, (channel_trace hPinch _).trans hx.2⟩
  have hTpsd : T.PosSemidef := copies_psd m hY
  have hsT : SupportIncluded (copies m X) T := copies_support m hY hs
  have hsP : SupportIncluded P T := by
    have h := map_support (channel_cp (as_channel hPinch)) (copies_psd m hX.1) hTpsd hsT
    rwa [hPinchT] at h
  have hdiv := sandwiched_channel_mono hPinch ha (copies_density m hX) hTpsd
  rw [hPinchT] at hdiv
  have hPinchQ : rawTrace a P T ≤ (rawTrace a X Y) ^ m :=
    (rawTrace_mono_of_div_le ha (copies_density m hX) hTpsd hsT hP hTpsd hdiv).trans_eq
      (copies_rawTrace a m hX.1 hY)
  let v : ℝ := Fintype.card ((R × I) → Fin (m+1))
  have hv : 0 < v := by
    dsimp only [v]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hpin : copies m X ≤ v • P := by
    have h := conjugate_psd Wm (Matrix.le_iff.mp (pinched_psd_and_bound g hH).2)
    apply Matrix.le_iff.mpr
    change (v • P - copies m X).PosSemidef
    rw [show conjugate Wm (v • pinched g H - H) = v • P - copies m X by
      rw [show ∀ A B : Mat (Fin m → R × I), conjugate Wm (A-B) = conjugate Wm A - conjugate Wm B from
        fun A B => map_sub (Unitary.conjStarAlgAut ℝ _ Wm) A B,
        conjugate_smul, show conjugate Wm H = copies m X from hback _]] at h
    exact h
  obtain ⟨V,p,hp,hPV,hTV,_⟩ := block_diagonalization g b hH
  let U := Wm * V
  have hpEq : P = conjugate U (realDiag p) := by
    change conjugate Wm (pinched g H) = _
    rw [hPV, conjugate_comp]
  have hqEq : T = conjugate U (realDiag (b ∘ g)) := by
    conv_lhs => rw [hT]
    conv_lhs => arg 2; rw [hTV]
    rw [conjugate_comp]
  let e := tensorWire m R I
  let f := tensorWire m R J
  let Em := piSuperop (fun _ : Fin m => E)
  let Fm := piSuperop (fun _ : Fin m => F)
  let A : Superop (Fin m → R × I) (Fin m → R × J) := fun Z =>
    (idTensorSuperop Em (Z.submatrix e e)).submatrix f.symm f.symm
  let B : Superop (Fin m → R × I) (Fin m → R × J) := fun Z =>
    (idTensorSuperop Fm (Z.submatrix e e)).submatrix f.symm f.symm
  have hA : IsChannel A := by
    have h1 := channel_composition (reindex_channel e) (extend_channel (product_channel m hE))
    have h2 := channel_composition h1 (reindex_channel f.symm)
    exact h2
  have hB : CP B := by
    have hc (D : Superop (Fin m → R × I) ((Fin m → R) × (Fin m → J)))
        (hD : CP D) : CP (fun Z => (D Z).submatrix f.symm f.symm) := by
      obtain ⟨q,K,hK⟩ := hD
      obtain ⟨r,L,_,hL⟩ := reindex_channel f.symm
      exact ⟨_, fun i : Fin (Fintype.card (Fin r × Fin q)) =>
        let j := (Fintype.equivFin (Fin r × Fin q)).symm i
        L j.1 * K j.2, fun Z => by
        change (fun T : Mat ((Fin m → R) × (Fin m → J)) => T.submatrix f.symm f.symm) (D Z) = _
        rw [hL, hK, kraus_composition]
        exact ((Fintype.equivFin (Fin r × Fin q)).symm.sum_comp _).symm⟩
    apply hc
    have hQ := extend_cp (R := Fin m → R) (product_cp m hF)
    obtain ⟨q,K,hK⟩ := hQ
    obtain ⟨r,L,_,hL⟩ := reindex_channel e
    refine ⟨_, fun i : Fin (Fintype.card (Fin q × Fin r)) =>
      let j := (Fintype.equivFin (Fin q × Fin r)).symm i
      K j.1 * L j.2, fun Z => ?_⟩
    change idTensorSuperop Fm ((fun T : Mat (Fin m → R × I) => T.submatrix e e) Z) = _
    rw [hL, hK, kraus_composition]
    exact ((Fintype.equivFin (Fin q × Fin r)).symm.sum_comp _).symm
  have hsmall (Z : Mat (Fin m → R × I)) (hZ : IsDensityMatrix Z) :
      sandwichedD a (A Z) (B Z) ≤ ((m : ℝ) * s : ℝ) := by
    let Z' := Z.submatrix e e
    have hZ' : IsDensityMatrix Z' := ⟨hZ.1.submatrix e, (reindex_trace e).trans hZ.2⟩
    have hEm := extend_channel (K := Fin m → R) (product_channel m hE)
    have hX' : IsDensityMatrix (idTensorSuperop Em Z') :=
      ⟨channel_psd hEm hZ'.1, (channel_trace hEm _).trans hZ'.2⟩
    have hY' := cp_psd (extend_cp (R := Fin m → R) (product_cp m hF)) hZ'.1
    exact (sandwiched_channel_mono (reindex_channel f.symm) ha hX' hY').trans
      ((arbitrary_probe_le ha (product_channel m hE) (product_cp m hF) hZ').trans hbound)
  obtain ⟨hPn,hq⟩ := div_chain_commuting hA hB ha p (b ∘ g) hp
    (fun k => Finset.prod_nonneg (fun i _ => pow_nonneg (hY.eigenvalues_nonneg i) _)) U P T hP hsP hpEq hqEq hsmall
  have hEx : A (copies m X) = copies m (idTensorSuperop E X) := by
    change (idTensorSuperop Em ((copies m X).submatrix e e)).submatrix f.symm f.symm = _
    have hh : idTensorSuperop Em ((copies m X).submatrix e e) =
        (copies m (idTensorSuperop E X)).submatrix f f := product_call m (channel_cp (as_channel hE)) X
    rw [hh]
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  have hFy : B T = copies m (idTensorSuperop F Y) := by
    change (idTensorSuperop Fm ((copies m Y).submatrix e e)).submatrix f.symm f.symm = _
    have hh : idTensorSuperop Fm ((copies m Y).submatrix e e) =
        (copies m (idTensorSuperop F Y)).submatrix f f := product_call m hF Y
    rw [hh]
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  have hAle := cp_mono (channel_cp (as_channel hA)) hpin
  have hAsmul : A (v • P) = v • A P := by
    exact (cpLinearMap (channel_cp (as_channel hA))).map_smul (v : ℂ) P
  rw [hAsmul] at hAle
  have hAX := channel_psd hA (copies_psd m hX.1)
  have hBT := cp_psd hB hTpsd
  have hSupp : SupportIncluded (A (copies m X)) (B T) := by
    intro z hz
    apply support_of_le hAX hAle
    apply LinearMap.mem_ker.mpr
    have h := LinearMap.mem_ker.mp (hPn hz)
    simp only [Matrix.mulVecLin_apply, Matrix.smul_mulVec] at h ⊢
    rw [h, smul_zero]
  have hXout := channel_psd (extend_channel hE) hX.1
  have hYout := cp_psd (extend_cp (R := R) hF) hY
  have hscale := rawTrace_scale (channel_psd hA hP.1) hBT hv zero_lt_one ha
  rw [Real.one_rpow, mul_one, one_smul] at hscale
  have hQ := (rawTrace_mono_left hAX hBT hAle ha.le).trans_eq hscale
  rw [hEx, hFy] at hSupp hQ
  rw [copies_rawTrace a m hXout hYout] at hQ
  refine ⟨support_of_copies hm hSupp, ?_⟩
  have hh := hq.trans (mul_le_mul_of_nonneg_left hPinchQ (by positivity))
  have he : v ^ a = ((m+1 : ℕ) : ℝ) ^ ((Fintype.card (R × I) : ℝ) * a) := by
    dsimp only [v]
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.rpow_natCast_mul (by positivity)]
  rw [he] at hQ
  rw [hFy] at hh
  rw [mul_assoc]
  exact hQ.trans (mul_le_mul_of_nonneg_left hh (by positivity))

set_option maxHeartbeats 1800000 in
private lemma chain_bound_below_real {a s : ℝ} (ha : 1 < a)
    {E F : Superop I J} (hE : IsChannel E) (hF : CP F)
    {X Y : Mat (R × I)} (hX : IsDensityMatrix X) (hY : Y.PosSemidef) (hs : SupportIncluded X Y)
    (hReg : regularizedD (sandwichedD a) E F < (s : EReal)) :
    sandwichedD a (idTensorSuperop E X) (idTensorSuperop F Y) ≤ (s : EReal) + sandwichedD a X Y := by
  have ePi (m : ℕ) (L : Superop I J) :
      @piSuperop I J _ (Classical.decEq I) m (fun _ => L) = piSuperop (fun _ : Fin m => L) :=
    congrArg (fun d => @piSuperop I J _ d m (fun _ => L)) (Subsingleton.elim _ _)
  let seq (k : ℕ) : EReal := ((1 / (((k+1 : ℕ) : ℝ)) : ℝ) : EReal) *
    channelD (sandwichedD a) (piSuperop (fun _ : Fin (k+1) => E)) (piSuperop (fun _ : Fin (k+1) => F))
  have hSeq : regularizedD (sandwichedD a) E F = liminf seq atTop := by
    unfold regularizedD seq
    simp only [ePi]
  rw [hSeq] at hReg
  have hLarge : ∃ᶠ k : ℕ in atTop, seq k < (s : EReal) := frequently_lt_of_liminf_lt (by isBoundedDefault) hReg
  have hBound : ∃ᶠ k : ℕ in atTop,
      channelD (sandwichedD a) (piSuperop (fun _ : Fin (k+1) => E))
        (piSuperop (fun _ : Fin (k+1) => F)) ≤ (((k+1 : ℕ) : ℝ) * s : ℝ) := by
    apply hLarge.mono
    intro k hk
    have hpos : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    let y := channelD (sandwichedD a) (piSuperop (fun _ : Fin (k+1) => E))
      (piSuperop (fun _ : Fin (k+1) => F))
    change ((1 / (((k+1 : ℕ) : ℝ)) : ℝ) : EReal) * y < (s : EReal) at hk
    change y ≤ _
    exact (show ∀ z : EReal, ((1 / (((k+1 : ℕ) : ℝ)) : ℝ) : EReal) * z < (s : EReal) →
        z ≤ (((k+1 : ℕ) : ℝ) * s : ℝ) from by
      intro z hz
      cases z with
      | bot => exact bot_le
      | top =>
        rw [EReal.coe_mul_top_of_pos (one_div_pos.mpr hpos)] at hz
        exact (not_lt_of_ge le_top hz).elim
      | coe z =>
        rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, one_div, inv_mul_eq_div] at hz
        exact EReal.coe_le_coe_iff.mpr (by simpa only [mul_comm s] using ((div_lt_iff₀ hpos).mp hz).le)) y hk
  have hOut : IsDensityMatrix (idTensorSuperop E X) :=
    ⟨channel_psd (extend_channel hE) hX.1, (channel_trace (extend_channel hE) _).trans hX.2⟩
  have hFY := cp_psd (extend_cp (R := R) hF) hY
  obtain ⟨k,hk⟩ := hBound.exists
  have hsOut := (power_chain_bound ha (k+1) (Nat.succ_pos k) hE hF hX hY hs hk).1
  obtain ⟨hp,hD⟩ := sandwichedD_of_support ha hX hY hs
  obtain ⟨hq,hD'⟩ := sandwichedD_of_support ha hOut hFY hsOut
  let x := rawTrace a X Y
  let y := rawTrace a (idTensorSuperop E X) (idTensorSuperop F Y)
  let c : ℝ := (Fintype.card (R × I) : ℝ) * a
  let rem (k : ℕ) := c * (Real.logb 2 ((k+2 : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ))
  have hEst : ∃ᶠ k : ℕ in atTop, Real.logb 2 y ≤ (a-1)*s + Real.logb 2 x + rem k := by
    apply hBound.mono
    intro k hk'
    have h := (power_chain_bound ha (k+1) (Nat.succ_pos k) hE hF hX hY hs hk').2
    change y ^ (k+1) ≤ ((k+2 : ℕ) : ℝ) ^ c * 2 ^ ((a-1)*(((k+1 : ℕ) : ℝ)*s)) * x ^ (k+1) at h
    have hx : 0 < x := hp
    have hy : 0 < y := hq
    have hpos : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hy _) h
    rw [Real.logb_mul (by positivity) (pow_ne_zero _ hx.ne'),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity : (0 : ℝ) < ((k+2 : ℕ) : ℝ)),
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hl
    let m : ℝ := ((k+1 : ℕ) : ℝ)
    have hm : m ≠ 0 := hpos.ne'
    have hcalc : m * ((a - 1) * s + Real.logb 2 x + rem k) =
        c * Real.logb 2 ((k+2 : ℕ) : ℝ) + (a-1) * (m*s) + m * Real.logb 2 x := by
      change m * ((a - 1) * s + Real.logb 2 x + c * (Real.logb 2 ((k+2 : ℕ) : ℝ) / m)) = _
      field_simp
      ring
    apply (mul_le_mul_iff_right₀ hpos).mp
    change m * Real.logb 2 y ≤ m * ((a-1)*s + Real.logb 2 x + rem k)
    rw [hcalc]
    exact hl
  have hrem : Tendsto rem atTop (𝓝 0) := by
    have htop : Tendsto (fun k : ℕ => ((k+2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-1) 1 one_ne_zero).comp htop
    have heq : (fun k : ℕ => (Real.logb 2 (((k+2 : ℕ) : ℝ))) ^ (1 : ℕ) / (1 * ((k+2 : ℕ) : ℝ) + (-1))) =
        (fun k : ℕ => Real.logb 2 ((k+2 : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ)) := by
      funext k
      push_cast
      ring
    simp only [Function.comp_def] at h
    rw [heq] at h
    simpa only [rem, mul_zero] using h.const_mul c
  have hlim : Tendsto (fun k : ℕ => (a-1)*s + Real.logb 2 x + rem k) atTop
      (𝓝 ((a-1)*s + Real.logb 2 x)) := by
    simpa only [add_zero] using hrem.const_add ((a-1)*s + Real.logb 2 x)
  have hfinal := ge_of_tendsto_of_frequently hlim hEst
  rw [hD, hD', ← EReal.coe_add, EReal.coe_le_coe_iff]
  apply (div_le_iff₀ (sub_pos.mpr ha)).mpr
  rw [add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr ha.ne')]
  simpa only [mul_comm s] using hfinal

private lemma regularized_chain {a : ℝ} (ha : 1 < a)
    {E F : Superop I J} (hE : IsChannel E) (hF : CP F)
    {X Y : Mat (R × I)} (hX : IsDensityMatrix X) (hY : Y.PosSemidef) :
    sandwichedD a (idTensorSuperop E X) (idTensorSuperop F Y) ≤
      regularizedD (sandwichedD a) E F + sandwichedD a X Y := by
  by_cases hs : SupportIncluded X Y
  · obtain ⟨hp,hD⟩ := sandwichedD_of_support ha hX hY hs
    rw [hD]
    let D := regularizedD (sandwichedD a) E F
    let t := Real.logb 2 (rawTrace a X Y) / (a - 1)
    change _ ≤ D + (t : EReal)
    rw [← EReal.sub_le_iff_le_add (by simp) (by simp)]
    apply le_of_forall_gt_imp_ge_of_dense
    intro d hd
    obtain ⟨s,hsD,hsd⟩ := EReal.exists_between_coe_real hd
    exact (EReal.sub_le_of_le_add (chain_bound_below_real ha hE hF hX hY hs hsD |>.trans_eq
      (congrArg (fun x => (s : EReal) + x) hD))).trans hsd.le
  · by_cases hTop : regularizedD (sandwichedD a) E F = ⊥
    · -- The channel term is bounded below by its value on a pair of equal input states.
      have hn := sandwiched_not_bot ha
        (⟨channel_psd (extend_channel hE) hX.1, (channel_trace (extend_channel hE) _).trans hX.2⟩ :
          IsDensityMatrix (idTensorSuperop E X)) (cp_psd (extend_cp hF) hX.1)
      have hsame : SupportIncluded X X := le_rfl
      obtain ⟨hp,hD⟩ := sandwichedD_of_support ha hX hX.1 hsame
      let t := Real.logb 2 (rawTrace a X X) / (a-1)
      obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real (x := (⊥ : EReal))
        (z := sandwichedD a (idTensorSuperop E X) (idTensorSuperop F X) - (t : EReal)) (by
          rw [lt_iff_not_ge]
          intro h
          apply hn
          exact le_bot_iff.mp ((EReal.sub_le_iff_le_add (by simp) (by simp)).mp h |>.trans_eq (EReal.bot_add _)))
      have hReg : regularizedD (sandwichedD a) E F < (s : EReal) := by rw [hTop]; exact hs
      have h := chain_bound_below_real ha hE hF hX hX.1 hsame hReg
      rw [hD] at h
      exact (not_lt_of_ge (EReal.sub_le_of_le_add h) hs').elim
    · have hz : sandwichedD a X Y = ⊤ := by simp [sandwichedD, ha, hs]
      rw [hz, EReal.add_top_of_ne_bot hTop]
      exact le_top

end ChainRegularization

end RandomnessRegularized

noncomputable section

open scoped Matrix MatrixOrder Kronecker ComplexOrder ComplexConjugate Topology
open Matrix QAlgorithms PointFeedback Filter
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

namespace RandomnessRegularized

attribute [local instance] Classical.propDecidable Classical.decEq

private lemma cqCall_cp {T A B C D E F : Type}
    [Fintype T] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    {L : Superop (A × B) (C × D)} (hL : CP L) :
    CP (idTensorSuperop (R := T) (memoryCall (E := E) (F := F) L)) := by
  let input : ((T × (E × F)) × (A × B)) ≃ T × ((E × A) × (F × B)) :=
    ⟨fun p => (p.1.1, ((p.1.2.1,p.2.1),(p.1.2.2,p.2.2))),
      fun p => ((p.1,(p.2.1.1,p.2.2.1)),(p.2.1.2,p.2.2.2)), fun _ => rfl, fun _ => rfl⟩
  let output : ((T × (E × F)) × (C × D)) ≃ T × ((E × C) × (F × D)) :=
    ⟨fun p => (p.1.1, ((p.1.2.1,p.2.1),(p.1.2.2,p.2.2))),
      fun p => ((p.1,(p.2.1.1,p.2.2.1)),(p.2.1.2,p.2.2.2)), fun _ => rfl, fun _ => rfl⟩
  exact cp_reindex input.symm output.symm (extend_cp (R := T × (E × F)) hL)

private def wireGrouping (T E F A B : Type) : ((T × (E × F)) × (A × B)) ≃ (T × ((E × A) × (F × B))) :=
  ⟨fun p => (p.1.1, ((p.1.2.1,p.2.1),(p.1.2.2,p.2.2))),
    fun p => ((p.1,(p.2.1.1,p.2.2.1)),(p.2.1.2,p.2.2.2)), fun _ => rfl, fun _ => rfl⟩

private lemma cqCall_chain {T A B C D E F : Type}
    [Fintype T] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    {N L : Superop (A × B) (C × D)} (hN : IsChannel N) (hL : CP L)
    {alpha : ℝ} (ha : 1 < alpha)
    {X Y : Mat (T × ((E × A) × (F × B)))} (hX : IsDensityMatrix X) (hY : Y.PosSemidef) :
    simD alpha (idTensorSuperop (memoryCall N) X) (idTensorSuperop (memoryCall L) Y) ≤
      regularizedD (sandwichedD alpha) N L + simD alpha X Y := by
  let ein := wireGrouping T E F A B
  let eout := wireGrouping T E F C D
  let X' := X.submatrix ein ein
  let Y' := Y.submatrix ein ein
  have hX' : IsDensityMatrix X' := ⟨hX.1.submatrix ein, (reindex_trace ein).trans hX.2⟩
  have hY' : Y'.PosSemidef := hY.submatrix ein
  have hi := div_reindex ha ein hX hY
  have ho := regularized_chain ha hN hL hX' hY'
  have hNc : IsChannel (idTensorSuperop (R := T) (memoryCall (E := E) (F := F) N)) :=
    extend_channel (grouped_call_channel hN)
  have hZ : IsDensityMatrix (idTensorSuperop (memoryCall N) X) := density_map hNc hX
  have hV : (idTensorSuperop (memoryCall L) Y).PosSemidef := cp_psd (cqCall_cp hL) hY
  have hr (K : Superop (A × B) (C × D)) (Z : Mat (T × ((E × A) × (F × B)))) :
      idTensorSuperop K (Z.submatrix ein ein) =
        (idTensorSuperop (memoryCall K) Z).submatrix eout eout := rfl
  have hout := div_reindex ha eout hZ hV
  change _ ≤ _ + simD alpha X Y
  rw [simD_eq, simD_eq]
  change sandwichedD alpha _ _ ≤ _ + sandwichedD alpha _ _
  rw [← hi, ← hout, ← hr N X, ← hr L Y]
  exact ho

private lemma sandwiched_self_any {I : Type} [Fintype I] [DecidableEq I] {alpha : ℝ}
    (ha : 1 < alpha) {X : Mat I} (hX : IsDensityMatrix X) : sandwichedD alpha X X = 0 := by
  let p := hX.1.1.eigenvalues
  have hn (i : I) : 0 ≤ p i := hX.1.eigenvalues_nonneg i
  obtain ⟨hp,hval⟩ := sandwichedD_of_support ha hX hX.1 (show SupportIncluded X X from le_rfl)
  have ht : (∑ i, p i) = 1 := by
    have h := (conjugate_trace hX.1.1.eigenvectorUnitary (realDiag p)).symm
    have he : conjugate hX.1.1.eigenvectorUnitary (realDiag p) = X := (spectral_conjugate hX.1).symm
    rw [he,hX.2] at h
    simpa only [realDiag, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h
  have hQ : rawTrace alpha X X = 1 := by
    have he := spectral_conjugate hX.1
    conv_lhs => rw [he]
    rw [rawTrace_conjugate (realDiag_psd p hn) (realDiag_psd p hn), rawTrace_diagonal hn hn ha]
    conv_rhs => rw [← ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hz : p i = 0
    · simp [hz, Real.zero_rpow (by linarith : alpha ≠ 0)]
    · rw [← Real.rpow_add (lt_of_le_of_ne (hn i) (Ne.symm hz)), show alpha + (1-alpha) = 1 by ring, Real.rpow_one]
  simp [hval,hQ]

private lemma add_accumulate (D : EReal) (hD : D ≠ ⊥) (j : ℕ) :
    D + (((j : ℝ) : EReal) * D) = (((j + 1 : ℕ) : ℝ) : EReal) * D := by
  cases D with
  | bot => exact (hD rfl).elim
  | top =>
    cases j with
    | zero => simp
    | succ j => rw [EReal.coe_mul_top_of_pos (by positivity), EReal.coe_mul_top_of_pos (by positivity), EReal.top_add_top]
  | coe t =>
    norm_cast
    push_cast
    ring

section Code

variable {a b c d n M : ℕ} {N : Superop (Fin a × Fin b) (Fin c × Fin d)}
variable (P : AdaptiveCode (Schedule N) n M)

private abbrev cqRun (L : Superop (Fin a × Fin b) (Fin c × Fin d)) (j : ℕ) :=
  classicalEnsemble (uniform M) (fun m => run P L m j)

private lemma cqRun_density (hP : P.Valid) (hM : 0 < M) (j : ℕ) (hj : j ≤ n) :
    IsDensityMatrix (cqRun P N j) := by
  have hpsum : (∑ i : Fin M, (uniform M i : ℂ)) = 1 := by
    simpa only [uniform, Complex.ofReal_inv] using uniform_sum hM
  have h (i : Fin M) := run_density P hP i j hj
  exact ⟨classicalEnsemble_psd (fun _ => inv_nonneg.mpr (Nat.cast_nonneg M)) (fun i => (h i).1),
    (classicalEnsemble_trace (fun i => (h i).2)).trans hpsum⟩

private lemma memory_cp {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L) (j : ℕ) :
    CP (memoryCall (E := Fin (P.ma j)) (F := Fin (P.mb j)) L) := by
  exact cp_reindex (Equiv.prodProdProdComm (Fin (P.ma j)) (Fin a) (Fin (P.mb j)) (Fin b))
    (Equiv.prodProdProdComm (Fin (P.ma j)) (Fin c) (Fin (P.mb j)) (Fin d)) (extend_cp hL)

private lemma run_psd (hP : P.Valid) {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L)
    (m : Fin M) (j : ℕ) (hj : j ≤ n) : (run P L m j).PosSemidef := by
  induction j with
  | zero => exact (run_initial_density P hP m).1
  | succ j ih =>
    change (stepLocal P j (memoryCall L (run P L m j))).PosSemidef
    exact channel_psd (stepLocal_channel P hP (by omega)) (cp_psd (memory_cp P hL j) (ih (by omega)))

private lemma cqRun_psd (hP : P.Valid) {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L)
    (j : ℕ) (hj : j ≤ n) : (cqRun P L j).PosSemidef :=
  classicalEnsemble_psd (fun _ => inv_nonneg.mpr (Nat.cast_nonneg M)) (fun i => run_psd P hP hL i j hj)

private lemma cqRun_succ (hP : P.Valid) {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L)
    (j : ℕ) (hj : j < n) : cqRun P L (j+1) =
      idTensorSuperop (stepLocal P j) (idTensorSuperop (memoryCall L) (cqRun P L j)) := by
  rw [idTensor_ensemble (memory_cp P hL j), idTensor_ensemble (channel_cp (as_channel (stepLocal_channel P hP hj)))]
  rfl

private lemma cqMemory_channel (hN : IsChannel N) (j : ℕ) :
    IsChannel (idTensorSuperop (R := Fin M) (memoryCall (E := Fin (P.ma j)) (F := Fin (P.mb j)) N)) := by
  let H : Superop (Input P j) (Output P j) := memoryCall N
  have hCall := grouped_call_channel (I := Fin (P.ma j)) (J := Fin (P.mb j)) (as_channel hN)
  have hstd : IsChannel H := as_channel hCall
  exact extend_channel (K := Fin M) hstd

private lemma cqRun_bound (hP : P.Valid) (hM : 0 < M) (hN : IsChannel N)
    {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L) {alpha : ℝ} (ha : 1 < alpha)
    (hD : regularizedD (sandwichedD alpha) N L ≠ ⊥) (j : ℕ) (hj : j ≤ n) :
    simD alpha (cqRun P N j) (cqRun P L j) ≤ ((j : ℝ) : EReal) * regularizedD (sandwichedD alpha) N L := by
  induction j with
  | zero =>
    have h := sandwiched_self_any ha (cqRun_density P hP hM 0 hj)
    have heq : cqRun P N 0 = cqRun P L 0 := rfl
    rw [← heq, simD_eq, h]
    simp
  | succ j ih =>
    have hj' : j < n := by omega
    have hX := cqRun_density P hP hM j (by omega)
    have hY := cqRun_psd P hP hL j (by omega)
    have hCallN := cqMemory_channel P hN j
    have hXp := density_map hCallN hX
    have hYp := cp_psd (cqCall_cp hL) hY
    have hlocal := extend_channel (as_channel (stepLocal_channel P hP hj') ) (K := Fin M)
    have hproc := sandwiched_channel_mono hlocal ha hXp hYp
    simp only [← simD_eq] at hproc
    rw [cqRun_succ P hP (channel_cp (as_channel hN)) j hj', cqRun_succ P hP hL j hj']
    refine hproc.trans ((cqCall_chain (as_channel hN) hL ha hX hY).trans ?_)
    have hi := ih (by omega)
    exact (add_le_add_right hi _).trans_eq (add_accumulate _ hD j)

private lemma code_regularized_nonbot (hP : P.Valid) (hM : 0 < M) (hN : IsChannel N)
    {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L) {alpha : ℝ} (ha : 1 < alpha) :
    regularizedD (sandwichedD alpha) N L ≠ ⊥ := by
  let X := cqRun P N 0
  have hX : IsDensityMatrix X := cqRun_density P hP hM 0 (Nat.zero_le n)
  have hNc := cqMemory_channel P hN 0
  have h1 := density_map hNc hX
  have h2 := cp_psd (cqCall_cp hL) hX.1
  have h := cqCall_chain (as_channel hN) hL ha hX hX.1
  intro hbot
  rw [hbot, EReal.bot_add] at h
  exact (sandwiched_not_bot ha h1 h2) (by simpa only [simD_eq] using le_bot_iff.mp h)

private lemma code_rate_bound (hP : P.Valid) (hM : 0 < M) (hN : IsChannel N) (hn : 0 < n)
    {eps alpha : ℝ} (heps : eps < 1) (ha : 1 < alpha) (herr : P.ErrorAtMost eps true)
    {L : Superop (Fin a × Fin b) (Fin c × Fin d)} (hL : CP L) (hbeta : bipartiteBeta L ≤ 1) :
    ((Real.logb 2 M + alpha/(alpha-1) * Real.logb 2 (1-eps)) / (n : ℝ) : ℝ) ≤
      regularizedD (sandwichedD alpha) N L := by
  let X := cqRun P N n
  let Y := cqRun P L n
  let Z := P.cq (uniform M)
  let W := classicalEnsemble (uniform M) (fun i => decoder P (run P L i n))
  have hDec := extend_channel (K := Fin M) (as_channel (decoder_channel P hP))
  have hZ : idTensorSuperop (decoder P) X = Z := by
    rw [show X = cqRun P N n from rfl, cqRun, idTensor_ensemble (channel_cp (as_channel (decoder_channel P hP)))]
    change (classicalEnsemble (uniform M) (fun i => decoder P (run P N i n))) = _
    simp_rw [run_real]
    rfl
  have hW : idTensorSuperop (decoder P) Y = W :=
    idTensor_ensemble (channel_cp (as_channel (decoder_channel P hP))) _ _
  have hX : IsDensityMatrix X := cqRun_density P hP hM n le_rfl
  have hY : Y.PosSemidef := cqRun_psd P hP hL n le_rfl
  have hZD : IsDensityMatrix Z := hZ ▸ density_map hDec hX
  have hWD : W.PosSemidef := hW ▸ channel_psd hDec hY
  have hp : 1-eps ≤ effectProb comparator Z := cq_success P hP hM herr
  have hq : effectProb comparator W ≤ (M : ℝ)⁻¹ := cq_comparison_score P hP hM hL hbeta
  have hs : 0 < 1-eps := by linarith
  have hlower := measured_lower_bound hZD hWD comparator_effect ha (hs.trans_le hp) hq
  have hDPI := sandwiched_channel_mono hDec ha hX hY
  rw [hZ,hW] at hDPI
  have hDPI' : simD alpha Z W ≤ simD alpha X Y := by
    convert hDPI using 1 <;> exact simD_eq _ _ _
  have hlower' : ((Real.logb 2 M + alpha/(alpha-1)*Real.logb 2 (effectProb comparator Z) : ℝ) : EReal) ≤
      simD alpha Z W := hlower
  have hmono := mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (b := 2) (by norm_num) hs hp) (show 0 ≤ alpha/(alpha-1) by positivity)
  let Q := regularizedD (sandwichedD alpha) N L
  have hQ := code_regularized_nonbot P hP hM hN hL ha
  let z : ℝ := Real.logb 2 M + alpha / (alpha - 1) * Real.logb 2 (1 - eps)
  have hupper : (z : EReal) ≤ ((n : ℝ) : EReal) * Q := by
    apply (EReal.coe_le_coe_iff.mpr (add_le_add_right hmono _)).trans
    exact hlower'.trans (hDPI'.trans (cqRun_bound P hP hM hN hL ha hQ n le_rfl))
  change ((z / (n : ℝ) : ℝ) : EReal) ≤ Q
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change Q ≠ ⊥ at hQ
  revert hQ hupper
  generalize Q = q
  intro hupper hQ
  cases q with
  | top => exact le_top
  | bot => exact (hQ rfl).elim
  | coe t =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hupper
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hpos).mpr (by simpa only [mul_comm t] using hupper))

end Code

private lemma penalty_real {alpha epsilon : ℝ} (hepsilon : epsilon < 1) :
    penalty alpha epsilon = ((-(alpha/(alpha-1) * Real.logb 2 (1-epsilon)) : ℝ) : EReal) := by
  unfold penalty logExt
  rw [if_neg (EReal.coe_ne_top _), if_neg (by exact_mod_cast (show ¬ 1-epsilon ≤ 0 by linarith)),
    EReal.toReal_coe, ← EReal.coe_neg, ← EReal.coe_mul, mul_neg]

end RandomnessRegularized

open RandomnessRegularized

set_option maxHeartbeats 1200000 in
/-- The regularized sandwiched Rényi converse for finite-block randomness transmission. -/
theorem solution {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (N : Superop (Fin a × Fin b) (Fin c × Fin d)) (hN : IsChannel N)
    (n : ℕ) (hn : 0 < n) (epsilon alpha : ℝ)
    (hepsilon : 0 ≤ epsilon ∧ epsilon < 1)
    (halpha : 1 < alpha) :
    finiteCapacity N n epsilon true ≤ upsilonReg (sandwichedD alpha) N +
      (((1 : ℝ)/n : ℝ) : EReal) * penalty alpha epsilon := by
  let t : ℝ := (1/(n : ℝ)) * -(alpha/(alpha-1) * Real.logb 2 (1-epsilon))
  have ht : (((1 : ℝ)/n : ℝ) : EReal) * penalty alpha epsilon = (t : EReal) := by
    rw [penalty_real hepsilon.2, ← EReal.coe_mul]
  rw [ht]
  unfold finiteCapacity codeCapacity
  apply sSup_le
  rintro r ⟨M, hM, P, hP, herr, rfl⟩
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot t)) (.inl (EReal.coe_ne_top t))]
  unfold upsilonReg
  apply le_sInf
  rintro k ⟨L, hL, hbL, rfl⟩
  rw [← EReal.coe_sub]
  change ((Real.logb 2 M / n - t : ℝ) : EReal) ≤ _
  rw [show (Real.logb 2 M / n - 1 / (n : ℝ) *
    -(alpha / (alpha - 1) * Real.logb 2 (1 - epsilon))) =
    (Real.logb 2 M + alpha / (alpha - 1) * Real.logb 2 (1 - epsilon)) / n by ring]
  exact code_rate_bound P hP hM (as_channel hN) hn hepsilon.2 halpha herr hL hbL
