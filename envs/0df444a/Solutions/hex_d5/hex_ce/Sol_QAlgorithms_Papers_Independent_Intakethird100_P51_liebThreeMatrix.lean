-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.liebThreeMatrix
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T20:38:11.15199+00:00
-- url     : https://prove2.me/submissions/7630fb3c-0740-4954-b36e-c8406d8338c6

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_7a.hex_de.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_klein
import Theorems.hex_a1.hex_a0.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_liebConcavity
import Theorems.hex_4e.hex_c5.Thm_QAlgorithms_Papers_Independent_Gap48_P40_matrixLogTangent
noncomputable section
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (logMatrix)
set_option maxHeartbeats 800000

open scoped MatrixOrder
open MeasureTheory Filter Topology
open NormedSpace (exp)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (klein liebConcavity)
open QAlgorithms.Papers.Independent.Gap48.P40 (matrixLogTangent)

namespace ThreeTrace
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
private def renameReg {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) : Mat A →⋆ₐ[ℂ] Mat B where
  __ := (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom
  map_star' _X := rfl

-- Carry the tangent inequality from Fin d to the original registers.
private def K (S D : Mat A) (x : ℝ) :=
  (S + (x : ℂ) • (1 : Mat A))⁻¹ * D * (S + (x : ℂ) • (1 : Mat A))⁻¹

private def L (S D : Mat A) := ∫ u : ℝ in Set.Ioi 0, K S D u

private lemma tangent [Nonempty A] {S D : Mat A} (hs : S.PosDef) (hd : D.IsHermitian)
    (hp : (S + D).PosDef) :
    IntegrableOn (K S D) (Set.Ioi 0) ∧
      (L S D - (CFC.log (S+D) - CFC.log S)).PosSemidef := by
  let e := Fintype.equivFin A
  let f := renameReg e
  let g := renameReg e.symm
  have gf (Z : Mat A) : g (f Z) = Z := by
    change Matrix.reindex e.symm e.symm (Matrix.reindex e e Z) = _
    simp
  have fi (Z : Mat A) : f Z⁻¹ = (f Z)⁻¹ := (Matrix.inv_reindex e e Z).symm
  have fl (Z : Mat A) (hz : Z.PosDef) : f (CFC.log Z) = CFC.log (f Z) := by
    have hc : Continuous f := f.toAlgHom.toLinearMap.continuous_of_finiteDimensional
    have hz' : (f Z).PosDef := hz.submatrix e.symm.injective
    exact StarAlgHomClass.map_cfc f Real.log Z (Z.finite_real_spectrum.continuousOn _)
      hc hz.1 hz'.1
  have he (u : ℝ) : g (K (f S) (f D) u) = K S D u := by
    have eq : f (K S D u) = K (f S) (f D) u := by
      simp only [K, map_mul, fi, map_add, map_smul, map_one]
    rw [← eq, gf]
  have hs' : (f S).PosDef := hs.submatrix e.symm.injective
  have hd' : (f D).IsHermitian := hd.submatrix e.symm
  have hp' : (f S + f D).PosDef := by
    rw [← map_add]; exact hp.submatrix e.symm.injective
  obtain ⟨hi, ht⟩ := matrixLogTangent (Fintype.card_pos (α := A)) (f S) (f D) hs' hd' hp'
  change IntegrableOn (K (f S) (f D)) (Set.Ioi 0) at hi
  let G := g.toAlgHom.toLinearMap.toContinuousLinearMap
  have int : g (L (f S) (f D)) = L S D := by
    have hz := G.integral_comp_comm hi
    change (∫ u : ℝ in Set.Ioi 0, g (K (f S) (f D) u)) = g (L (f S) (f D)) at hz
    simp only [he] at hz
    exact hz.symm
  constructor
  · have ig := G.integrable_comp hi
    change IntegrableOn (fun u => g (K (f S) (f D) u)) (Set.Ioi 0) at ig
    simpa only [he] using ig
  · have hg : (g (L (f S) (f D) - (CFC.log (f S + f D) - CFC.log (f S)))).PosSemidef :=
      ht.submatrix e
    rw [map_sub, int, map_sub, ← map_add, ← fl _ hp, ← fl _ hs, gf, gf] at hg
    exact hg

private lemma pos_trace {X Y : Mat A} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  let U := CFC.sqrt X
  have hu : U.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).1
  have hh := (hy.mul_mul_conjTranspose_same U).trace_nonneg
  rw [hu.eq, trace_mul_cycle, show U * U = X from CFC.sqrt_mul_sqrt_self X hx.nonneg] at hh
  exact (Complex.nonneg_iff.mp hh).1

private lemma exp_pd {H : Mat A} (h : IsSelfAdjoint H) : (exp H).PosDef :=
  (nonneg_iff_posSemidef.mp h.exp_nonneg).posDef_iff_isUnit.mpr (Matrix.isUnit_exp H)

private lemma logHerm (Z : Mat A) : IsSelfAdjoint (CFC.log Z) := by
  unfold CFC.log
  exact cfc_predicate _ _

private lemma xlog {X : Mat A} (h : X.PosDef) :
    cfc (fun x : ℝ => x * Real.log x) X = X * CFC.log X := by
  unfold CFC.log
  rw [h.1.cfc_eq, h.1.cfc_eq]
  conv => rhs; lhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp

private lemma klein_bound [Nonempty A] {X R : Mat A} (hx : X.PosDef) (hr : R.PosDef) :
    X.trace.re - R.trace.re ≤ (X * (CFC.log X - CFC.log R)).trace.re := by
  have hi : Function.Injective R.mulVecLin := mulVec_injective_iff_isUnit.mpr hr.isUnit
  have hs : IsSupported X R := by
    unfold IsSupported; rw [LinearMap.ker_eq_bot.mpr hi]; exact bot_le
  have h := (klein X R hx hr).1
  rw [relativeEntropy, if_pos hs, EReal.toReal_coe, trace_sub, Complex.sub_re,
    xlog hx] at h
  rw [Matrix.mul_sub]
  exact h

private def F (H X : Mat A) : ℝ := (exp (H + CFC.log X)).trace.re

private lemma homog (H : Mat A) {X : Mat A} (hx : X.PosDef) {t : ℝ} (ht : 0 < t) :
    F H (t • X) = t * F H X := by
  let : NormedAlgebra ℚ (Mat A) := .restrictScalars ℚ ℂ _
  have eq : exp (algebraMap ℝ (Mat A) (Real.log t)) = algebraMap ℝ (Mat A) t := by
    rw [← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Real.exp_log ht]
  unfold F
  rw [CFC.log_smul' X ht hx.isStrictlyPositive, add_left_comm,
    NormedSpace.exp_add_of_commute (Algebra.commutes _ _), eq, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma superadd [Nonempty A] {H X Y : Mat A} (hh : H.IsHermitian)
    (hx : X.PosDef) (hy : Y.PosDef) : F H X + F H Y ≤ F H (X + Y) := by
  have h := liebConcavity H X Y hh hx hy (1/2) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  have eq (Z : Mat A) : (((1 / 2 : ℝ) : ℂ) • Z) = (1 / 2 : ℝ) • Z := by
    ext i j; simp [Complex.real_smul]
  rw [eq, eq, ← smul_add] at h
  change 1/2 * F H X + 1/2 * F H Y ≤ F H ((1/2 : ℝ) • (X + Y)) at h
  rw [homog H (hx.add hy) (by norm_num)] at h
  linarith

private lemma log_cont {S T : Mat A} (hs : S.PosDef) (ht : T.PosDef) :
    ContinuousOn (fun t : ℝ => CFC.log (S + t • T)) (Set.Ici 0) := by
  have hp (t : ℝ) (h : 0 ≤ t) : (S + t • T).PosDef :=
    hs.add_posSemidef (ht.posSemidef.smul h)
  have openpos : Set.Ioi (0 : ℝ) ∈ 𝓝ˢ (⋃ t ∈ Set.Ici (0 : ℝ), spectrum ℝ (S + t • T)) := by
    apply isOpen_Ioi.mem_nhdsSet.mpr
    intro x hx
    obtain ⟨t, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨h, hx⟩ := Set.mem_iUnion.mp hx
    exact (hp t h).isStrictlyPositive.spectrum_pos hx
  exact ContinuousOn.cfc_of_mem_nhdsSet Real.log (a := fun t : ℝ => S + t • T) openpos
    (by fun_prop) (fun t h => (hp t h).1) (Real.continuousOn_log.mono fun x hx =>
      ne_of_gt (show 0 < x from hx))

-- Superadditivity gives the lower bound on the increment. Klein bounds it
-- from above at the perturbed exponential, which avoids differentiating exp.
private lemma bound [Nonempty A] {R S T : Mat A}
    (hr : R.PosDef) (hs : S.PosDef) (ht : T.PosDef) :
    F (CFC.log R - CFC.log S) T ≤ (R * L S T).trace.re := by
  let : NormedAlgebra ℚ (Mat A) := .restrictScalars ℚ ℂ _
  let H := CFC.log R - CFC.log S
  have hh : IsSelfAdjoint H := (logHerm R).sub (logHerm S)
  let W := fun t : ℝ => exp (H + CFC.log (S + t • T))
  have h0 : H + CFC.log S = CFC.log R := sub_add_cancel _ _
  have hstart : exp (H + CFC.log S) = R := by rw [h0, CFC.exp_log R hr.isStrictlyPositive]
  have hw : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 R) := by
    have cont := (log_cont hs ht) 0 (by simp)
    have h := (NormedSpace.exp_continuous.continuousAt.comp_continuousWithinAt
      (cont.const_add H)).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    simpa only [zero_smul, add_zero, Function.comp_def, hstart] using h
  have hc : Continuous (fun Z : Mat A => (Z * L S T).trace.re) :=
    Complex.continuous_re.comp (continuous_id.mul continuous_const).matrix_trace
  apply ge_of_tendsto (hc.continuousAt.tendsto.comp hw)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hpos : 0 < t := ht'
  have hp := ht.smul hpos
  have hw' := hh.add (logHerm (S + t • T))
  have pw : (W t).PosDef := exp_pd hw'
  have lo := superadd (show H.IsHermitian from hh) hs hp
  rw [homog H ht hpos, show F H S = R.trace.re from congrArg (fun Z : Mat A => Z.trace.re) hstart] at lo
  have hi := klein_bound pw hr
  have diff : CFC.log (W t) - CFC.log R = CFC.log (S + t • T) - CFC.log S := by
    unfold W
    rw [CFC.log_exp _ hw']
    unfold H
    abel
  rw [diff] at hi
  have lin : L S (t • T) = t • L S T := by
    simp only [L, K, Matrix.mul_smul, Matrix.smul_mul, integral_smul]
  have tan := (tangent hs hp.1 (hs.add hp)).2
  rw [lin] at tan
  have up := pos_trace pw.posSemidef tan
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.real_smul,
    Complex.sub_re, Complex.re_ofReal_mul] at up
  change R.trace.re + t * F H T ≤ (W t).trace.re at lo
  change F H T ≤ (W t * L S T).trace.re
  apply le_of_mul_le_mul_left _ hpos
  linarith

private lemma resolv (S : Mat A) (x : ℝ) :
    resolvent (-S) x = (S + (x : ℂ) • (1 : Mat A))⁻¹ := by
  have h : (x : ℂ) • (1 : Mat A) = x • (1 : Mat A) := by
    ext i j; simp [Complex.real_smul]
  rw [resolvent, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one, add_comm, h,
    Matrix.nonsing_inv_eq_ringInverse]

private lemma inv_comm {X Y : Mat A} (h : Commute X Y) : Commute X⁻¹ Y := by
  by_cases hi : IsUnit X
  · obtain ⟨i⟩ := hi.nonempty_invertible
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact h.invOf_left
  rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit _ hi]
  exact Commute.zero_left _

private lemma commute_integral {S T : Mat A} (hs : S.PosDef) (hst : Commute S T)
    (hi : IntegrableOn (K S T) (Set.Ioi 0)) : L S T = S⁻¹ * T := by
  let P : ℝ → Mat A := fun u => -resolvent (-S) u * T
  have hd (u : ℝ) (hu : u ∈ Set.Ici 0) : HasDerivAt P (K S T u) u := by
    have hmem : u ∈ resolventSet ℝ (-S) := by
      change IsUnit (algebraMap ℝ (Mat A) u - -S)
      rw [sub_neg_eq_add, add_comm, Algebra.algebraMap_eq_smul_one]
      exact (hs.add_posSemidef (PosSemidef.one.smul (show 0 ≤ u from hu))).isUnit
    have h := ((spectrum.hasDerivAt_resolvent_const_left hmem).neg).mul_const T
    have hc : Commute (S + (u : ℂ) • (1 : Mat A))⁻¹ T :=
      inv_comm (hst.add_left ((Commute.one_left T).smul_left _))
    rw [neg_neg, sq, resolv, Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc] at h
    exact h
  have hz : Tendsto P atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x) atTop (Bornology.cobounded ℝ) :=
      tendsto_norm_atTop_iff_cobounded.mp tendsto_norm_atTop_atTop
    have hv := (spectrum.resolvent_tendsto_cobounded (-S)).comp ht
    simpa [P, Function.comp_def] using (hv.neg.mul_const T)
  unfold L
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hz]
  simp [P, resolv]

private lemma clog {X Y : Mat A} (h : Commute X Y) : Commute (CFC.log X) (CFC.log Y) :=
  ((h.cfc_real Real.log).symm.cfc_real Real.log).symm

private lemma commute_exp {R S T : Mat A} (hr : R.PosDef) (hs : S.PosDef) (ht : T.PosDef)
    (hrs : Commute R S) (hrt : Commute R T) (hst : Commute S T) :
    exp (CFC.log R - CFC.log S + CFC.log T) = R * (S⁻¹ * T) := by
  let : NormedAlgebra ℚ (Mat A) := .restrictScalars ℚ ℂ _
  rw [sub_eq_add_neg, NormedSpace.exp_add_of_commute ((clog hrt).add_left (clog hst).neg_left),
    NormedSpace.exp_add_of_commute (clog hrs).neg_right, Matrix.exp_neg,
    CFC.exp_log R hr.isStrictlyPositive, CFC.exp_log S hs.isStrictlyPositive,
    CFC.exp_log T ht.isStrictlyPositive, Matrix.mul_assoc]

end ThreeTrace

open ThreeTrace
theorem solution {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (R S T : Mat A) (hR : R.PosDef) (hS : S.PosDef) (hT : T.PosDef) :
    IntegrableOn (fun u : ℝ => R * (S + (u : ℂ) • 1)⁻¹ * T * (S + (u : ℂ) • 1)⁻¹)
      (Set.Ici 0) ∧
    (NormedSpace.exp (logMatrix R - logMatrix S + logMatrix T)).trace.re ≤
      (∫ u : ℝ in Set.Ici 0, R * (S + (u : ℂ) • 1)⁻¹ * T * (S + (u : ℂ) • 1)⁻¹).trace.re ∧
    ((R * S = S * R ∧ R * T = T * R ∧ S * T = T * S) →
      (NormedSpace.exp (logMatrix R - logMatrix S + logMatrix T)).trace.re =
        (∫ u : ℝ in Set.Ici 0, R * (S + (u : ℂ) • 1)⁻¹ * T * (S + (u : ℂ) • 1)⁻¹).trace.re) := by
  have hi := (tangent hS hT.1 (hS.add hT)).1
  have eq : (fun u : ℝ => R * (S + (u : ℂ) • 1)⁻¹ * T * (S + (u : ℂ) • 1)⁻¹) =
      (fun u => R * K S T u) := by
    funext u; simp only [K, Matrix.mul_assoc]
  rw [eq, integral_Ici_eq_integral_Ioi, integral_const_mul_of_integrable hi]
  refine ⟨?_, bound hR hS hT, ?_⟩
  · unfold IntegrableOn
    rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := (0 : ℝ))).symm]
    exact Integrable.const_mul hi R
  · rintro ⟨hrs,hrt,hst⟩
    change (exp (CFC.log R - CFC.log S + CFC.log T)).trace.re = (R * L S T).trace.re
    rw [commute_integral hS hst hi, commute_exp hR hS hT hrs hrt hst]

end
