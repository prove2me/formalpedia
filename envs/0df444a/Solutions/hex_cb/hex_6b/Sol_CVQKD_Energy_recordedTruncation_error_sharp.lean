-- Prove2me | solution 1 for CVQKD.Energy.recordedTruncation_error_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:19:17.04236+00:00
-- url     : https://prove2.me/submissions/94fb8fdd-2dac-4f8e-b3c9-547695614f35

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
import Definitions.hex_f3.hex_1e.Def_CVQKD_Energy_OpticalDensity_GaussExt
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_18.hex_44.Thm_CVQKD_Energy_AcceptanceBallBound_unit
import Theorems.hex_07.hex_5e.Thm_CVQKD_Energy_integrable_weightedDensity
import Theorems.hex_ff.hex_aa.Thm_CVQKD_Energy_integral_symmetricCross_norm_le
import Theorems.hex_b2.hex_bf.Thm_CVQKD_Energy_integral_weightedDensity_trace_le
import Theorems.hex_d5.hex_5b.Thm_CVQKD_Energy_integral_weighted_high_trace_le
import Theorems.hex_8a.hex_ed.Thm_CVQKD_Energy_recordAcceptanceWeight_ball
import Theorems.hex_d3.hex_64.Thm_CVQKD_Energy_weightedDensity_record

noncomputable section

section
/-! Sharper accepted-output energy error by exact positive polarization.
The weighted density has multiplier a (equivalently sqrt(a) on amplitudes).
The proof applies directly to arbitrary mixed trace-class inputs. -/

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap

section Polarization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full difference is one symmetric cross term; the high-high block
is retained by the midpoint instead of charged as an additional error. -/
private theorem truncation_midpoint_identity (T : HermitianTC H) (P : H →L[ℂ] H) :
    T - sandwichMap P T = symmetricCross T ((1 / 2 : ℝ) • (1 + P)) (1 - P) := by
  have hs : symmetricCross T ((1 / 2 : ℝ) • (1 + P)) (1 - P) =
      (1 / 2 : ℝ) • symmetricCross T (1 + P) (1 - P) := by
    change symmetricCrossBilin T ((1 / 2 : ℝ) • (1 + P)) (1 - P) =
      (1 / 2 : ℝ) • symmetricCrossBilin T (1 + P) (1 - P)
    simp only [map_smul, LinearMap.smul_apply]
  rw [hs]
  apply operator_injective
  ext v : 1
  simp only [map_sub, map_smul, symmetricCross_operator, sandwichMap_operator,
    sandwich, map_add, adjoint_one, comp_apply, sub_apply, add_apply,
    one_apply_eq_self, smul_apply]
  module

end Polarization

variable {M E : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- The original exact Gamma lower tail gives 2 sqrt(q) for every measurable
weight between zero and the observed-ball indicator, with no normalisation. -/
private theorem weightedTruncation_error_sharp (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {a : Amplitudes M → ℝ} (ha : Measurable a) (hb : AcceptanceBallBound M R a)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) (ht : realTrace T ≤ 1) :
    (∫ α, ‖weightedDensity M a T α - weightedDensity M a (photonTruncate K T) α‖) ≤
      2 * Real.sqrt (photonBallTail (Fintype.card M) (K + 1) R) := by
  let P : EveSpace (Occupation M) E →L[ℂ] EveSpace (Occupation M) E := evePhotonCutoff K
  let C := 1 - P
  let A := (1 / 2 : ℝ) • (1 + P)
  have hAn : ‖A‖ ≤ 1 := by
    apply opNorm_le_bound _ (by norm_num)
    intro v
    change ‖(1 / 2 : ℝ) • (v + P v)‖ ≤ 1 * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]
    have hp := evePhotonCutoff_norm_apply_le K v
    have hn := norm_add_le v (P v)
    nlinarith
  have hAm : realTrace (sandwichMap A T) ≤ 1 := by
    have h := sandwichMap_trace_le A hT
    have hs : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
    exact (h.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hs hT.trace_nonneg)).trans ht
  have hi (S : HermitianTC (EveSpace (Occupation M) E)) := integrable_weightedDensity ha hb.unit S
  have hiA := traceCLM.integrable_comp (hi (sandwichMap A T))
  have hiC := traceCLM.integrable_comp (hi (sandwichMap C T))
  have hmA : (∫ α, realTrace (weightedDensity M a (sandwichMap A T) α)) ≤ 1 :=
    (integral_weightedDensity_trace_le ha hb.unit (sandwichMap_positive A hT)).trans hAm
  have hmC : (∫ α, realTrace (weightedDensity M a (sandwichMap C T) α)) ≤
      photonBallTail (Fintype.card M) (K + 1) R :=
    (integral_weighted_high_trace_le K hR ha hb hT).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (photonBallTail_nonneg _ _ _))
  have hmC0 : 0 ≤ ∫ α, realTrace (weightedDensity M a (sandwichMap C T) α) :=
    integral_nonneg (fun α => (weightedDensity_positive (fun β => (hb β).1) (sandwichMap_positive C hT) α).trace_nonneg)
  have hcross := integral_symmetricCross_norm_le volume (weightedDensityMap a)
    (fun α S hS => weightedDensity_positive (fun β => (hb β).1) hS α) hT A C hiA hiC
    (hi (symmetricCross T A C)).norm
  have he (α : Amplitudes M) : weightedDensity M a T α -
      weightedDensity M a (photonTruncate K T) α = weightedDensity M a (symmetricCross T A C) α := by
    rw [← weightedDensity_sub]
    congr 1
    exact truncation_midpoint_identity T P
  simp_rw [he]
  apply hcross.trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hmA hmC0).trans (by simpa only [one_mul] using hmC)
end CVQKD.Energy
end

/-! Sharper accepted-output energy error by exact positive polarization.
The weighted density has multiplier a (equivalently sqrt(a) on amplitudes).
The proof applies directly to arbitrary mixed trace-class inputs. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution (n : ℕ) (hn : 1 ≤ n) (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {A : Set (Records n)} (hA : MeasurableSet A)
    (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R)
    {T : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hT : Positive T) (ht : realTrace T ≤ 1) :
    (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A (photonTruncate K T) z‖ ∂recordMeasure n) ≤
      2 * Real.sqrt (photonBallTail (2 * n) (K + 1) R) := by
  let : NeZero n := ⟨by omega⟩
  have h := weightedTruncation_error_sharp K hR (measurable_recordAcceptanceWeight n hA)
    (recordAcceptanceWeight_ball n hB) hT ht
  rw [← (recordAmplitude_measurePreserving n).integral_comp
    (recordAmplitudeMeasurableEquiv n).measurableEmbedding
    (fun α => ‖weightedDensity (ABModes n) (recordAcceptanceWeight n A) T α -
      weightedDensity (ABModes n) (recordAcceptanceWeight n A) (photonTruncate K T) α‖)] at h
  simpa only [weightedDensity_record, ABModes, Fintype.card_prod, Fintype.card_fin,
    mul_comm n 2, recordMeasure] using h
