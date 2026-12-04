-- Prove2me | solution 1 for GlobalTheory.CellMinorLineGap.exists_famG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:04:36.26817+00:00
-- url     : https://prove2.me/submissions/30f0fc3c-40da-442c-a091-3156dec22f46

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstNormAddSubsetIndicatorLe
import Definitions.hex_d5.hex_88.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimateStatement
import Definitions.hex_b0.hex_4a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupBesselGrowthStatement
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_fc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqSmulNormalisedAmplitudeLargeGapStatement
import Definitions.hex_80.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedBesselMapsAnyScalePieriConstants
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudePieriRelevantCellLargeGapStatement
import Definitions.hex_a6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DatumDegreeEqMulFormalDegreeGap
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGoodLocalDatumOfNonzeroPeriodsGapStatement
import Definitions.hex_fa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeLocalDataMomentPieriHypothesesStatement
import Definitions.hex_e8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselExteriorPowerConstantBoundLargeGapStatement
import Definitions.hex_16.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamiliesHaveLargeGapOfNumericalHypothesesStatement
import Definitions.hex_e7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OpenCellAmplitudeNormEqConstDivDegreeLargeGapStatement
import Definitions.hex_3d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGapsStatement
import Definitions.hex_d9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorLineUnitAmplitudesLargeGaps
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellMinorLineGap
open GlobalTheory.CellMinorLine GlobalTheory.BesselMove
variable {k r q0 : ℕ}
namespace GlobalTheory.CellMinorLineGap
theorem _root_.solution (hH : GlobalTheory.GapIn.Hyp) {lam : Fin (2 * r + k + 1) → ℝ}
    (hlam : ∀ ν : Fin (2 * r + k + 1) → ℤ, n1 ν ≤ q0 → IsHCParam fun a => lam a + (ν a : ℝ))
    (hgap : ∀ ν : Fin (2 * r + k + 1) → ℤ, n1 ν ≤ q0 → ∃ h, GapAtLeast (PI.BesselPeriodGGP.eps48 k r)
      (fun a => lam a + (ν a : ℝ)) h ∧ Formalism.FourierDecayAlt.ThreeDimData.GapOK k r h)
    (hP : ∃ P, PI.UpqRep.IsCayleyU k r (PI.BesselPeriodGGP.eps48 k r) P) {ι : Type}
    (p : ι → Fin (2 * r + k + 1) → ℤ) (hp : Function.Injective p) (X : ι → Rep k r)
    (hX : ∀ i, (X i).IsDG (PI.BesselPeriodGGP.eps48 k r) fun a => lam a + (p i a : ℝ)) (R₀ : Rep k r) :
    ∃ R, IsFamG lam q0 R ∧ ∀ i, R (p i) = X i := by
  have h1 : ∀ ν : Fin (2 * r + k + 1) → ℤ, ∃ R : Rep k r, (∀ i, p i = ν → R = X i) ∧
      (n1 ν ≤ q0 → R.IsDG (PI.BesselPeriodGGP.eps48 k r) fun a => lam a + (ν a : ℝ)) := by
    intro ν
    by_cases h : ∃ i, p i = ν
    · obtain ⟨i, rfl⟩ := h
      exact ⟨X i, fun j hj => by rw [hp hj], fun _ => hX i⟩
    · by_cases hq : n1 ν ≤ q0
      · obtain ⟨R, hR⟩ := hH.1.2.2.2.1 k r _ _ (hlam ν hq) hP (hgap ν hq)
        exact ⟨R, fun i hi => absurd ⟨i, hi⟩ h, fun _ => hR⟩
      · exact ⟨R₀, fun i hi => absurd ⟨i, hi⟩ h, fun h' => absurd h' hq⟩
  choose R h2 h3 using h1
  exact ⟨R, fun ν hν => h3 ν hν, fun i => h2 _ i rfl⟩
end GlobalTheory.CellMinorLineGap
