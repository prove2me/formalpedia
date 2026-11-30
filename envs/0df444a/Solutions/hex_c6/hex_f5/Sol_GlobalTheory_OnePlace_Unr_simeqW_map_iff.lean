-- Prove2me | solution 1 for GlobalTheory.OnePlace.Unr.simeqW_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:21:42.064578+00:00
-- url     : https://prove2.me/submissions/d7c9143f-d749-4a12-8c97-3865aac3fb8b

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrime
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Definitions.hex_f8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdjointSubstLogarithmsIntoParametersOfLogExponen
import Theorems.hex_27.hex_f4.Thm_GlobalTheory_OnePlace_Unr_integralW_map_iff
import Theorems.hex_42.hex_ba.Thm_Formalism_DworkPowerSeriesWeights_Transfer_map_mvExp
import Theorems.hex_2a.hex_de.Thm_Formalism_DworkPowerSeriesWeights_map_mvExp
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_CompareInert_mem_Wp_of_kur
import Theorems.hex_fe.hex_91.Thm_GlobalTheory_CompareInert_norm_l_lt
import Theorems.hex_a7.hex_22.Thm_GlobalTheory_ExpLogMv_expMv_eq_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.ThStr GlobalTheory.ThBe0 MvPowerSeries
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D Formalism.L2.Th1.D.Pair
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 DivAB d1 swap2 in3 UnrOK IsLawOfLog)
open GlobalTheory.CompareInert (mem_Wp_of_kur Wp_subset_Kur exists_pow_norm_le norm_l_lt)
open GlobalTheory GlobalTheory.OnePlace GlobalTheory.OnePlace.Unr
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.OnePlace.Unr
theorem _root_.solution {κ : Type} (f g : MvPowerSeries κ (MaximalUnramifiedExtension l)) :
    SimeqW (map (MaximalUnramifiedExtension l).subtype f) (map (MaximalUnramifiedExtension l).subtype g) ↔ Formalism.InvariantFactorPaths.G7.Simeq f g := by
  unfold SimeqW Formalism.InvariantFactorPaths.G7.Simeq
  rw [← map_sub]
  have h0 : constantCoeff (map (MaximalUnramifiedExtension l).subtype (f - g)) = 0 ↔ constantCoeff (f - g) = 0 := by
    rw [constantCoeff_map]
    exact map_eq_zero _
  rw [h0]
  refine and_congr_right fun h => ?_
  rw [GlobalTheory.ExpLogMv.expMv_eq_subst (h0.2 h), ← integralW_map_iff, Formalism.DworkPowerSeriesWeights.Transfer.map_mvExp _ h]
  rfl
end GlobalTheory.OnePlace.Unr
