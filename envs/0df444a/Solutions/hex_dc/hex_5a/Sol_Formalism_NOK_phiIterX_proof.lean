-- Prove2me | solution 1 for Formalism.NOK.phiIterX_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:08:06.090012+00:00
-- url     : https://prove2.me/submissions/2d8bdeac-dd01-4da1-bab1-a9540e9b372b

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_93.hex_8f.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_FrobIterQModPrimeHolds
import Definitions.hex_ac.hex_70.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_FiniteCocyclesLeCocycles
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_40.hex_2b.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LemmaS
import Definitions.hex_c5.hex_12.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_EulerCharacteristicHolds
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Definitions.hex_80.hex_a1.Def_Formalism_FrobeniusContraction_HighestWeightResidueAvoids
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Theorems.hex_f2.hex_20.Thm_Formalism_NOK_base_p_succ
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
open PowerSeries
namespace Formalism.NOK
theorem _root_.solution : PhiIterX := by
  intro O A _ _ _ B j
  have hp0 : B.p 0 = B.X + B.ℓ := by simp [Formalism.WachCohomologyFacts.Base.p, Formalism.WachCohomologyFacts.Base.q]
  induction j with
  | zero => exact ⟨1, isUnit_one, by simp⟩
  | succ j ih =>
    obtain ⟨v, hv, hj⟩ := ih
    refine ⟨B.φ v * B.u, (hv.map B.φ).mul B.8, ?_⟩
    rw [Function.iterate_succ_apply', hj, map_mul, map_mul, map_prod, B.12, Finset.prod_range_succ']
    simp only [map_pow, ← base_p_succ]
    rw [hp0]
    ring
end Formalism.NOK
