-- Prove2me | Theorems.hex_13.hex_ee.Thm_PositivityTheory_Mix_finite_adelic_estimates_holds
-- name    : PositivityTheory.Mix.finite_adelic_estimates_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:02:09.471257+00:00
-- url     : https://prove2.me/theorems/13eec8c8-9963-5706-b397-5dc04b8195b3
-- title:
--   Mix: finite adelic estimates holds
-- statement:
--   The Mix construction uses the finite adelic estimates holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/FiniteAdelicEstimatesHolds.lean#L137-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/FiniteAdelicEstimatesHolds.lean#L137-L182

import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_75.hex_fc.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_CompFinLiftE
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
import Definitions.hex_38.hex_bf.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PsiUnrOfNotLe
import Definitions.hex_6e.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_FiniteAdelicEstimatesHolds
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.KCo
  GlobalTheory.LatVac
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {v : Pl F}

theorem PositivityTheory.Mix.finite_adelic_estimates_holds : FinSt := by sorry
