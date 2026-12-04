-- Prove2me | Theorems.hex_37.hex_23.Thm_GlobalTheory_ThK_Dbl_Dense_evI_zero
-- name    : GlobalTheory.ThK.Dbl.Dense.evI_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:59:30.216089+00:00
-- url     : https://prove2.me/theorems/3723b6b6-beea-5f78-abe7-5b914a6debb9
-- title:
--   Dense: ev I zero
-- statement:
--   The Dense construction uses the ev I zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsRealStructure.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsRealStructure.lean#L25-L25

import Mathlib
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_9e.hex_87.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsAdelePiInf
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThK.Dbl.Dense.evI_zero : evI F 0 = 0 := by sorry
