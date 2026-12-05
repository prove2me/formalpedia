-- Prove2me | Theorems.hex_35.hex_26.Thm_GlobalTheory_ThK_Dbl_Dense_exists_linForm_eq
-- name    : GlobalTheory.ThK.Dbl.Dense.exists_linForm_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:41:43.332949+00:00
-- url     : https://prove2.me/theorems/3526daf0-026c-58c7-b8d2-793b0bc8d3cf
-- title:
--   Dense: exists lin Form eq
-- statement:
--   The Dense construction uses the exists lin Form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsRealStructure.lean#L315-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsRealStructure.lean#L315-L322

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open mixedEmbedding

theorem GlobalTheory.ThK.Dbl.Dense.exists_linForm_eq {κ : Type} [Fintype κ] (l : (κ → mixedSpace F) →ₗ[ℝ] ℝ) :
    ∃ B : κ → mixedSpace F, ∀ y, l y = linForm B y := by sorry
