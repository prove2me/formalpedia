-- Prove2me | Theorems.hex_01.hex_77.Thm_GlobalTheory_ThK_Dbl_sl_mem
-- name    : GlobalTheory.ThK.Dbl.sl_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:34:39.565207+00:00
-- url     : https://prove2.me/theorems/0177068d-786e-5f91-b358-493d0f17a59d
-- title:
--   Dbl: sl mem
-- statement:
--   The Dbl construction uses the sl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L177-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L177-L193

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open GroundTheory.Automorphic.GJMatrix GroundTheory.Global

theorem GlobalTheory.ThK.Dbl.sl_mem {Φ : (κ ⊕ κ → AF F) → ℂ} (h : Φ ∈ schA F (κ ⊕ κ)) : (∀ a, sl a Φ ∈ schwartzBruhatPi F κ) ∧
    Summable fun ξ : κ ⊕ κ → F => adelicFourierPi F (sl (rt (ξ ∘ .inl)) Φ) (rt (ξ ∘ .inr)) := by sorry
