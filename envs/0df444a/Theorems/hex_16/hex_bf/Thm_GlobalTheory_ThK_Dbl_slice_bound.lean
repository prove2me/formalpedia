-- Prove2me | Theorems.hex_16.hex_bf.Thm_GlobalTheory_ThK_Dbl_slice_bound
-- name    : GlobalTheory.ThK.Dbl.slice_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:41:51.970158+00:00
-- url     : https://prove2.me/theorems/16bf5531-ec67-5323-b03c-95e07dfb15b1
-- title:
--   Dbl: slice bound
-- statement:
--   The Dbl construction uses the slice bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L65-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L65-L78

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThK.Dbl.slice_bound (T : 𝓢(κ → V, ℂ) →L[ℂ] 𝓢(κ → V, ℂ)) (f : 𝓢(κ ⊕ κ → V, ℂ)) (N k : ℕ) :
    ∃ C : ℝ, ∀ x y, ‖x‖ ^ N * (‖y‖ ^ k * ‖T (slice x f) y‖) ≤ C := by sorry
