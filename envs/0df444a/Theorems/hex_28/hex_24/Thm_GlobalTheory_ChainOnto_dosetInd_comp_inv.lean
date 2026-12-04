-- Prove2me | Theorems.hex_28.hex_24.Thm_GlobalTheory_ChainOnto_dosetInd_comp_inv
-- name    : GlobalTheory.ChainOnto.dosetInd_comp_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:13:46.077705+00:00
-- url     : https://prove2.me/theorems/2824fce8-28be-5a98-8492-0e45dc458fb4
-- title:
--   Chain Onto: doset Ind comp inv
-- statement:
--   The Chain Onto construction uses the doset Ind comp inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeOperatorMoveAcrossInvariantBilinear.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeOperatorMoveAcrossInvariantBilinear.lean#L31-L37

import Mathlib
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeOperatorMoveAcrossInvariantBilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChainOnto
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
variable {G : Type} [Group G] {K : Subgroup G}

theorem GlobalTheory.ChainOnto.dosetInd_comp_inv (a : G) : (fun g => dosetInd ℂ K a g⁻¹) = dosetInd ℂ K a⁻¹ := by sorry
