-- Prove2me | Theorems.hex_39.hex_1a.Thm_P2M_GlobalTheory_CapFrame_herm_U__61de0c83c4ce
-- name    : P2M_GlobalTheory_CapFrame_herm_U__61de0c83c4ce
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:10:44.753116+00:00
-- url     : https://prove2.me/theorems/391abf89-37d4-5a3d-8867-a1a3c68d2eee
-- title:
--   P2 M Global Theory Cap Frame herm U  61de0c83c4ce: P2 M Global Theory Cap Frame herm U  61de0c83c4ce
-- statement:
--   The P2 M Global Theory Cap Frame herm U  61de0c83c4ce construction uses the P2 M Global Theory Cap Frame herm U  61de0c83c4ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L138-L140

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}

theorem P2M_GlobalTheory_CapFrame_herm_U__61de0c83c4ce (hU : gᴴ * Hpk k r * g = Hpk k r) (x y : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) x (g *ᵥ y) = herm (Hpk k r) (g⁻¹ *ᵥ x) y := by sorry

alias «GlobalTheory».«CapFrame».«herm_U'» := P2M_GlobalTheory_CapFrame_herm_U__61de0c83c4ce
