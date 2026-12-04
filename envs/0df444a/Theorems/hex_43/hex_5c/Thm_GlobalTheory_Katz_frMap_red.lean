-- Prove2me | Theorems.hex_43.hex_5c.Thm_GlobalTheory_Katz_frMap_red
-- name    : GlobalTheory.Katz.frMap_red
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:37:59.845507+00:00
-- url     : https://prove2.me/theorems/435caede-04f8-5c53-a3c6-b2fa97722452
-- title:
--   Katz: fr Map red
-- statement:
--   The Katz construction uses the fr Map red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFormalGroupLawQuasiLogarithms.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFormalGroupLawQuasiLogarithms.lean#L49-L54

import Mathlib
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Definitions.hex_5a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithms
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz
variable (p : ℕ) [Fact p.Prime] {k k' : Type} [Field k] [CharP k p] [Field k'] [CharP k' p]

theorem GlobalTheory.Katz.frMap_red (σ : k →+* k') {x : Fr p k} {a : WittVector p k} {b : k}
    (hx : x = algebraMap _ (Fr p k) a) (ha : WittVector.constantCoeff a = b) :
    frMap p σ x = algebraMap _ (Fr p k') (WittVector.map σ a) ∧
      WittVector.constantCoeff (WittVector.map σ a) = σ b := by sorry
