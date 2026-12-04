-- Prove2me | Theorems.hex_28.hex_da.Thm_GlobalTheory_ParamLabel_Congr_pow_eq_iff
-- name    : GlobalTheory.ParamLabel.Congr.pow_eq_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:12:24.153356+00:00
-- url     : https://prove2.me/theorems/28da1428-5f43-5748-91c2-7fb53af8d113
-- title:
--   Congr: pow eq iff
-- statement:
--   The Congr construction uses the pow eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelledCharactersEqAndCongrPrimeToPart.lean#L85-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelledCharactersEqAndCongrPrimeToPart.lean#L85-L117

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_0e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelledCharactersEqAndCongrPrimeToPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.ParamLabel GlobalTheory.ParamLabel.Congr
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ParamLabel.Congr.pow_eq_iff (L : GlobalTheory.GLq.LabelDatum p) {d : ℕ} (hd : 0 < d) {θ θ' : Tor p d →* ℂˣ} {x x' : Fbar p}
    (h : LabelsChar L θ x) (h' : LabelsChar L θ' x') (m : ℕ) : θ ^ m = θ' ^ m ↔ x ^ m = x' ^ m := by sorry
