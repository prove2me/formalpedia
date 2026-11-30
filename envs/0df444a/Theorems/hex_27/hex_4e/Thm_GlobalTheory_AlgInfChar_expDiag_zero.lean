-- Prove2me | Theorems.hex_27.hex_4e.Thm_GlobalTheory_AlgInfChar_expDiag_zero
-- name    : GlobalTheory.AlgInfChar.expDiag_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:05:49.569141+00:00
-- url     : https://prove2.me/theorems/274e6520-9e38-5cef-ae19-e2541928d864
-- title:
--   Alg Inf Char: exp Diag zero
-- statement:
--   The Alg Inf Char construction uses the exp Diag zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L267-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L267-L269

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
omit [NumberField E]

theorem GlobalTheory.AlgInfChar.expDiag_zero : expDiag (0 : Fin a → Cinf E) = 1 := by sorry
