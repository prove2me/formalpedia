-- Prove2me | Theorems.hex_3d.hex_60.Thm_GlobalTheory_PsCo_Pc3_pB_inG
-- name    : GlobalTheory.PsCo.Pc3.pB_inG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:04:36.758239+00:00
-- url     : https://prove2.me/theorems/3d60004e-4706-5361-8460-043d48eb3e80
-- title:
--   Pc3: p B in G
-- statement:
--   The Pc3 construction uses the p B in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PBConjTranspose.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PBConjTranspose.lean#L24-L31

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM inG Jm)
open GlobalTheory.PsCo.Pc1
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
variable {n : ℕ}

theorem GlobalTheory.PsCo.Pc3.pB_inG (ε : Fin n → Bool) (B : Mode ε → ℂ) : inG ε (pB ε B) := by sorry
