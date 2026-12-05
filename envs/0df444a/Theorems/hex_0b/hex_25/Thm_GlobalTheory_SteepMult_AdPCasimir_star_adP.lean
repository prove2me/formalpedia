-- Prove2me | Theorems.hex_0b.hex_25.Thm_GlobalTheory_SteepMult_AdPCasimir_star_adP
-- name    : GlobalTheory.SteepMult.AdPCasimir.star_adP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:20:32.269696+00:00
-- url     : https://prove2.me/theorems/0b2572a3-e2c3-5658-a166-d8a43b48441c
-- title:
--   Ad PCasimir: star ad P
-- statement:
--   The Ad PCasimir construction uses the star ad P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonality.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointBlockOrthogonality.lean#L40-L43

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.AdPCasimir
variable {R S : ℕ}

theorem GlobalTheory.SteepMult.AdPCasimir.star_adP (a b : Ix R S) (y z : NC R S) :
    (starRingEnd ℂ) (adP (Eab b a) y z) = adP (Eab b a) y z := by sorry
