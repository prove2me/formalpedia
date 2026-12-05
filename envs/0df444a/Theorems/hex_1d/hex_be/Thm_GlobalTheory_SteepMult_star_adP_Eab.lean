-- Prove2me | Theorems.hex_1d.hex_be.Thm_GlobalTheory_SteepMult_star_adP_Eab
-- name    : GlobalTheory.SteepMult.star_adP_Eab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:19:39.230256+00:00
-- url     : https://prove2.me/theorems/1dbe57cd-1bd1-5eee-acfb-a04eb26b45ab
-- title:
--   Steep Mult: star ad P Eab
-- statement:
--   The Steep Mult construction uses the star ad P Eab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitaryTAct.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitaryTAct.lean#L10-L17

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult

theorem GlobalTheory.SteepMult.star_adP_Eab {R S : ℕ} (a b : Ix R S) (y x : NC R S) :
    (starRingEnd ℂ) (adP (Eab a b) y x) = adP (Eab b a) x y := by sorry
