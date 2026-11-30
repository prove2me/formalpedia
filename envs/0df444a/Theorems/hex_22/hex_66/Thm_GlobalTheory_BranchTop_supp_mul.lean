-- Prove2me | Theorems.hex_22.hex_66.Thm_GlobalTheory_BranchTop_supp_mul
-- name    : GlobalTheory.BranchTop.supp_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:18:54.52158+00:00
-- url     : https://prove2.me/theorems/22662719-8e5c-45d1-a31d-a00174a285d2
-- title:
--   Branch Top: supp mul
-- statement:
--   The Branch Top construction uses the supp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L29-L38

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}

theorem GlobalTheory.BranchTop.supp_mul {P Q Z : Ix R S → Ix R S → Prop} (h : ∀ a k b, P a k → Q k b → Z a b)
    {X Y : Mat R S} (hX : Supp P X) (hY : Supp Q Y) : Supp Z (X * Y) := by sorry
