-- Prove2me | Theorems.hex_19.hex_a5.Thm_GlobalTheory_BranchTop_supp_single
-- name    : GlobalTheory.BranchTop.supp_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:23:15.21498+00:00
-- url     : https://prove2.me/theorems/19a5cb62-6d0e-5587-aeeb-10a5bd085e0f
-- title:
--   Branch Top: supp single
-- statement:
--   The Branch Top construction uses the supp single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L49-L54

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

theorem GlobalTheory.BranchTop.supp_single {P : Ix R S → Ix R S → Prop} {a b : Ix R S} (h : P a b) : Supp P (Eab a b) := by sorry
