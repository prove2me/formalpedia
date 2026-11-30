-- Prove2me | Theorems.hex_32.hex_9c.Thm_GlobalTheory_LKCount_LeftCosets_mk_eq_mk
-- name    : GlobalTheory.LKCount.LeftCosets.mk_eq_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:01:48.451518+00:00
-- url     : https://prove2.me/theorems/329c96da-ff9e-42f1-a148-708fdbc4b2bd
-- title:
--   Left Cosets: mk eq mk
-- statement:
--   The Left Cosets construction uses the mk eq mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean#L25-L26

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKCount
open GlobalTheory.LKCount.LeftCosets
variable {Γ G : Type} [Group Γ] [Group G] (ι : Γ →* G) (K : Subgroup G)
variable {ι K}

theorem GlobalTheory.LKCount.LeftCosets.mk_eq_mk {x y : G} : mk ι K x = mk ι K y ↔ x⁻¹ * y ∈ K := by sorry
