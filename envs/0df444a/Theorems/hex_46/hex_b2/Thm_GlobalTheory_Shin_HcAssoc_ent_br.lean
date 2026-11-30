-- Prove2me | Theorems.hex_46.hex_b2.Thm_GlobalTheory_Shin_HcAssoc_ent_br
-- name    : GlobalTheory.Shin.HcAssoc.ent_br
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:36:38.65227+00:00
-- url     : https://prove2.me/theorems/46b2ba68-58bf-4754-83be-c270af60fd60
-- title:
--   Hc Assoc: ent br
-- statement:
--   The Hc Assoc construction uses the ent br property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L152-L156

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.HcAssoc.ent_br {a m n : ℕ} (M : Matrix (Fin n) (Fin n) F) {i j : ℕ} (hi : i < m) (hj : j < m) :
    ent (br a m M) i j = ent M (a + i) (a + j) := by sorry
