-- Prove2me | Theorems.hex_1f.hex_32.Thm_GlobalTheory_Shin_HcAssoc_stage_right
-- name    : GlobalTheory.Shin.HcAssoc.stage_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:38:14.710889+00:00
-- url     : https://prove2.me/theorems/1f32b168-90bc-4db0-b084-0d474f2cec9a
-- title:
--   Hc Assoc: stage right
-- statement:
--   The Hc Assoc construction uses the stage right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L129-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L129-L144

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

theorem GlobalTheory.Shin.HcAssoc.stage_right [Fintype F] {a m n : ℕ} (hn : n = a + m) (k : ℂ) (φ Fm : GL (Fin m) F → ℂ)
    (α : GL (Fin a) F → ℂ) (hF : ∀ u, Fm u = k * ∑ h : GL (Fin m) F, φ (h⁻¹ * u * h)) (x : GL (Fin n) F) :
    hcT a m (fun u v => α u * Fm v) n x =
      k * (Nat.card (GL (Fin m) F) : ℂ) * hcT a m (fun u v => α u * φ v) n x := by sorry
