-- Prove2me | Theorems.hex_44.hex_5c.Thm_GlobalTheory_DlUp_isDl_sl_upper
-- name    : GlobalTheory.DlUp.isDl_sl_upper
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:01.868931+00:00
-- url     : https://prove2.me/theorems/445cf92c-0d6e-4ec8-8b8a-115e168dfba6
-- title:
--   Dl Up: is Dl sl upper
-- statement:
--   The Dl Up construction uses the is Dl sl upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionUpperTriangularAction.lean#L75-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionUpperTriangularAction.lean#L75-L118

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_fe.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerExpSlashUpperTriangularEqSubstStatement
import Definitions.hex_f7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOneStatement
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesQDerivativeSubstUpperTriangularStatement
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionUpperTriangularAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.DlUp
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.DlUp.isDl_sl_upper : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (A : ValuationSubring Ω) (N l : ℕ) [Fact l.Prime] (n : ℕ) (g : GQ), ent g 1 0 = 0 → 0 < ent g 0 0 → 0 < ent g 1 1 → algebraMap ℚ Ω (ent g 0 0 / ent g 1 1) ∈ A →
  ∀ (f : X.K) (φ : HahnSeries ℚ Ω), IsDl X A l n 1 f φ →
    IsDl X A l n 1 (X.sl g f) (HahnSeries.C (algebraMap ℚ Ω (ent g 0 0 / ent g 1 1)) * sub ε (ent g 0 0) (ent g 0 1) (ent g 1 1) φ) := by sorry
