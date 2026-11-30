-- Prove2me | Theorems.hex_17.hex_be.Thm_GlobalTheory_Published_AutFinGL_Model_cap_rank_one
-- name    : GlobalTheory.Published.AutFinGL.Model.cap_rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:58:48.515321+00:00
-- url     : https://prove2.me/theorems/17be16c0-db7d-5082-bee4-539f13bcb0a8
-- title:
--   Model: cap rank one
-- statement:
--   The Model construction uses the cap rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FiniteRankZero.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FiniteRankZero.lean#L23-L24

import Mathlib
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_53.hex_bc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteRankZero_3e3ee63b7f423cb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep Formalism.L2.Host
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AutFinGL GlobalTheory.Published.AutFinGL.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.Published.AutFinGL.Model.cap_rank_one (τ : E →+* ℂ) (u : ℂ) (φ : Sm E 1) : cap τ u φ = u • φ + Eop τ 0 0 φ := by sorry
