-- Prove2me | Theorems.hex_0e.hex_02.Thm_LateralTheory_E_LeafGlueTwoPfQS_compact_inter_range
-- name    : LateralTheory.E.LeafGlueTwoPfQS.compact_inter_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:11:48.645069+00:00
-- url     : https://prove2.me/theorems/0e02cecb-bf95-5d81-8fa8-4424f3feb41e
-- title:
--   Leaf Glue Two Pf QS: compact inter range
-- statement:
--   The Leaf Glue Two Pf QS construction uses the compact inter range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L16-L23

import Definitions.hex_2c.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfFP
import Definitions.hex_1e.hex_dc.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfQS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology GlobalTheory.GlueModels LateralTheory.E.LeafGlueTwoPfFP
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueTwoPfQS

theorem LateralTheory.E.LeafGlueTwoPfQS.compact_inter_range {W A D : Scheme.{0}} (φ : W ⟶ A) (e : A ⟶ D) [IsOpenImmersion e] [QuasiCompact φ]
    {s : Set D} (hs : IsCompact s) (ho : IsOpen s) (h : s ⊆ Set.range e) :
    IsCompact (s ∩ Set.range (φ ≫ e)) := by sorry
