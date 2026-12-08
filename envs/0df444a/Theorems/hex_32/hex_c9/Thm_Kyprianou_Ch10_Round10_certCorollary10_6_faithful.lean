-- Prove2me | Theorems.hex_32.hex_c9.Thm_Kyprianou_Ch10_Round10_certCorollary10_6_faithful
-- name    : Kyprianou.Ch10.Round10.certCorollary10_6_faithful
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T15:58:19.933485+00:00
-- url     : https://prove2.me/theorems/32c985ef-f7bf-57c7-aa0a-591d4612be60
-- title:
--   Chapter 10 Corollary 10.6 with the standing hypotheses of Theorem 10.5
-- statement:
--   The faithful form of Corollary 10.6: the corollary of the formalized Theorem 10.5, carrying branching, path Markov and cadlag paths. The published obligation drops all three, so it is strictly stronger than the corollary of the formalized Theorem 10.5, and the published counterexample settles that over-strong form only.
-- source:
--   Kyprianou (2006), Chapter 10; round ten repair and decomposition cards

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The faithful form of Chapter 10 Corollary 10.6: the corollary of the
formalized Theorem 10.5, carrying the same three standing hypotheses as that
theorem, namely branching, path Markov and cadlag paths.

The published obligation certCorollary10_6 drops all three, so the formalized
corollary is strictly stronger than the corollary of the formalized Theorem 10.5,
and the platform refutes that over-strong form with the Proved theorem
Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness. That
counterexample settles the over-strong statement only, so the faithful
obligation has to be carried by a card of its own.

This card is the corrected obligation. It is not a proof of it. -/

theorem Kyprianou.Ch10.Round10.certCorollary10_6_faithful :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.HasBranching Y →
        Kyprianou.Ch10.HasPathMarkov Y →
        Kyprianou.Ch10.HasCadlagPaths Y →
        Kyprianou.Ch10.StageD.corollary10_6_source_type Y T := by
  sorry
