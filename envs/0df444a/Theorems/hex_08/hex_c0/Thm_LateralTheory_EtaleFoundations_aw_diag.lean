-- Prove2me | Theorems.hex_08.hex_c0.Thm_LateralTheory_EtaleFoundations_aw_diag
-- name    : LateralTheory.EtaleFoundations.aw_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:37.974483+00:00
-- url     : https://prove2.me/theorems/08c06681-ec35-5c53-852e-aff5620bb457
-- title:
--   Etale Foundations: aw diag
-- statement:
--   The Etale Foundations construction uses the aw diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TAwAssoc0Of.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TAwAssoc0Of.lean#L9-L15

import Definitions.hex_42.hex_32.Def_Development_EtaleCohomology_TateTwists_EtaleCochainCupAssocOfCupSpecAndAlexanderWhitney
import Definitions.hex_a5.hex_4e.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationLinear
import Definitions.hex_f0.hex_bb.Def_Development_EtaleCohomology_TateTwists_EtaleSimplexSubfaceComposition
import Definitions.hex_d1.hex_df.Def_Development_EtaleCohomology_TateTwists_TAwAssoc0Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.aw_diag {M : Type*} [AddCommMonoid M] (N : ℕ) (Φ : ℕ → ℕ → M) :
    ∑ q ∈ Finset.range (N + 1), ∑ p ∈ Finset.range (q + 1), Φ p (q - p) =
      ∑ p ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N - p + 1), Φ p r := by sorry
