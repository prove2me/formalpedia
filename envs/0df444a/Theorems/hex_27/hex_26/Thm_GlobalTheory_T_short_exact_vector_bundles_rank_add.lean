-- Prove2me | Theorems.hex_27.hex_26.Thm_GlobalTheory_T_short_exact_vector_bundles_rank_add
-- name    : GlobalTheory.T.short_exact_vector_bundles_rank_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:58:00.051038+00:00
-- url     : https://prove2.me/theorems/27267ef1-2dbf-5109-8417-2c1b9cb9d4e7
-- title:
--   T: short exact vector bundles rank add
-- statement:
--   The T construction uses the short exact vector bundles rank add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactVectorBundlesRankAddStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactVectorBundlesRankAddStatement.lean#L12-L13

import Mathlib
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAddStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.short_exact_vector_bundles_rank_add : ∀ (X : Scheme.{0}) (S : ShortComplex X.Modules) (r s : ℕ), S.ShortExact → IsVB S.X₁ r → IsVB S.X₃ s → IsVB S.X₂ (r + s) := by sorry
