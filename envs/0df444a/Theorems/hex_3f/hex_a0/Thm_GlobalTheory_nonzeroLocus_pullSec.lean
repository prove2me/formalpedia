-- Prove2me | Theorems.hex_3f.hex_a0.Thm_GlobalTheory_nonzeroLocus_pullSec
-- name    : GlobalTheory.nonzeroLocus_pullSec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:24.6+00:00
-- url     : https://prove2.me/theorems/3fa062ae-e0c3-5b3d-b33c-28a40424c03e
-- title:
--   Global Theory: nonzero Locus pull Sec
-- statement:
--   The Global Theory construction uses the nonzero Locus pull Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L111-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L111-L128

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X}
variable {K K' : Type} [Fintype K] [Fintype K']

theorem GlobalTheory.nonzeroLocus_pullSec (φ : K → (Y ⟶ X)) (ε : K → ℤ) (s : (LB.LinComb L φ ε).Sec) (h : Z ⟶ Y) :
    nonzeroLocus (DVR.pullSec L φ ε s h) = h ⁻¹ᵁ nonzeroLocus s := by sorry
