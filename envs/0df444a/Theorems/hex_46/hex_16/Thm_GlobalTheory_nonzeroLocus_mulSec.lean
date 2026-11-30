-- Prove2me | Theorems.hex_46.hex_16.Thm_GlobalTheory_nonzeroLocus_mulSec
-- name    : GlobalTheory.nonzeroLocus_mulSec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:16:37.235945+00:00
-- url     : https://prove2.me/theorems/46165624-f5a1-421e-914b-fea87a7825f5
-- title:
--   Global Theory: nonzero Locus mul Sec
-- statement:
--   The Global Theory construction uses the nonzero Locus mul Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L130-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L130-L155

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

theorem GlobalTheory.nonzeroLocus_mulSec (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ)
    (s : (LB.LinComb L φ ε).Sec) (s' : (LB.LinComb L φ' ε').Sec) :
    nonzeroLocus (DVR.mulSec L φ ε φ' ε' s s') = nonzeroLocus s ⊓ nonzeroLocus s' := by sorry
