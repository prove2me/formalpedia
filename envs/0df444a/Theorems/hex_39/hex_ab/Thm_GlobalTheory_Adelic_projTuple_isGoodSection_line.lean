-- Prove2me | Theorems.hex_39.hex_ab.Thm_GlobalTheory_Adelic_projTuple_isGoodSection_line
-- name    : GlobalTheory.Adelic.projTuple.isGoodSection_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:10:27.858508+00:00
-- url     : https://prove2.me/theorems/39abd413-cc92-5fa5-831f-7b833f74fc95
-- title:
--   proj Tuple: is Good Section line
-- statement:
--   The proj Tuple construction uses the is Good Section line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L109-L115

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace
open GlobalTheory.Adelic.projTuple

theorem GlobalTheory.Adelic.projTuple.isGoodSection_line : (projTuple 1).IsGoodSection ℚ (fun _ => ![1, 0]) ∧
    ((projTuple 1).geomPts ℚ ((projTuple 1).linSection ℚ fun _ => ![1, 0])).ncard = 1 := by sorry
