-- Prove2me | Theorems.hex_02.hex_55.Thm_GlobalTheory_Adelic_projTuple_mem_chart_of_mem_support
-- name    : GlobalTheory.Adelic.projTuple.mem_chart_of_mem_support
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:07:53.523304+00:00
-- url     : https://prove2.me/theorems/02554163-585d-57b1-995e-a4a64ca48af9
-- title:
--   proj Tuple: mem chart of mem support
-- statement:
--   The proj Tuple construction uses the mem chart of mem support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L68-L77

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

theorem GlobalTheory.Adelic.projTuple.mem_chart_of_mem_support (y : lineBC.Y) (hy : y ∈ (lineBC.cut fun _ : Fin 1 => ![1, 0]).support) :
    (projSys ℚ 1).bcFst ℚ y ∈ chart ℚ 1 1 := by sorry
