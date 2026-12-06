-- Prove2me | Theorems.hex_18.hex_35.Thm_GlobalTheory_CurveDens_tendsto_partial_log
-- name    : GlobalTheory.CurveDens.tendsto_partial_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:56.50492+00:00
-- url     : https://prove2.me/theorems/1835ec12-f08a-52cc-8eff-6444411d3147
-- title:
--   Curve Dens: tendsto partial log
-- statement:
--   The Curve Dens construction uses the tendsto partial log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityInequalityLogOneSubCosSq.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityInequalityLogOneSubCosSq.lean#L52-L56

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMeasureDensityExistsStatement
import Definitions.hex_14.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityInequalityLogOneSubCosSq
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurveDens
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}

theorem GlobalTheory.CurveDens.tendsto_partial_log {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, x ^ (n + 1) / ((n : ℝ) + 1)) atTop
      (𝓝 (-Real.log (1 - x))) := by sorry
