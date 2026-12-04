-- Prove2me | Theorems.hex_2a.hex_92.Thm_GlobalTheory_GoodMetric_isGraded_ofDivisor
-- name    : GlobalTheory.GoodMetric.isGraded_ofDivisor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:35:35.563387+00:00
-- url     : https://prove2.me/theorems/2a92f9be-b29d-5116-80e6-b9fb2a7460a6
-- title:
--   Good Metric: is Graded of Divisor
-- statement:
--   The Good Metric construction uses the is Graded of Divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AntisymmFibrePointTwo.lean#L117-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AntisymmFibrePointTwo.lean#L117-L123

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.GoodMetric
variable {F : Type} [Field F] {ι : Type} {m : ι → ℕ} {X : Var F} {σ : F →+* ℂ}

theorem GlobalTheory.GoodMetric.isGraded_ofDivisor (Δ : X.Dv) : IsGraded (lineFlag (ofDivisor Δ)) fun _ => Δ := by sorry
