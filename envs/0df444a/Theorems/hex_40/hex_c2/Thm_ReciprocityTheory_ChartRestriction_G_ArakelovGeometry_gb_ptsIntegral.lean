-- Prove2me | Theorems.hex_40.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gb_ptsIntegral
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gb_ptsIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:23.462348+00:00
-- url     : https://prove2.me/theorems/40c225da-c789-4fad-a056-4470b62ddc76
-- title:
--   Arakelov Geometry: gb pts Integral
-- statement:
--   The Arakelov Geometry construction uses the gb pts Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/AMassStB.lean#L230-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/AMassStB.lean#L230-L252

import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_55.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory Filter Topology
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gb_ptsIntegral (hInd : PtsIndepStatement) {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)}
    (hL : IsSmoothHerm (HermLine.ofCone m))
    (harith : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1))
    {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) (hFS : IsPullFS x e m) :
    ptsIntegral (ι := GlobalTheory κ) (coordIdeal ℤ x) (purePot m D) (fun _ => 1) = projDeg x e := by sorry
