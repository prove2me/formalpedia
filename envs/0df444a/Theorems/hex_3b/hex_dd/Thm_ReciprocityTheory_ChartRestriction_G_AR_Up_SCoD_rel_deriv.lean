-- Prove2me | Theorems.hex_3b.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoD_rel_deriv
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD.rel_deriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:44:58.414574+00:00
-- url     : https://prove2.me/theorems/3bdd6aba-5f64-4123-a11c-345dc24f6aa1
-- title:
--   SCo D: rel deriv
-- statement:
--   The SCo D construction uses the rel deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfD.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfD.lean#L22-L52

import Definitions.hex_f2.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfC
import Definitions.hex_a1.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA ReciprocityTheory.ChartRestriction.G.AR.Up.SCoC
noncomputable section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
  {Fr : Type*} [NormedAddCommGroup Fr] [NormedSpace ℂ Fr]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.SCoD.rel_deriv {ιB : Type} [Fintype ιB] (sg : K →+* ℂ) {U Gen : Set Fr} (hU : IsOpen U)
    (hUG : U ⊆ closure Gen) (pt : Fr → Ω →+* ℂ) (hpt : ∀ y ∈ Gen, (pt y).comp (algebraMap K Ω) = sg)
    (vb : ιB → Fr → ℂ) (vj : Fr → ℂ) (hvb : ∀ b, ∀ y ∈ U, DifferentiableAt ℂ (vb b) y)
    (hvj : ∀ y ∈ U, DifferentiableAt ℂ vj y) (yB : ιB → Ω) (a : Ω)
    (hGb : ∀ y ∈ Gen ∩ U, ∀ b, vb b y = pt y (yB b)) (hGa : ∀ y ∈ Gen ∩ U, vj y = pt y a)
    (hy : AlgebraicIndependent K yB) (ha : IsAlgebraic (Algebra.adjoin K (Set.range yB)) a)
    (c : V → Fr) (hc : Differentiable ℂ c) (x : Fr) (hc0 : c 0 = x) (hx : x ∈ Gen ∩ U) :
    ∃ co : ιB → Ω, fderiv ℂ (fun z => vj (c z)) 0 =
      ∑ b, pt x (co b) • fderiv ℂ (fun z => vb b (c z)) 0 := by sorry
