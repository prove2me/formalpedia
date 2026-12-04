-- Prove2me | Theorems.hex_37.hex_b2.Thm_PositivityTheory_HtPt_Cd_chart_affine
-- name    : PositivityTheory.HtPt.Cd.chart_affine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:12:17.060854+00:00
-- url     : https://prove2.me/theorems/37b22818-24ee-506d-adbf-9a990a2d795e
-- title:
--   Cd: chart affine
-- statement:
--   The Cd construction uses the chart affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CdChart.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CdChart.lean#L62-L89

import Definitions.hex_fd.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartOfBasis
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_53.hex_35.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdChart
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory

theorem PositivityTheory.HtPt.Cd.chart_affine : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X0 : Scheme.{0}) (t : SAB H X0) (z : X0), ∃ (A : Type) (_ : CommRing A) (j : Sp A ⟶ X0) (d : ℕ) (G : Germ.FGLaw A d) (a : Germ.OAct (𝓞 E) G) (tg : Fin d → (Sp (DualNumber A) ⟶ t.G.left)) (x : ∀ m, jOG j d m 1 ⟶ t.G) (c : t.PP.L.ι), IsOpenImmersion j ∧ z ∈ Set.range j ∧ IsChartG t j d G.F a.act tg (fun l i => if l = i then 1 else 0) x ∧ (∀ l, IsTanAtG t j (tg l)) ∧ (∀ w, IsTanAtG t j w → ∃! b : Fin d → A, IsCombAtG t j tg b w) ∧ Set.range (j ≫ eSec t.G) ⊆ (t.PP.L.U c : Set t.G.left) := by sorry
