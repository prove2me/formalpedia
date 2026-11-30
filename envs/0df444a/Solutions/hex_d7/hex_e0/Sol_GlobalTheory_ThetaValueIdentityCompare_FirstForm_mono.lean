-- Prove2me | solution 1 for GlobalTheory.ThetaValueIdentityCompare.FirstForm.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:16.293609+00:00
-- url     : https://prove2.me/submissions/9c83a4b9-d11c-42b1-9a78-335b7014f1af

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm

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
open GlobalTheory GlobalTheory.ThetaValueIdentityCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaValueIdentityCompare
namespace FirstForm
theorem _root_.solution {R R' : Comparison₂} (hR : ∀ D T j V io V' i y y', R D T j V io V' i y y' → R' D T j V io V' i y y')
    (hA : FirstForm R) : FirstForm R' := by
  intro D T h j hj _ nab hnab w x P hP f hf V io y e la ho hy hM
  obtain ⟨V', i, e', y', ho', hy', h1, h2⟩ := hA D T h j hj nab hnab w x P hP f hf V io y e la ho hy hM
  exact ⟨V', i, e', y', ho', hy', hR _ _ _ _ _ _ _ _ _ h1, h2⟩
end FirstForm
end GlobalTheory.ThetaValueIdentityCompare
