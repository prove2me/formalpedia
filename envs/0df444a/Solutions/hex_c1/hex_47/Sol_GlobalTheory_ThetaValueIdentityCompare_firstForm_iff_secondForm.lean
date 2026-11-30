-- Prove2me | solution 1 for GlobalTheory.ThetaValueIdentityCompare.firstForm_iff_secondForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:33.445799+00:00
-- url     : https://prove2.me/submissions/5fa75f8b-711e-453c-9b86-9445b458dbe3

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Theorems.hex_87.hex_d3.Thm_GlobalTheory_ThetaValueIdentityCompare_overLa_iff
import Theorems.hex_d4.hex_2a.Thm_GlobalTheory_ThetaValueIdentityCompare_rhs_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (R : Comparison₂) : FirstForm R ↔ SecondForm R := by
  constructor
  · intro hA D T h j hj _ nab hnab w x P hP f hf V io y e la ho hy hM
    obtain ⟨V', i, e', y', ho', hy', hR, C, F, g, hF, hg, hI, hv⟩ :=
      hA D T h j hj nab hnab w x P hP f hf V io y e la ho hy hM
    obtain ⟨r, hr, -⟩ := (overLa_iff ho hy i e').1 ho'
    exact ⟨V', i, r, y', F, C, g, hr, hy', hR, hF, hg, hI, hv.trans (rhs_eq C P g)⟩
  · intro hB D T h j hj _ nab hnab w x P hP f hf V io y e la ho hy hM
    obtain ⟨V', i, r, y', F, C, g, hr, hy', hR, hF, hg, hI, hv⟩ :=
      hB D T h j hj nab hnab w x P hP f hf V io y e la ho hy hM
    exact ⟨V', i, r * e, y', (overLa_iff ho hy i _).2 ⟨r, hr, rfl⟩, hy', hR, C, F, g, hF, hg, hI,
      hv.trans (rhs_eq C P g).symm⟩
end GlobalTheory.ThetaValueIdentityCompare
