-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Lie.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:23:25.599764+00:00
-- url     : https://prove2.me/submissions/483ed316-88c7-4f93-8ad4-c89b241fcff4

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_f6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGroupTangentLiftStatement
import Definitions.hex_da.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieA
import Definitions.hex_57.hex_0c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieB
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Theorems.hex_47.hex_78.Thm_GlobalTheory_T_smooth_group_tangent_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open PositivityTheory.HtPt.Htat.Lie
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace PositivityTheory.HtPt.Htat.Lie
theorem _root_.solution [Smooth G.hom] {R : Type} [CommRing R] (x : Sp R ⟶ S) :
    ∃ (J : Type) (_ : Finite J) (f : J → R), Ideal.span (Set.range f) = ⊤ ∧ ∀ i, SmChart G x (f i) := by
  have hspan : Ideal.span {f : R | SmChart G x f} = ⊤ := by
    by_contra hne
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨f, hf, h⟩ := GlobalTheory.T.smooth_group_tangent_lift S G R x p
    exact hf (hle (Ideal.subset_span h))
  obtain ⟨s, hs, hsp⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  refine ⟨s, inferInstance, fun i => i, ?_, fun i => hs i.2⟩
  rw [Subtype.range_coe_subtype]
  exact hsp
end PositivityTheory.HtPt.Htat.Lie
