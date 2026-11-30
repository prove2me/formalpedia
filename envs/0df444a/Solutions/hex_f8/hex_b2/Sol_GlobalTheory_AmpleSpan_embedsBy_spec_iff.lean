-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.embedsBy_spec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:14.758111+00:00
-- url     : https://prove2.me/submissions/0f5dc086-05b2-4337-a1d6-aa20ef12a458

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) {H : LB X}
    {ι : Type} (s : ι → LB.Sec H) : EmbedsBy f s ↔
      (⨆ i, nonzeroLocus (s i) = ⊤) ∧ ∀ i, IsAffineOpen (nonzeroLocus (s i)) ∧
        ∃ r : ι → Γ(X, nonzeroLocus (s i)), (∀ j, IsRatio (s j) (s i) (r j)) ∧
          Function.Surjective (MvPolynomial.eval₂Hom ((resG X le_top).comp (f.appTop.hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)) r) := by
  refine and_congr_right fun _ => forall_congr' fun i => and_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ => ?_
  have e : MvPolynomial.eval₂Hom ((resG X le_top).comp (f.appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)) r =
      (MvPolynomial.eval₂Hom (f.appLE ⊤ (nonzeroLocus (s i)) le_top).hom r).comp
        (MvPolynomial.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) :=
    RingHom.ext fun p => (MvPolynomial.eval₂Hom_map_hom
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r
      (f.appLE ⊤ (nonzeroLocus (s i)) le_top).hom p).symm
  rw [e, RingHom.coe_comp]
  exact (Function.Surjective.of_comp_iff _ (MvPolynomial.map_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2)).symm
end GlobalTheory.AmpleSpan
