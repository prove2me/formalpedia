-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.embedsBy_baseAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:25:56.015872+00:00
-- url     : https://prove2.me/submissions/bc556868-2417-4b2a-bea1-f0b954668306

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_ff.hex_4c.Thm_GlobalTheory_AmpleSpan_embedsBy_LPow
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
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {N : ℕ}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution [UniversallyClosed A.hom] (hL : L.IsLB) (hA : VeryAmpleAt A L N)
    {V : S.Opens} (hV : IsAffineOpen V) {R : Type} [CommRing R]
    (x : Spec (CommRingCat.of R) ⟶ (overRes (T := baseOver S) V).left) {ι : Type} [Fintype ι]
    (t : ι → LB.Sec (LPow A L N (baseAt x)))
    (ht : Submodule.span Γ((baseAt x).left, ⊤)
      (Set.range fun i => (SecM.ofSec A (t i) : SecM A L N (baseAt x))) = ⊤) :
    EmbedsBy (fst (baseAt x) A).left t :=
  have : IsAffine (baseAt x).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  embedsBy_LPow A hL hA hV (baseAt x) x (congrArg (x ≫ ·) (Category.comp_id V.ι).symm) t ht
end GlobalTheory.AmpleSpan
