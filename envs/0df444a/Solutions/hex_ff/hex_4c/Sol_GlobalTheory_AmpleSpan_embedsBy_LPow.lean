-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.embedsBy_LPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:03:21.834943+00:00
-- url     : https://prove2.me/submissions/08dbdbb7-4224-416a-8699-c3f7623644bb

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_4a.hex_19.Thm_GlobalTheory_AmpleSpan_embedsBy_of_isPullback
import Theorems.hex_37.hex_e7.Thm_GlobalTheory_AmpleSpan_inSpan_iff_mem_span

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
    {U : S.Opens} (hU : IsAffineOpen U) (T : Over S) [IsAffine T.left] (g : T.left ⟶ U.toScheme)
    (hg : g ≫ U.ι = T.hom) {ι : Type} [Fintype ι] (t : ι → LB.Sec (LPow A L N T))
    (ht : Submodule.span Γ(T.left, ⊤)
      (Set.range fun i => (SecM.ofSec A (t i) : SecM A L N T)) = ⊤) :
    EmbedsBy (fst T A).left t :=
  (embedsBy_of_isPullback A hL hA hU (g := g) (φ := (snd T A).left)
    (by rw [hg]; exact (IsPullback.of_hasPullback T.hom A.hom).flip) (by simp) t
    fun s => (inSpan_iff_mem_span A t s).2 (by rw [ht]; trivial)).1
end GlobalTheory.AmpleSpan
