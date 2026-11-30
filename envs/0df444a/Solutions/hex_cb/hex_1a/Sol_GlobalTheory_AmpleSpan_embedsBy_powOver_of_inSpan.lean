-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.embedsBy_powOver_of_inSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:03:22.694294+00:00
-- url     : https://prove2.me/submissions/babdcc01-32a0-4e2a-b339-fa2ec87bf15d

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_41.hex_bb.Thm_GlobalTheory_AmpleSpan_EmbedsBy_of_inSpan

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
theorem _root_.solution [UniversallyClosed A.hom] {U : S.Opens} (hU : IsAffineOpen U)
    {M : ℕ} {s : Fin (M + 1) → LB.Sec (powOver A L U N)} (hs : EmbedsBy (A.hom ∣_ U) s)
    {ι : Type} [Fintype ι] (t : ι → LB.Sec (powOver A L U N))
    (hst : ∀ j, InSpan (A.hom ∣_ U) t (s j)) : EmbedsBy (A.hom ∣_ U) t :=
  have : IsAffine U := hU
  hs.of_inSpan hst
end GlobalTheory.AmpleSpan
