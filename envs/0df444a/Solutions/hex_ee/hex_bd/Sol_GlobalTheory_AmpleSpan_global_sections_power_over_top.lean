-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.global_sections_power_over_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:06:06.528936+00:00
-- url     : https://prove2.me/submissions/3ba4171c-c271-40e1-bdb0-d8896fde53e3

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_ab.hex_31.Thm_GlobalTheory_AmpleSpan_exists_equiv_secScal
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_AmpleSpan_formEq_const
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_AmpleSpan_sum_one_fin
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
omit [GrpObj A]
namespace GlobalTheory.AmpleSpan
theorem _root_.solution (hL : L.IsLB) (N : ℕ) :
    ∃ E : H0 L N ≃ LB.Sec (powOver A L ⊤ N),
      ∀ s s', GeneratorPullback.SecScal L _ _ s' _ _ s (A.hom ⁻¹ᵁ ⊤).ι 1 ↔ E s = s' :=
  have : IsIso (A.hom ⁻¹ᵁ ⊤).ι := A.left.topIso.isIso_hom
  exists_equiv_secScal hL (formEq_const (Category.comp_id _) (sum_one_fin N).symm)
end GlobalTheory.AmpleSpan
