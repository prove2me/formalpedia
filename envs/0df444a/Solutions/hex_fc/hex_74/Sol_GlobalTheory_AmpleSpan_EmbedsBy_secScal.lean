-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.EmbedsBy.secScal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:19:12.643557+00:00
-- url     : https://prove2.me/submissions/cb083726-61e4-4f42-91c8-ca8bac594104

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
variable {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y' ⟶ X)} {ε' : K' → ℤ} {h : Y' ⟶ Y}
namespace GlobalTheory.AmpleSpan
namespace EmbedsBy
theorem _root_.solution (hL : L.IsLB) {B B' : Scheme.{0}} [IsAffine B] [IsAffine B'] {f : Y ⟶ B}
    {f' : Y' ⟶ B'} {g : B' ⟶ B} (sq : IsPullback h f' f g) {ι : Type}
    {s : ι → LB.Sec (LB.LinComb L φ ε)} (hs : EmbedsBy f s) {s' : ι → LB.Sec (LB.LinComb L φ' ε')}
    (hs' : ∀ i, GeneratorPullback.SecScal L φ' ε' (s' i) φ ε (s i) h 1) : EmbedsBy f' s' := by
  refine hs.pull sq fun y => ?_
  choose I hI using fun χ : Y' ⟶ X => exists_chart hL (χ y)
  have hI' : Good L y I := hI
  refine ⟨_, _, hI'.mem φ h, hI'.mem φ' (𝟙 Y'), 1, fun i => ?_⟩
  have := SectionScalarValuation.secScal_sval (hs' i) (𝟙 Y') y hI'
  rw [Category.id_comp] at this
  rw [Units.val_one, one_mul]
  exact this
end EmbedsBy
end GlobalTheory.AmpleSpan
