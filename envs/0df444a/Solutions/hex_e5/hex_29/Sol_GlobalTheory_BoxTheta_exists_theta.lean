-- Prove2me | solution 1 for GlobalTheory.BoxTheta.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:44:58.796216+00:00
-- url     : https://prove2.me/submissions/e6afbd0f-7e34-4010-9685-30d3f7b05774

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Theorems.hex_05.hex_96.Thm_GlobalTheory_BoxTheta_exists_gen_of_section

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxTheta
variable {S : Scheme.{0}}
namespace GlobalTheory.BoxTheta
theorem _root_.solution (hK : KerPowSt) [IsLocallyNoetherian S] (P : PolAV S) {k : ℕ} (hk : 1 ≤ k) {T : Over S}
    [Subsingleton T.left] [Nonempty T.left] (x : T ⟶ P.A) (hx : x ^ k = 1) :
    ∃ θ : ThetaGrp P.A P.L (k : ℤ) T, θ.pt = x := by
  obtain ⟨p⟩ := ‹Nonempty T.left›
  obtain ⟨V, hV, c, hc⟩ := (hK S P k hk T x).2 hx p
  have hr : Set.range (𝟙 (T ⊗ P.A).left : (T ⊗ P.A).left ⟶ _) ⊆ Set.range ((fst T P.A).left ⁻¹ᵁ V).ι := by
    intro y _
    exact ⟨⟨y, show (fst T P.A).left y ∈ V from Subsingleton.elim p ((fst T P.A).left y) ▸ hV⟩, rfl⟩
  obtain ⟨t, ht⟩ := exists_gen_of_section _ _ (IsOpenImmersion.lift _ _ hr) (IsOpenImmersion.lift_fac _ _ hr) c hc
  exact ⟨⟨x, t, ht⟩, rfl⟩
end GlobalTheory.BoxTheta
