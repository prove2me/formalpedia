-- Prove2me | solution 1 for GlobalTheory.PhiValue.exists_ratio_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:38:58.1271+00:00
-- url     : https://prove2.me/submissions/ce7b3b4b-fa4d-4728-b678-9ab57057fb4e

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Theorems.hex_a4.hex_11.Thm_GlobalTheory_PhiValue_gs_const_inj
import Theorems.hex_41.hex_c5.Thm_GlobalTheory_PhiValue_exists_ratio_int
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PhiValue
open ReciprocityTheory.ChartRestriction.G.DVR.TWM ReciprocityTheory.ChartRestriction.G.DVR.TWO ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation ReciprocityTheory.ChartRestriction.G.DVR.QForm ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
  {F : Type} [Field F] [Algebra (FractionRing V) F]
  {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v) {X : Scheme.{0}} {L : LB X}
namespace GlobalTheory.PhiValue
theorem _root_.solution (hL : L.IsLB) {K K' : Type} [Fintype K] [Fintype K'] {φ : K → ((TO hϖ hv).left ⟶ X)}
    {ε : K → ℤ} {φ' : K' → ((TO hϖ hv).left ⟶ X)} {ε' : K' → ℤ} (t : LB.Gen (LB.LinComb L φ ε)) (ht : t.IsGen)
    (t' : LB.Gen (LB.LinComb L φ' ε')) (ht' : t'.IsGen) (hf : FormEq φ ε φ' ε') :
    ∃ c : F, v c = 0 ∧ ∀ (z : (TF (R := V) F).left) (J), Good L z J →
      (val t (ιS hϖ hv).left z J).val =
        gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) * (val t' (ιS hϖ hv).left z J).val := by
  obtain ⟨c, hc0, hc⟩ := exists_ratio_int hϖ hv hL t ht t' ht' hf
  obtain ⟨d, hd0, hd⟩ := exists_ratio_int hϖ hv hL t' ht' t ht (fun U _ h => (hf U h).symm)
  refine ⟨c, ?_, hc⟩
  obtain ⟨z⟩ : Nonempty (TF (R := V) F).left := inferInstanceAs (Nonempty (PrimeSpectrum F))
  choose I hI using fun χ : (TF (R := V) F).left ⟶ X => Geo.Tor.exists_chart hL (χ z)
  have e := hc z I hI
  rw [hd z I hI, ← _root_.mul_assoc, ← gs_mul _ z ⊤ trivial, ← map_mul] at e
  have e1 : c * d = 1 := gs_const_inj z ((Units.mul_left_inj _).1 (e.symm.trans (_root_.one_mul _).symm))
  have e2 : v c + v d = 0 := by rw [← AddValuation.map_mul, e1, AddValuation.map_one]
  exact le_antisymm (le_zero_of_add_eq_zero_nonneg e2 hd0) hc0
end GlobalTheory.PhiValue
