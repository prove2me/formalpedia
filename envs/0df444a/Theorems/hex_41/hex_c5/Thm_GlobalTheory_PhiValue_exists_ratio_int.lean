-- Prove2me | Theorems.hex_41.hex_c5.Thm_GlobalTheory_PhiValue_exists_ratio_int
-- name    : GlobalTheory.PhiValue.exists_ratio_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:07:18.602749+00:00
-- url     : https://prove2.me/theorems/41c5c960-2c63-4055-8a7b-ce636f243882
-- title:
--   Phi Value: exists ratio int
-- statement:
--   The Phi Value construction uses the exists ratio int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValueAtZeroOfSectionValue.lean#L290-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValueAtZeroOfSectionValue.lean#L290-L315

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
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

theorem GlobalTheory.PhiValue.exists_ratio_int (hL : L.IsLB) {K K' : Type} [Fintype K] [Fintype K'] {φ : K → ((TO hϖ hv).left ⟶ X)}
    {ε : K → ℤ} {φ' : K' → ((TO hϖ hv).left ⟶ X)} {ε' : K' → ℤ} (t : LB.Gen (LB.LinComb L φ ε)) (ht : t.IsGen)
    (t' : LB.Gen (LB.LinComb L φ' ε')) (ht' : t'.IsGen) (hf : FormEq φ ε φ' ε') :
    ∃ c : F, (0 : WithTop ℚ) ≤ v c ∧ ∀ (z : (TF (R := V) F).left) (J), Good L z J →
      (val t (ιS hϖ hv).left z J).val =
        gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) * (val t' (ιS hϖ hv).left z J).val := by sorry
