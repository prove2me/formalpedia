-- Prove2me | solution 1 for GlobalTheory.ZH.FibTorus.hasWt_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:36:49.22777+00:00
-- url     : https://prove2.me/submissions/b0e76fe3-1eef-4ea2-b9be-716c0f67156e

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan
import Definitions.hex_fd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionAbelianPartBundleStatement
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_30.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfWeightEq
import Definitions.hex_67.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAtStatement
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisUniqueMinAndSumsSeparated
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedCharts
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_ZH_FibTorus_ap_comp
import Theorems.hex_67.hex_09.Thm_GlobalTheory_ZH_FibTorus_eq_of_cover
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FibTorus
open GlobalTheory.ZJ
variable {k : Type} [Field k] (Φ : FibPre k)
namespace GlobalTheory.ZH.FibTorus
theorem _root_.solution {S : Scheme.{0}} {H : Over S} [GrpObj H] {X : Type} [AddCommGroup X]
    (i : splitTorus S X ⟶ H) {I : Type} (U : I → H.left.Opens) (hU : ⨆ l, U l = ⊤) {V : H.left.Opens}
    {u : Γ(H.left, V)} {χ : X}
    (h : ∀ (l : I) (Y : Over S) (t : Y ⟶ splitTorus S X) (g : Y ⟶ H) (h : ⊤ ≤ g.left ⁻¹ᵁ V)
      (h' : ⊤ ≤ ((t ≫ i) * g).left ⁻¹ᵁ V), ⊤ ≤ g.left ⁻¹ᵁ U l →
      (((t ≫ i) * g).left.appLE V ⊤ h').hom u =
        t.left.appTop.hom (charUnit S X χ).val * (g.left.appLE V ⊤ h).hom u) : HasWt i V u χ := by
  intro Y t g h₁ h₂
  refine eq_of_cover (fun l => g.left ⁻¹ᵁ U l)
    (by rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]) fun l => ?_
  let Y' : Over S := Over.mk ((g.left ⁻¹ᵁ U l).ι ≫ Y.hom)
  let j : Y' ⟶ Y := Over.homMk (g.left ⁻¹ᵁ U l).ι rfl
  have e : ((j ≫ t) ≫ i) * (j ≫ g) = j ≫ ((t ≫ i) * g) := by
    rw [Category.assoc, MonObj.comp_mul]
  have k₁ : ⊤ ≤ (j ≫ g).left ⁻¹ᵁ V := fun y _ => h₁ (x := j.left y) trivial
  have k₂ : ⊤ ≤ (((j ≫ t) ≫ i) * (j ≫ g)).left ⁻¹ᵁ V := by
    rw [e]
    exact fun y _ => h₂ (x := j.left y) trivial
  have := h l Y' (j ≫ t) (j ≫ g) k₁ k₂ (fun y _ => y.2)
  change j.left.appTop.hom _ = j.left.appTop.hom _
  rw [map_mul, ap_comp j.left _ _ (congrArg Over.Hom.left e) h₂ k₂, ap_comp j.left _ _ rfl h₁ k₁, this]
  congr 1
end GlobalTheory.ZH.FibTorus
