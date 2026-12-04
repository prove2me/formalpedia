-- Prove2me | solution 1 for GlobalTheory.GenericRatSec.gen_mem_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:27:02.109917+00:00
-- url     : https://prove2.me/submissions/54854312-fc7a-4d2d-8844-a13eb9fb8923

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_fd.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobalFunctionsDvrOpen
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecUnitGenericFibre
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_84.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullU_res
import Theorems.hex_1a.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_DVR_res_pullU_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_pullU_res
import Theorems.hex_96.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_pullU_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericRatSec
open ReciprocityTheory.ChartRestriction.G.DVR (res_res' pullU_res res_pullU_eq)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.GenericRatSec
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {Z : Scheme.{0}} [IsIntegral Z]
    (f : Z ⟶ Spec (.of O)) [Flat f] : genericPoint Z ∈ Z.basicOpen (unifOn f ϖ) := by
  set x := genericPoint Z
  set r' := (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom ϖ with hr'def
  have hr' : r' ≠ 0 := by
    intro h0
    apply hϖ.ne_zero
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom h0
    rwa [hr'def, Iso.inv_hom_id_apply, map_zero] at this
  set g := (Spec (.of O)).presheaf.germ ⊤ (f.base x) trivial r' with hgdef
  have hg : g ≠ 0 := fun h0 =>
    hr' (germ_injective_of_isIntegral (Spec (.of O)) (U := ⊤) (f.base x) trivial
      (h0.trans (map_zero _).symm))
  letI := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat _ (Z.presheaf.stalk x) := Flat.stalkMap f x
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Z.presheaf.stalk x)
    (mem_nonZeroDivisors_of_ne_zero hg)
  rw [Scheme.mem_basicOpen_top]
  have h1 : (f.stalkMap x).hom g = Z.presheaf.germ ⊤ x trivial (unifOn f ϖ) :=
    Scheme.Hom.germ_stalkMap_apply f ⊤ x trivial r'
  rw [← h1]
  refine (isUnit_iff_ne_zero (G₀ := Z.functionField)).2 (fun h0 => ?_)
  have e : g • (1 : Z.presheaf.stalk x) = g • 0 := by
    rw [smul_zero, Algebra.smul_def, mul_one]; exact h0
  exact one_ne_zero (α := Z.functionField) (hreg e)
end GlobalTheory.GenericRatSec
