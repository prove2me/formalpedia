-- Prove2me | solution 2 for GlobalTheory.ZH.GoodOut.genVal_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:41:58.564546+00:00
-- url     : https://prove2.me/submissions/63ec3a0c-f19a-4566-88a6-daed711e9f24

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreOfAffine
import Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValFGeneric
import Definitions.hex_b9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBases
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjSpaceMapOfLocalSectionsNoCommonZero
import Definitions.hex_33.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionProjSpaceOfSections
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
import Definitions.hex_a1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureZmodPowEqTopOfMeetsTorsionCosets
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionOfBaseProductSection
import Definitions.hex_f0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMemNonzeroLocusFibreOfSecBasis
import Definitions.hex_db.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateOfSection
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalThetaSectionFibreNonzero
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_0b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedOverring
import Theorems.hex_f6.hex_c5.Thm_GlobalTheory_ZH_GoodOut_valR_comb
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_ZH_GoodOut_valR_tr
import Theorems.hex_87.hex_ec.Thm_GlobalTheory_ZH_GoodOut_le_chart_iff
import Theorems.hex_ed.hex_ab.Thm_GlobalTheory_ZH_GoodOut_valR_pow_g
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_a1.hex_6a.Thm_GlobalTheory_Specialise_valR_compat
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_TuplePoint_valR_linComb_g
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GoodOut
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable (ρ : S.Real) (c : CubicalStr ρ.P.A ⟨ρ.P.L, ρ.rig, ρ.P.isLB, ρ.rig_gen⟩)
open PreModel
namespace GlobalTheory.ZH.GoodOut
theorem _root_.solution (k : ℤ) {I : Type} [Fintype I] (t : I → LB.Sec (LPow ρ.P.A ρ.P.L k (baseOver (Sp S.R))))
    (W : (affModel S).Z.Opens) (f : I → Γ((affModel S).Z, W)) (a : I → Ω)
    (h : (W : Set (affModel S).Z).Nonempty → ∀ i, valF (affModel S).pt W (f i) = a i) :
    GenVal ρ (affModel S) ⊤ (pre ρ c).u₀ (pre ρ c).G (pre ρ c).φ (pre ρ c).L.L (pre ρ c).w k t a _
      (comb (Z := Sp S.R) ρ.P.A.hom (fun i => tr ρ.P (t i)) W f) := by
  intro K _ β g r jP jL h₁ h₂ hP hL hV
  let x : Sp K ⟶ ρ.P.A.left := g ≫ pullback.fst ρ.P.A.hom (⊤ : (Sp S.R).Opens).ι
  have hr : r = x ≫ sect ρ.P := by
    rw [← cancel_mono (snd (baseOver (Sp S.R)) ρ.P.A).left, Category.assoc, sect_snd, Category.comp_id]
    exact h₂
  have hx : x ≫ ρ.P.A.hom = spMap β ≫ (affModel S).pt :=
    ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) pullback.condition)).trans h₁
  have hW : ⊤ ≤ (x ≫ ρ.P.A.hom) ⁻¹ᵁ W := fun y _ => hV ⟨y, rfl⟩
  have hne : (W : Set (affModel S).Z).Nonempty := ⟨_, hW (x := IsLocalRing.closedPoint K) trivial⟩
  have cP : ⊤ ≤ x ⁻¹ᵁ (LB.LinComb ρ.P.L (K := Fin 1) (fun _ => 𝟙 ρ.P.A.left) (fun _ => k)).U (fun _ => jP) :=
    fun y _ => Set.mem_iInter.2 fun _ => hP ⟨y, rfl⟩
  have cL : ⊤ ≤ x ⁻¹ᵁ (LB.LinComb ρ.P.L (K := Fin 1) (fun _ => 𝟙 ρ.P.A.left) (fun _ => k)).U (fun _ => jL) :=
    fun y _ => Set.mem_iInter.2 fun _ => hL ⟨y, rfl⟩
  have dP := (le_chart_iff ρ.P k x _).1 cP
  have dL := (le_chart_iff ρ.P k x _).1 cL
  have hw : valF g _ ((pre ρ c).w.s (fun _ => jP, fun _ => jL)).val = valR x _ (ρ.P.L.g jP jL).val :=
    (TuplePoint.valR_linComb_g g ρ.P.L _ 1 (fun _ => jP) (fun _ => jL) fun z _ =>
      ⟨Set.mem_iInter.2 fun _ => hP ⟨z, rfl⟩, Set.mem_iInter.2 fun _ => hL ⟨z, rfl⟩⟩).trans (zpow_one _)
  refine Eq.trans ?_ (congrArg₂ (fun u v => u ^ k * v) hw
    (valR_comb (Z := Sp S.R) ρ.P.A.hom (fun i => tr ρ.P (t i)) W f x _ hW cL)).symm
  rw [Finset.mul_sum, hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, valR_tr ρ.P _ x _ cL, hx]
  refine congrArg₂ (· * ·) ((congrArg β (h hne i).symm).trans
    (valR_spMap_comp β _ W ((affModel S).top_le_preimage_pt hne) _).symm) ?_
  refine (Specialise.valR_compat (t i) _ dP dL).trans (congrArg (· * _) ?_)
  refine (valR_pow_g _ ρ.P.L _ k jP jL fun y hy => ⟨dP hy, dL hy⟩).trans ?_
  rw [Category.assoc, sect_snd, Category.comp_id]
end GlobalTheory.ZH.GoodOut
