-- Prove2me | solution 1 for GlobalTheory.OneBasis.UnifLoc.valAt_cmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:25:48.355795+00:00
-- url     : https://prove2.me/submissions/c53db2bb-f1fa-46f5-aa17-b6e16ecbcb9c

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_39.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FromGtOfMemUnitGrp
import Definitions.hex_3f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralFamilyValuesTorsionTorusExtensionStatement
import Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionTorsionMemUnitThetaConstantGroupStatement
import Definitions.hex_14.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointUnitValuePrimitiveIntegralFamiStatement
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCosetStatement
import Definitions.hex_4b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationNonnegIffSpanMultiplicationTranslatesStatement
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_cb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTableLatticeIntegralFamilies
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.UnifLoc
variable {R : Type} [CommRing R] [IsDomain R] {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
namespace GlobalTheory.OneBasis.UnifLoc
theorem _root_.solution {n : ℕ} {τ : Fin n → SecA A F k} {a l : Fin n → F} {t : SecA A F k} (h : Cmb τ a t)
    {x : TFK (R := R) F ⟶ A.A} {e} (hl : ∀ j, ValAt (τ j) x e (l j)) : ValAt t x e (a ⬝ᵥ l) := by
  intro z J hJ
  have hz := hJ.mem (fun _ : Fin 1 => (snd (TFK (R := R) F) A.A).left) (ptSecT A.A x).left
  let W := LB.wchart A.L (fun _ : Fin 1 => (snd (TFK (R := R) F) A.A).left)
    (fun _ => J ((ptSecT A.A x).left ≫ (snd (TFK (R := R) F) A.A).left))
  let g : Γ((TFK (R := R) F ⊗ A.A).left, W) →+* (TFK (R := R) F).left.presheaf.stalk z :=
    ((TFK (R := R) F).left.presheaf.germ ((ptSecT A.A x).left ⁻¹ᵁ W) z hz).hom.comp ((ptSecT A.A x).left.app W).hom
  have hg : ∀ s : SecA A F k, sA s (ptSecT A.A x).left z J = g (s.f _) := fun s => gs_eq _ _ _ hz _
  let c : F →+* (TFK (R := R) F).left.presheaf.stalk z := g.comp (cHom _)
  have hc : ∀ a, @id ((TFK (R := R) F).left.presheaf.stalk z) (cst (R := R) F z a) = c a := fun a => by
    have e : (ptSecT A.A x).left ≫ (fst (TFK (R := R) F) A.A).left = 𝟙 _ := by
      rw [← Over.comp_left, ptSecT, lift_fst]; rfl
    have h1 := (gs_res (ptSecT A.A x).left z le_top hz _).trans
      (gs_pull (ptSecT A.A x).left (fst (TFK (R := R) F) A.A).left z ⊤ trivial
        ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom a))
    rw [e, gs_eq _ _ _ hz] at h1
    exact h1.symm
  refine (hg t).trans ((congrArg g (h _)).trans ((map_sum g _ _).trans ?_))
  rw [hc, dotProduct, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => (map_mul g _ _).trans ?_
  have e := (hg (τ i)).symm.trans (hl i z J hJ)
  rw [hc] at e
  rw [map_mul, _root_.mul_assoc, ← e]
  rfl
end GlobalTheory.OneBasis.UnifLoc
