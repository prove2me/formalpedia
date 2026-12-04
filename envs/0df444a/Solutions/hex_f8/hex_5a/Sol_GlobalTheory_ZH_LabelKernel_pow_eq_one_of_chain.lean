-- Prove2me | solution 1 for GlobalTheory.ZH.LabelKernel.pow_eq_one_of_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:38:29.142523+00:00
-- url     : https://prove2.me/submissions/4708fadf-f460-4a4a-905c-a74162b54c31

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FurtherLawsOfLaws
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_79.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LabelMapKernelEqIntegralTorsion
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_f8.hex_16.Thm_GlobalTheory_FormalPoint_existsUnique_isPointOf_unit
import Theorems.hex_88.hex_59.Thm_GlobalTheory_FormalPoint_isPointOf_one
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e9.hex_9b.Thm_GlobalTheory_SplitTorus_val_zero
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_d9.hex_20.Thm_GlobalTheory_ZH_RatModel_val_zero
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LabelKernel
open GlobalTheory.TorsionIntegral
open GlobalTheory.FormalPoint GlobalTheory.TorusExt
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {I : Ideal V} {D : DegData V I}
  {A : PolAV (Sp (FractionRing V))} {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.ZH.LabelKernel
theorem _root_.solution (hG : GlobalFnsSt) [IsAdicComplete I V] {U : UnifPre I D A G}
    {gp h : GtPt D.toPre (𝟙_ (Over (Sp V)))} {x : 𝟙_ (Over (Sp V)) ⟶ G} (hx : IsPointOf U gp x) {k : ℕ}
    (hk : GtPt.IsNsmul k gp h) (h₀ : h.IsZero) : x ^ k = 1 := by
  obtain ⟨gs, hz, hs, rfl⟩ := hk
  have key : ∀ i : Fin (k + 1), IsPointOf U (gs i) (x ^ i.val) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [Fin.val_zero, pow_zero]
      exact isPointOf_one U hz
    | succ i ih =>
      rw [Fin.val_succ, pow_succ]
      exact ih.mul hG hx (hs i)
  exact (existsUnique_isPointOf_unit U _).unique (key (Fin.last k)) (isPointOf_one U h₀)
end GlobalTheory.ZH.LabelKernel
