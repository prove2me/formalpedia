-- Prove2me | solution 1 for GlobalTheory.DefTransfer.Glob.exists_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:40:33.632148+00:00
-- url     : https://prove2.me/submissions/2dc65cb6-04e4-49d3-ba66-3c79eb7f14c7

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_QuotientMeasureEqChosenProbability
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_ab.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDefiniteUnitaryAdelicUnitaryGroup
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_DefTransfer_Glob_conj_mem_iff
import Theorems.hex_3f.hex_06.Thm_GlobalTheory_DefTransfer_Glob_exists_equiv
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_DefTransfer_Glob_exists_ring
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_DefTransfer_Glob_conj_eq_one_iff
import Theorems.hex_8b.hex_3c.Thm_GlobalTheory_DefTransfer_Glob_bc_eq_one_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_2e.hex_76.Thm_Formalism_L2_Pj_DatLin_conj_mem_iff
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv
import Theorems.hex_1d.hex_15.Thm_GlobalTheory_UnitaryBC_conjAd_algebraMap
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefTransfer GlobalTheory.DefTransfer.Glob
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
local notation "F₀" => maximalRealSubfield E
local notation "σ₀" => (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E)
namespace GlobalTheory.DefTransfer.Glob
theorem _root_.solution (J : Matrix (Fin n) (Fin n) E) (M : GL (Fin n) E) (hM : cT (σ₀ : E →+* E) M.val * J * M.val = 1) :
    ∃ j : UA E n ≃ₜ* HA (AF F₀) σ₀ J,
      (∀ x, x ∈ ratU E n ↔ j x ∈ HFinIn (AF F₀) σ₀ J) ∧
      (∀ x, x ∈ finU E n ↔
        bc (Algebra.TensorProduct.map (fstA F₀) (AlgHom.id F₀ E)).toRingHom (HA.mat (AF F₀) σ₀ J (j x)) = 1) ∧
      (∀ x, x ∈ infU E n ↔
        bc (Algebra.TensorProduct.map (sndA F₀) (AlgHom.id F₀ E)).toRingHom (HA.mat (AF F₀) σ₀ J (j x)) = 1) ∧
      (∀ τ θ, IsInfEmb τ θ → ∀ x, infMat σ₀ J θ (j x) =
        (bc τ M).val * (cEmb τ x : Matrix (Fin n) (Fin n) ℂ) * (bc τ M).val⁻¹) ∧
      ∀ x, finMat σ₀ J (j x) =
        M.val.map (Algebra.TensorProduct.includeRight : E →ₐ[F₀] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F₀ ⊗[F₀] E) *
        ((x : GL (Fin n) (Ad E)) : Matrix (Fin n) (Fin n) (Ad E)).map
          (fun a => (GlobalTheory.LFun.finAdEquiv F₀ E).symm (pFin E a)) *
        M.val⁻¹.map (Algebra.TensorProduct.includeRight : E →ₐ[F₀] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F₀ ⊗[F₀] E) := by
  obtain ⟨ψ, Θ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_ring E
  have : IsModuleTopology (AF F₀) (AF F₀ ⊗[F₀] E) := ⟨rfl⟩
  have : IsTopologicalRing (AF F₀ ⊗[F₀] E) := IsModuleTopology.isTopologicalRing (AF F₀) _
  have hN : cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F₀) σ₀) (bc (inclR (AF F₀)) M).val * JR (AF F₀) J *
      (bc (inclR (F := F₀) (AF F₀)) M).val = 1 := by
    have := congrArg (inclR (F := F₀) (AF F₀)).mapMatrix hM
    rw [map_mul, map_mul, map_one] at this
    exact this
  obtain ⟨j, hj⟩ := exists_equiv ψ h1 h2 (conjAd E) _ h4 _ _ hN
  let qi := (Algebra.TensorProduct.map (fstA F₀) (AlgHom.id F₀ E)).toRingHom
  let qf := (Algebra.TensorProduct.map (sndA F₀) (AlgHom.id F₀ E)).toRingHom
  have ei : ∀ x : UA E n, bc qi (bc ψ.toRingHom x.1) = bc Θ.symm.toRingHom (cInf x) := fun x =>
    Units.ext (Matrix.ext fun a b => h6 _)
  have ef : ∀ x : UA E n, bc qf (bc ψ.toRingHom x.1) =
      bc (GlobalTheory.LFun.finAdEquiv F₀ E).symm.toRingHom (Matrix.GeneralLinearGroup.map (pFin E) x.1) := fun x =>
    Units.ext (Matrix.ext fun a b => h5 _)
  have er : ∀ γ : GL (Fin n) E, bc ψ.toRingHom (ratGL E n γ) = bc (inclR (AF F₀)) γ := fun γ =>
    Units.ext (Matrix.ext fun a b => h3 _)
  refine ⟨j, fun x => ⟨?_, ?_⟩, fun x => ?_, fun x => ?_, fun τ θ hθ x => ?_, fun x => ?_⟩
  · rintro ⟨γ, hγ⟩
    refine ⟨M * γ * M⁻¹, (conj_mem_iff _ J M hM γ).2 ?_, ?_⟩
    · have hx : cT (conjAd E) (ratGL E n γ).val * 1 * (ratGL E n γ).val = 1 := hγ ▸ x.2
      change cT (σ₀ : E →+* E) γ.val * 1 * γ.val = 1
      have hinj : Function.Injective (algebraMap E (Ad E)) := AdeleRing.algebraMap_injective (𝓞 E) E
      refine Matrix.map_injective hinj ?_
      change (algebraMap E (Ad E)).mapMatrix _ = (algebraMap E (Ad E)).mapMatrix _
      rw [map_mul, map_mul, map_one]
      refine Eq.trans ?_ hx
      congr 2
      ext a b
      exact (conjAd_algebraMap _).symm
    · refine Eq.trans ?_ (hj x).symm
      have hγ' : ratGL E n γ = x.1 := hγ
      rw [map_mul, map_mul, map_inv, ← hγ', er]
  · rintro ⟨γ, -, hγ⟩
    refine ⟨M⁻¹ * γ * M, ?_⟩
    have h := hγ.trans (hj x)
    change _ = x.1
    rw [← mul_inv_eq_one, ← bc_eq_one_iff ψ, map_mul, er, map_mul, map_mul, h, map_inv, map_inv]
    group
  · change cInf x = 1 ↔ bc qi (j x).1 = 1
    rw [hj, map_mul, map_mul, map_inv, conj_eq_one_iff, ei, bc_eq_one_iff]
  · change Matrix.GeneralLinearGroup.map (pFin E) x.1 = 1 ↔ bc qf (j x).1 = 1
    rw [hj, map_mul, map_mul, map_inv, conj_eq_one_iff, ef, bc_eq_one_iff]
  · change (bc θ (bc qi (j x).1)).val = _
    have e1 : bc θ (bc qi (bc (inclR (AF F₀)) M)) = bc τ M := Units.ext (Matrix.ext fun a b => hθ.1 _)
    have e2 : bc θ (bc Θ.symm.toRingHom (cInf x)) = cEmb τ x := Units.ext (Matrix.ext fun a b =>
      (h7 τ θ hθ _).trans (congrArg (coord τ) (Θ.apply_symm_apply _)))
    rw [hj, map_mul (bc qi), map_mul (bc qi), map_inv, ei, map_mul, map_mul, map_inv, e1, e2, Units.val_mul, Units.val_mul,
      Matrix.coe_units_inv]
  · change (bc qf (j x).1).val = _
    rw [hj, ← map_inv, map_mul, map_mul, ef, Units.val_mul, Units.val_mul, ← Matrix.coe_units_inv]
    rfl
end GlobalTheory.DefTransfer.Glob
