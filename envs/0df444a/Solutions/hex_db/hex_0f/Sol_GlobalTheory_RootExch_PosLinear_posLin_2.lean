-- Prove2me | solution 2 for GlobalTheory.RootExch.PosLinear.posLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:23:12.617015+00:00
-- url     : https://prove2.me/submissions/7109a994-6166-4915-bfb3-210ec3bf81fd

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_d7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffRational
import Definitions.hex_89.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActEEqOfConjRelated
import Definitions.hex_b6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffIntegrableContinuous
import Definitions.hex_91.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMap
import Definitions.hex_b1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBesselExchangeGroupIffRootExchange
import Definitions.hex_e9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRootExchangeMirrorIdentityStatement
import Definitions.hex_21.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnnihilatorSubsetCompact
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_ae.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBesselPeriodSesquilinear
import Theorems.hex_c8.hex_ae.Thm_GlobalTheory_RootExch_PosLinear_moveL_smul
import Theorems.hex_94.hex_17.Thm_GlobalTheory_RootExch_PosLinear_moveL_add
import Theorems.hex_46.hex_10.Thm_P2M_GlobalTheory_RootExch_PosLinear_period_eq__e15e7521a569
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_RootExch_PosLinear_lvl_perF
import Theorems.hex_45.hex_0a.Thm_GlobalTheory_RootExch_PosLinear_eqv_perF
import Theorems.hex_25.hex_ff.Thm_GlobalTheory_RootExch_PosLinear_exchangeFinite
import Theorems.hex_e0.hex_7e.Thm_GlobalTheory_RootExch_PosLinear_isAutFun_star
import Theorems.hex_b2.hex_ed.Thm_GlobalTheory_RootExch_PosLinear_perF_indep
import Theorems.hex_28.hex_21.Thm_GlobalTheory_RootExch_PosLinear_perF_smul_left
import Theorems.hex_4d.hex_17.Thm_GlobalTheory_RootExch_PosLinear_perF_smul_right
import Theorems.hex_cc.hex_59.Thm_GlobalTheory_RootExch_PosLinear_perF_add_left
import Theorems.hex_c3.hex_02.Thm_GlobalTheory_RootExch_PosLinear_perF_add_right
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_BesselConvDefinite_convergesDef
import Theorems.hex_37.hex_97.Thm_GlobalTheory_Mem_AutSpace_mem_AFs_iff
import Theorems.hex_f9.hex_93.Thm_GlobalTheory_Mem_Th_CuspS_le
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.RootExch.PosLinear
theorem _root_.solution : ∀ D : D7, PosLin D := by
  intro D
  refine ⟨GlobalTheory.BesselConvDefinite.convergesDef D, exchangeFinite D, fun θ hθ ψ hψ A B ι P hA hd => ?_⟩
  by_cases hex : ∃ μ 𝓕 ν 𝓝, ∃ s : GA D A → GA D B, IsVolPair D A μ 𝓕 ∧ P.bes.IsUnitPair ν 𝓝 ∧ ∀ h, EmbRel B A ι (s h) h
  swap
  · exact ⟨0, fun μ 𝓕 hμ ν 𝓝 hν s hs => absurd ⟨μ, 𝓕, ν, 𝓝, s, hμ, hν, hs⟩ hex⟩
  obtain ⟨μ, 𝓕, ν, 𝓝, s, hμ, hν, hs⟩ := hex
  have a1 : ∀ φ : AFs θ A, IsAutFun A fun g => star (φ.1 g) := fun φ =>
    isAutFun_star ((GlobalTheory.Mem.AutSpace.mem_AFs_iff D θ hθ A φ.1).1 φ.2).toIsAutFun
  have a2 : ∀ F : CuspS θ B, IsAutFun B F.1 := fun F =>
    ((GlobalTheory.Mem.AutSpace.mem_AFs_iff D θ hθ B F.1).1 (CuspS_le θ B F.2)).toIsAutFun
  have cv : ∀ (φ : AFs θ A) (F : CuspS θ B), P.bes.Converges ψ μ 𝓕 ν 𝓝 s (fun g => star (φ.1 g)) F.1 := fun φ F =>
    GlobalTheory.BesselConvDefinite.convergesDef D A B ι P.bes ψ hψ.1 hA hd μ 𝓕 hμ ν 𝓝 hν s hs _ _ (a1 φ) (a2 F)
  have ad : ∀ φ φ' (F F' : CuspS θ B), moveL P (List.finRange P.n)
      (perF P.bes ψ μ 𝓕 ν 𝓝 s φ F.1 + perF P.bes ψ μ 𝓕 ν 𝓝 s φ' F'.1) =
      moveL P (List.finRange P.n) (perF P.bes ψ μ 𝓕 ν 𝓝 s φ F.1) +
        moveL P (List.finRange P.n) (perF P.bes ψ μ 𝓕 ν 𝓝 s φ' F'.1) := fun φ φ' F F' =>
    moveL_add P hψ (lvl_perF _ _ _ _ _ _ _ _ (a2 F)) (eqv_perF _ hψ μ 𝓕 hν hs φ (a2 F))
      (lvl_perF _ _ _ _ _ _ _ _ (a2 F')) (eqv_perF _ hψ μ 𝓕 hν hs φ' (a2 F')) _ (List.nodup_finRange _)
  refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun (φ : AFs θ A) (F : CuspS θ B) =>
      moveL P (List.finRange P.n) (perF P.bes ψ μ 𝓕 ν 𝓝 s (fun g => star (φ.1 g)) F.1) 1)
    (fun φ φ' F => ?_) (fun c φ F => ?_) (fun φ F F' => ?_) (fun c φ F => ?_),
    fun μ' 𝓕' hμ' ν' 𝓝' hν' s' hs' φ F => ?_⟩
  · have e : (fun g => star ((φ + φ').1 g)) = (fun g => star (φ.1 g)) + fun g => star (φ'.1 g) :=
      funext fun g => star_add _ _
    rw [e, perF_add_left _ (cv φ F) (cv φ' F), ad]
    rfl
  · have e : (fun g => star ((c • φ).1 g)) = starRingEnd ℂ c • fun g => star (φ.1 g) :=
      funext fun g => star_mul' _ _
    rw [e, perF_smul_left, moveL_smul]
    rfl
  · rw [Submodule.coe_add, perF_add_right _ hψ.1 hν (a2 F) (a2 F') (cv φ F) (cv φ F'), ad]
    rfl
  · rw [Submodule.coe_smul, perF_smul_right, moveL_smul]
    rfl
  · rw [period_eq', perF_indep P.bes hψ hA hμ hμ' hν hν' hs hs' (a1 φ) (a2 F)]
    rfl
end GlobalTheory.RootExch.PosLinear
