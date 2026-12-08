-- Prove2me | solution 1 for GlobalTheory.LocMod.LevBack.exists_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:32:59.244514+00:00
-- url     : https://prove2.me/submissions/ae8f555e-f66b-4742-bca6-da5142abd081

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_79.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffSymmetricPositionEntryPattern
import Definitions.hex_0a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIterated
import Definitions.hex_58.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualFrameConjIntegralSmulOfIntegral
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ba.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinnedLocalGroupsHaveLevel
import Theorems.hex_81.hex_07.Thm_GlobalTheory_LocMod_LevBack_exists_int_ring
import Theorems.hex_dd.hex_cc.Thm_GlobalTheory_LocMod_LevBack_conj_conj
import Theorems.hex_eb.hex_3b.Thm_GlobalTheory_LocMod_LevBack_conj_back
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_2e.hex_5d.Thm_GlobalTheory_AdelicLatMove_finEmb_mul
import Theorems.hex_dd.hex_96.Thm_GlobalTheory_AdelicLatMove_toEAf_cA
import Theorems.hex_c3.hex_b6.Thm_GlobalTheory_ConjIntegral_conj_smul_isIntM
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_LevSplit_sigR_int
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.LevBack
open GlobalTheory.FinPl (SplitPt)
open Formalism.L2.NTheta (IsIdemAt)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (framePos)
open GlobalTheory.SymBridge (IsOrd zPos)
open GlobalTheory.AdelicLatMove (finEmb finEmb_mul)
open Formalism.L2.DIV (blockTri blkOf blk2 upperLeftBlock resS oToS idS kP frGL St redFn)
variable {D : D7}
namespace GlobalTheory.LocMod.LevBack
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (q : SplitPt D k)
    (π : EAf D →+* k) (h2 : ∀ z, toEAf D q.e * z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E ↔ π z ∈ 𝒪[k])
    (V : HSp D) {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {β : GL (Fin V.rank) (EAf D)} (hΛ : IsSelfDualC V Λ)
    (hβ : Formalism.L2.DIV.IsFrame β Λ) {t x : GA D V} (hx : SuppAt q.e V x)
    (hK : GeneralLinearGroup.map π (β⁻¹ * Lev.finE V (t⁻¹ * x * t) * β) ∈ KO k _) :
    ∃ Y : GL (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E), frGL β Y = Lev.finE V (t⁻¹ * x * t) ∧
      (∀ i j, (Y.val i j : EAf D) = (β⁻¹ * Lev.finE V (t⁻¹ * x * t) * β).val i j) ∧
      ∀ i j, toEAf D (q.e + cA D q.e) * ((Y.val i j : EAf D) - (1 : Matrix _ _ (EAf D)) i j) =
        (Y.val i j : EAf D) - (1 : Matrix _ _ (EAf D)) i j := by
  rw [mem_KO, ← MonoidHom.map_inv] at hK
  have a1 : IsIntM (toEAf D q.e • (β⁻¹ * Lev.finE V (t⁻¹ * x * t) * β).val) := fun i j => (h2 _).2 (hK.1 i j)
  have a2 : IsIntM (toEAf D q.e • ((β⁻¹ * Lev.finE V (t⁻¹ * x * t) * β)⁻¹).val) := fun i j => (h2 _).2 (hK.2 i j)
  obtain ⟨a3, a4⟩ := GlobalTheory.ConjIntegral.conj_smul_isIntM V Λ β hΛ hβ _ (GlobalTheory.LevSplit.finE_mem_UA V _) _ rfl q.e a1 a2
  have hf : toEAf D q.e ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
    have := (h2 1).2 (by rw [RingHom.map_one]; exact one_mem _)
    rwa [mul_one] at this
  have hf' : toEAf D (cA D q.e) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
    rw [GlobalTheory.AdelicLatMove.toEAf_cA]
    exact GlobalTheory.LevSplit.sigR_int hf
  have b0 : ∀ i j, (toEAf D q.e + toEAf D (cA D q.e)) * ((Lev.finE V x).val - 1) i j = ((Lev.finE V x).val - 1) i j := by
    have e : (Lev.finE V x).val - 1 = (mt V x - 1).map (toEAf D) := by
      rw [Matrix.map_sub _ (toEAf D).map_sub, Matrix.map_one _ (toEAf D).map_zero (toEAf D).map_one]
      rfl
    intro i j
    rw [e, ← RingHom.map_add]
    exact ((toEAf D).map_mul _ _).symm.trans (congrArg (toEAf D) (hx i j))
  obtain ⟨Y, hY, hY1⟩ := exists_int_ring _ hf hf' (Lev.finE V t * β) (Lev.finE V x) _ (by
    rw [MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_inv, conj_conj]) b0 a1 a2 a3 a4
  refine ⟨Y, ?_, fun i j => congrArg (fun g : GL (Fin V.rank) (EAf D) => g.val i j) hY, fun i j => ?_⟩
  · exact (congrArg (fun g => β * g * β⁻¹) hY).trans (conj_back _ _)
  · rw [RingHom.map_add]
    exact hY1 i j
end GlobalTheory.LocMod.LevBack
