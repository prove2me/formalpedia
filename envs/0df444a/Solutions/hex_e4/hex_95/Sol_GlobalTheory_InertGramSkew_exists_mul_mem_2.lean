-- Prove2me | solution 2 for GlobalTheory.InertGramSkew.exists_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:55.336178+00:00
-- url     : https://prove2.me/submissions/bb171348-c044-4614-9bd4-8e36995d16ff

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceUnramifiedSkewSpace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e6.hex_58.Thm_GlobalTheory_InertSelfDual_mem_of_trace
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_97.hex_d6.Thm_GlobalTheory_WittLow_mem_dual
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.InertGramSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertGramSkew
theorem _root_.solution [Algebra.Unramified (𝓞 F) (𝓞 E)] (v : Pl F) (hv : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal)
    (e : E) (he : ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * e))) :
    ∃ d : 𝓞 F, d ∉ v.asIdeal ∧ algebraMap F E (algebraMap (𝓞 F) F d) * e ∈ (algebraMap (𝓞 E) E).range := by
  obtain ⟨d, hd, hdv⟩ := SetLike.not_le_iff_exists.mp hv
  refine ⟨d, hdv, GlobalTheory.InertSelfDual.mem_of_trace (F := F) _ fun a => ?_⟩
  have hco : ∀ c : 𝓞 F, ((algebraMap (𝓞 F) (𝓞 E) c : 𝓞 E) : E) = algebraMap F E (algebraMap (𝓞 F) F c) := by
    intro c
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) F E, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E]
  have hxd : Algebra.trace F E (e * (a : E)) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.mem_dual (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F))]
    intro b hb
    obtain ⟨b', rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb
    rw [Algebra.traceForm_apply]
    have e1 : Algebra.trace F E (e * (a : E)) * algebraMap (𝓞 F) F b' =
        Algebra.trace F E (((algebraMap (𝓞 F) (𝓞 E) b' * a : 𝓞 E) : E) * e) := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def]
      congr 1
      rw [show ((algebraMap (𝓞 F) (𝓞 E) b' * a : 𝓞 E) : E) = ((algebraMap (𝓞 F) (𝓞 E) b' : 𝓞 E) : E) * (a : E) from rfl, hco]
      ring
    rw [e1, Algebra.trace_trace]
    exact IsIntegrallyClosed.isIntegral_iff.mp (he _)
  have hmem : algebraMap (𝓞 F) F d * Algebra.trace F E (e * (a : E)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : algebraMap (𝓞 F) F d ∈ ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
      (FractionalIdeal.mem_coeIdeal _).2 ⟨d, hd, rfl⟩
    rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
    have h2 := FractionalIdeal.mul_mem_mul h1 hxd
    rwa [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F)))] at h2
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  refine ⟨y, ?_⟩
  rw [hy, mul_assoc, ← Algebra.smul_def (algebraMap (𝓞 F) F d) (e * (a : E)), map_smul, smul_eq_mul]
end GlobalTheory.InertGramSkew
