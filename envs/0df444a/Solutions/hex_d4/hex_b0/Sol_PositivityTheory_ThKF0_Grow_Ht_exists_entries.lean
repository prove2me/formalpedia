-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.exists_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:45.195163+00:00
-- url     : https://prove2.me/submissions/8a44774c-bbc7-4b8b-a93f-aa7443b67406

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_11.hex_58.Thm_PositivityTheory_ThKF0_Grow_Ht_norm_evH_le
import Theorems.hex_09.hex_97.Thm_PositivityTheory_ThKF0_Grow_Ht_exists_norm_repr_le
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_8e.hex_84.Thm_GlobalTheory_AdelicU_HeightProper_exists_norm_repr_le
import Theorems.hex_9b.hex_13.Thm_GlobalTheory_AdelicU_HeightProper_nnnorm_repr_le_absFin
import Theorems.hex_9d.hex_45.Thm_GlobalTheory_AdelicU_HeightProper_norm_entry_le_opNorm
import Theorems.hex_38.hex_80.Thm_GlobalTheory_AdelicU_HeightProper_repr_map
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_AdelicU_absFin_le_normFin
import Theorems.hex_5f.hex_75.Thm_GlobalTheory_AdelicU_finite_mulSupport_htFin
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_AdelicU_le_htOf
import Theorems.hex_09.hex_40.Thm_GlobalTheory_AdelicU_normInf_le_iff
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_AdelicU_one_le_htOf
import Theorems.hex_93.hex_09.Thm_GlobalTheory_LatticeLocalGlobal_repr_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_26.hex_ad.Thm_GlobalTheory_SmoothForms_denom_global


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (F E)
namespace PositivityTheory.ThKF0.Grow.Ht
theorem _root_.solution : ∃ (ι : Type) (_ : Fintype ι) (β : Module.Basis ι (AF F) (AE F E)) (C : ℝ), 0 ≤ C ∧
    ∀ (n : ℕ) (g : GL (Fin n) (AE F E)), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ heightGL F g ∧
      ∀ i j k, Sz m (C * heightGL F g) (β.repr (g.1 i j) k) := by
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (𝓞 F) F E
  have hb' : ∀ i, IsIntegral ℤ (b i) := fun i => isIntegral_trans _ (hb i)
  choose B hB0 hB using fun (p : s × InfinitePlace F) => exists_norm_repr_le b p.2 p.1
  refine ⟨s, inferInstance, Algebra.TensorProduct.basis (AF F) b.traceDual, ∑ p, B p,
    Finset.sum_nonneg fun p _ => hB0 p, fun n g => ?_⟩
  obtain ⟨d, hd, hdc, hv⟩ := GlobalTheory.SmoothForms.denom_global (fun v => htFin F v (Formalism.UG.bc (compFin F E v) g))
    (fun v => one_le_htOf _ _) (finite_mulSupport_htFin F g)
  refine ⟨d, hd, ?_, fun i j k => ⟨norm_evH_le (mul_nonneg (Finset.sum_nonneg fun p _ => hB0 p) (NNReal.coe_nonneg _))
    fun w => ?_, fun v => ?_⟩⟩
  · exact_mod_cast hdc.trans (le_mul_of_one_le_left' (Finset.one_le_prod' fun _ _ => one_le_htOf _ _))
  · refine (congrArg norm (HeightProper.repr_map b.traceDual (evInf F w) (g.1 i j) k)).symm.trans_le
      ((hB (k, w) (heightGL F g) _ fun τ => ?_).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun p _ => hB0 p) (Finset.mem_univ _)) (NNReal.coe_nonneg _)))
    have h := ((normInf_le_iff F w).1 (le_htOf _ _) τ).trans (GlobalTheory.Grow.htInf_le_heightGL F g w)
    exact (HeightProper.norm_entry_le_opNorm _ i j).trans (NNReal.coe_le_coe.2 h)
  · rw [map_mul, map_natCast]
    refine Valued.toNormedField.norm_le_one_iff.1 (hv v _ ?_)
    refine (congrArg nnnorm (HeightProper.repr_map b.traceDual (evFin F v) (g.1 i j) k)).symm.trans_le
      ((HeightProper.nnnorm_repr_le_absFin b hb' v _ k).trans ?_)
    exact (absFin_le_normFin F v (Formalism.UG.bc (compFin F E v) g).1 i j).trans (le_htOf _ _)
end PositivityTheory.ThKF0.Grow.Ht
