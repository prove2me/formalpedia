-- Prove2me | solution 1 for GlobalTheory.XiArchDecay.size_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:38:50.389702+00:00
-- url     : https://prove2.me/submissions/d6be7c73-3a05-4936-b0a6-4cade7b26985

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedFold
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsAdaptedPlaneEigenMap
import Theorems.hex_db.hex_5d.Thm_GlobalTheory_XiArchDecay_place_le_norm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XiArchDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.XiArchDecay
theorem _root_.solution {n m : ℕ} (b : Module.Basis (Fin m) F E) : ∃ c : ℝ, 1 ≤ c ∧ ∀ ξ : Fin n → E,
    1 + ∑ i, ∑ w : InfinitePlace E, w (ξ i) ≤
      c * (1 + ‖fun p : Fin n × Fin m => mixedEmbedding F (b.repr (ξ p.1) p.2)‖) := by
  set A : ℝ := ∑ _i : Fin n, ∑ w : InfinitePlace E, ∑ k, w (b k) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨1 + A, by linarith, fun ξ => ?_⟩
  set R := ‖fun p : Fin n × Fin m => mixedEmbedding F (b.repr (ξ p.1) p.2)‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  have h : ∑ i, ∑ w : InfinitePlace E, w (ξ i) ≤ A * R := by
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Finset.sum_mul]
    conv_lhs => rw [← b.sum_repr (ξ i)]
    refine (w.1.sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Algebra.smul_def, map_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
    exact (place_le_norm (w.comap (algebraMap F E)) _).trans
      (norm_le_pi_norm (fun p : Fin n × Fin m => mixedEmbedding F (b.repr (ξ p.1) p.2)) (i, k))
  nlinarith
end GlobalTheory.XiArchDecay
