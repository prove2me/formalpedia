-- Prove2me | solution 1 for GlobalTheory.SmoothConv.smoothInf_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:11:30.437152+00:00
-- url     : https://prove2.me/submissions/95a761ad-c5b5-41ea-b30e-3f604c01da59

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_9a.hex_96.Thm_GlobalTheory_SmoothConv_contDiff_param_integral
import Theorems.hex_2a.hex_d7.Thm_GlobalTheory_SmoothConv_uMat_inv
import Theorems.hex_20.hex_61.Thm_GlobalTheory_SmoothConv_isClosedEmbedding_emb
import Theorems.hex_f9.hex_5d.Thm_GlobalTheory_SmoothConv_exists_contDiff_extension
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable (I : AutInst)
namespace GlobalTheory.SmoothConv
theorem _root_.solution {a F : I.Ginf → ℂ} (ha : SmoothInf I a) (hc : HasCompactSupport a)
    (hF : LocallyIntegrable F (muInf I)) :
    SmoothInf I (fun y => ∫ g, F g * a (y⁻¹ * g) ∂(muInf I)) := by
  intro x
  have hemb := isClosedEmbedding_emb I
  obtain ⟨A, hA, hAa⟩ := exists_contDiff_extension I ha
  obtain ⟨N, hN, hxN⟩ := exists_compact_mem_nhds x
  have hK : IsCompact ((fun p : I.Ginf × I.Ginf => p.1 * p.2) '' (N ×ˢ tsupport a)) :=
    (hN.prod hc).image continuous_mul
  set K := (fun p : I.Ginf × I.Ginf => p.1 * p.2) '' (N ×ˢ tsupport a) with hKdef
  have hint : Integrable (K.indicator F) (muInf I) :=
    (integrable_indicator_iff hK.isClosed.measurableSet).2 (hF.integrableOn_isCompact hK)
  let m : (InfinitePlace I.F → Fin I.n → Fin I.n → ℂ) × (InfinitePlace I.F → Fin I.n → Fin I.n → ℂ) →
      InfinitePlace I.F → Fin I.n → Fin I.n → ℂ :=
    fun q v i j => (adj (I.ε v) (Matrix.of (q.1 v)) * Matrix.of (q.2 v)) i j
  have hm : ContDiff ℝ ∞ m := by
    refine contDiff_iff_contDiffAt.2 fun q => contDiffAt_pi.2 fun v => contDiffAt_pi.2 fun i =>
      contDiffAt_pi.2 fun j => ?_
    refine EntrySmoothAt.mul (EntrySmoothAt.adj _ fun k l => ?_) (fun k l => ?_) i j <;>
    · simp only [Matrix.of_apply]; fun_prop
  have hmg : ∀ y g, m (emb I y, emb I g) = emb I (y⁻¹ * g) := by
    intro y g
    funext v i j
    change (adj (I.ε v) (uMat (y v)) * uMat (g v)) i j = (uMat (y v)⁻¹ * uMat (g v)) i j
    rw [uMat_inv]
  have key := contDiff_param_integral (muInf I) hemb.measurableEmbedding hint (hK.image hemb.continuous)
    (fun g hg => Set.indicator_of_notMem (fun h => hg ⟨g, h, rfl⟩) _) (hA.comp hm)
  refine ⟨_, key.contDiffAt, ?_⟩
  filter_upwards [hxN] with y hy
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change F g * a (y⁻¹ * g) = K.indicator F g * A (m (emb I y, emb I g))
  rw [hmg, hAa]
  by_cases hg : g ∈ K
  · rw [Set.indicator_of_mem hg]
  · have : a (y⁻¹ * g) = 0 := by
      by_contra h
      exact hg ⟨(y, y⁻¹ * g), ⟨hy, subset_tsupport _ h⟩, mul_inv_cancel_left y g⟩
    simp [this]
end GlobalTheory.SmoothConv
