-- Prove2me | solution 1 for GlobalTheory.Amp.EntryLaw.measure_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:02.263902+00:00
-- url     : https://prove2.me/submissions/85dcc86a-a730-4366-9b05-4f293de659c2

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEq
import Definitions.hex_52.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarUnitaryLastDiagonalEntryLaw
import Theorems.hex_d5.hex_25.Thm_P2M_GlobalTheory_Amp_EntryLaw_sq_nonneg__e54ac19afaf8
import Theorems.hex_a9.hex_d1.Thm_GlobalTheory_Amp_EntryLaw_star_dot
import Theorems.hex_56.hex_2b.Thm_GlobalTheory_Amp_EntryLaw_le_sq
import Theorems.hex_1e.hex_5a.Thm_GlobalTheory_Amp_EntryLaw_cone_closed
import Theorems.hex_97.hex_d7.Thm_GlobalTheory_Amp_EntryLaw_volume_cone
import Theorems.hex_7e.hex_f4.Thm_GlobalTheory_Amp_EntryLaw_volume_cone_one_ne_zero
import Theorems.hex_94.hex_4e.Thm_GlobalTheory_Amp_EntryLaw_volume_cone_one_ne_top
import Theorems.hex_fb.hex_84.Thm_GlobalTheory_Amp_EntryLaw_measurePreserving_vecMul
import Theorems.hex_78.hex_14.Thm_GlobalTheory_Amp_EntryLaw_sq_vecMul
import Theorems.hex_9b.hex_12.Thm_GlobalTheory_Amp_EntryLaw_exists_row
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.EntryLaw
namespace GlobalTheory.Amp.EntryLaw
theorem _root_.solution : ∀ (k : ℕ) (μ : Measure (PI.MtM (k + 1))), 1 ≤ k →
    PI.IsHaarOnM (UH (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) μ → μ Set.univ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    μ {g | |‖g (Fin.last k) (Fin.last k)‖ ^ 2 - 1| ≤ t} = ENNReal.ofReal (t ^ k) := by
  intro k μ hk hμ hμ1 t ht0 ht1
  obtain ⟨hσ, -, hnull, hinv⟩ := hμ
  have hU : ∀ᵐ g ∂μ, (Matrix.of g)ᴴ * Matrix.of g = 1 := by
    filter_upwards [ae_iff.mpr hnull] with g hg
    simpa [UH] using hg
  have hE'm : MeasurableSet {g : PI.MtM (k + 1) | 1 - t ≤ ‖g (Fin.last k) (Fin.last k)‖ ^ 2} :=
    (isClosed_le continuous_const
      (((continuous_apply (Fin.last k)).comp (continuous_apply (Fin.last k))).norm.pow 2)).measurableSet

  have hEE : μ {g | |‖g (Fin.last k) (Fin.last k)‖ ^ 2 - 1| ≤ t} =
      μ {g : PI.MtM (k + 1) | 1 - t ≤ ‖g (Fin.last k) (Fin.last k)‖ ^ 2} := by
    refine measure_congr (Filter.eventuallyEq_set.mpr ?_)
    filter_upwards [hU] with g hg
    have hc : star (fun i => g i (Fin.last k)) ⬝ᵥ (fun i => g i (Fin.last k)) = 1 := by
      have h2 := congrFun (congrFun hg (Fin.last k)) (Fin.last k)
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply] at h2
      simpa only [dotProduct, Pi.star_apply] using h2
    rw [star_dot] at hc
    have h1 : sq (fun i => g i (Fin.last k)) = 1 := by exact_mod_cast hc
    have hle := le_sq (fun i => g i (Fin.last k)) (Fin.last k)
    rw [h1] at hle
    show |‖g (Fin.last k) (Fin.last k)‖ ^ 2 - 1| ≤ t ↔ 1 - t ≤ ‖g (Fin.last k) (Fin.last k)‖ ^ 2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    constructor <;> intro h <;> linarith

  have hcont : Continuous fun q : PI.MtM (k + 1) × (Fin (k + 1) → ℂ) => q.2 ᵥ* Matrix.of q.1 :=
    continuous_snd.matrix_vecMul continuous_fst
  have hSm : MeasurableSet {q : PI.MtM (k + 1) × (Fin (k + 1) → ℂ) | q.2 ᵥ* Matrix.of q.1 ∈ cone k t} :=
    ((cone_closed k t).preimage hcont).measurableSet

  have hA : (μ.prod volume) {q : PI.MtM (k + 1) × (Fin (k + 1) → ℂ) | q.2 ᵥ* Matrix.of q.1 ∈ cone k t} =
      volume (cone k t) := by
    rw [Measure.prod_apply hSm]
    have h2 : ∀ᵐ g ∂μ, volume (Prod.mk g ⁻¹'
        {q : PI.MtM (k + 1) × (Fin (k + 1) → ℂ) | q.2 ᵥ* Matrix.of q.1 ∈ cone k t}) = volume (cone k t) := by
      filter_upwards [hU] with g hg
      exact (measurePreserving_vecMul (Matrix.of g) hg).measure_preimage
        (cone_closed k t).measurableSet.nullMeasurableSet
    rw [lintegral_congr_ae h2, lintegral_const, hμ1, mul_one]

  have hB : (μ.prod volume) {q : PI.MtM (k + 1) × (Fin (k + 1) → ℂ) | q.2 ᵥ* Matrix.of q.1 ∈ cone k t} =
      μ {g : PI.MtM (k + 1) | 1 - t ≤ ‖g (Fin.last k) (Fin.last k)‖ ^ 2} * volume (cone k 1) := by
    rw [Measure.prod_apply_symm hSm, ← lintegral_indicator_const (cone_closed k 1).measurableSet]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Fin (k + 1) → ℂ))] with x hx0
    have hx : x ≠ 0 := hx0
    by_cases hx1 : sq x ≤ 1
    · rw [Set.indicator_of_mem (show x ∈ cone k 1 from ⟨hx1, by rw [sub_self, zero_mul]; positivity⟩)]
      obtain ⟨h, hh, hs, hxe⟩ := exists_row (Fin.last k) x hx
      have hhU : h ∈ UH (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
        simpa [UH] using hh
      have hlc : Continuous (PI.lmulQ h) := by
        unfold PI.lmulQ
        exact continuous_const.matrix_mul continuous_id
      have hlm : Measurable (PI.lmulQ h) := hlc.measurable
      calc μ ((fun g => (g, x)) ⁻¹'
            {q : PI.MtM (k + 1) × (Fin (k + 1) → ℂ) | q.2 ᵥ* Matrix.of q.1 ∈ cone k t})
          = μ (PI.lmulQ h ⁻¹' {g : PI.MtM (k + 1) | 1 - t ≤ ‖g (Fin.last k) (Fin.last k)‖ ^ 2}) := by
            refine measure_congr (Filter.eventuallyEq_set.mpr ?_)
            filter_upwards [hU] with g hg
            have e1 : sq (x ᵥ* Matrix.of g) = sq x := sq_vecMul _ hg x
            have hv : x ᵥ* Matrix.of g = √(sq x) • (h (Fin.last k) ᵥ* Matrix.of g) := by
              rw [← Matrix.smul_vecMul, ← hxe]
            have e2 : ‖(x ᵥ* Matrix.of g) (Fin.last k)‖ ^ 2 =
                sq x * ‖(h * Matrix.of g) (Fin.last k) (Fin.last k)‖ ^ 2 := by
              rw [hv, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
                Real.sq_sqrt (sq_nonneg' x)]
              rfl
            show sq (x ᵥ* Matrix.of g) ≤ 1 ∧ (1 - t) * sq (x ᵥ* Matrix.of g) ≤
                ‖(x ᵥ* Matrix.of g) (Fin.last k)‖ ^ 2 ↔
              1 - t ≤ ‖(h * Matrix.of g) (Fin.last k) (Fin.last k)‖ ^ 2
            rw [e1, e2]
            constructor
            · rintro ⟨-, h2⟩
              exact le_of_mul_le_mul_left (by linarith) hs
            · intro hN
              have := mul_le_mul_of_nonneg_left hN hs.le
              exact ⟨hx1, by linarith⟩
        _ = μ.map (PI.lmulQ h) {g : PI.MtM (k + 1) | 1 - t ≤ ‖g (Fin.last k) (Fin.last k)‖ ^ 2} :=
            (Measure.map_apply hlm hE'm).symm
        _ = μ {g : PI.MtM (k + 1) | 1 - t ≤ ‖g (Fin.last k) (Fin.last k)‖ ^ 2} := by
            rw [hinv h hhU]
    · rw [Set.indicator_of_notMem (fun hm => hx1 hm.1)]
      refine measure_mono_null ?_ (ae_iff.mp hU)
      intro g hg hgU
      have e1 : sq (x ᵥ* Matrix.of g) = sq x := sq_vecMul _ hgU x
      exact hx1 (e1 ▸ hg.1)
  have key : μ {g : PI.MtM (k + 1) | 1 - t ≤ ‖g (Fin.last k) (Fin.last k)‖ ^ 2} * volume (cone k 1) =
      ENNReal.ofReal (t ^ k) * volume (cone k 1) := by
    rw [← hB, hA, volume_cone k hk t ht0 ht1]
  rw [hEE]
  exact (ENNReal.mul_left_inj (volume_cone_one_ne_zero k) (volume_cone_one_ne_top k)).mp key
end GlobalTheory.Amp.EntryLaw
