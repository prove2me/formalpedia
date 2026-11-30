-- Prove2me | solution 1 for GlobalTheory.SmallBallProd.cmp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:20:33.207261+00:00
-- url     : https://prove2.me/submissions/f646c8f4-eac7-4340-a44f-901fb0cfce78

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SmallBallProd
namespace GlobalTheory.SmallBallProd
theorem _root_.solution {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y'] (μ : Measure Y) (μ' : Measure Y')
    (ρ : Y → ℝ) (ρ' : Y' → ℝ) (hρ' : Measurable ρ') (a b : ENNReal) (hb : b ≠ ⊤) (r : ℝ) (hr : 0 < r)
    (hf : μ' {y | Real.sqrt (ρ' y) ≤ r} ≠ ⊤)
    (h : ∀ s, 0 < s → s ≤ r → a * μ {y | Real.sqrt (ρ y) ≤ s} ≤ b * μ' {y | Real.sqrt (ρ' y) ≤ s}) :
    ∀ s, 0 ≤ s → s ≤ r → a * μ {y | Real.sqrt (ρ y) ≤ s} ≤ b * μ' {y | Real.sqrt (ρ' y) ≤ s} := by
  intro s hs0 hsr
  rcases hs0.lt_or_eq with hs | hs
  · exact h s hs hsr
  subst hs

  let S : ℕ → Set Y' := fun n => {y | Real.sqrt (ρ' y) ≤ r / ((n : ℝ) + 1)}
  have hmeas : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_le (Real.continuous_sqrt.measurable.comp hρ') measurable_const
  have hanti : Antitone S := by
    intro m n hmn y hy
    have hle : r / ((n : ℝ) + 1) ≤ r / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact le_trans hy hle
  have hInter : (⋂ n, S n) = {y | Real.sqrt (ρ' y) ≤ 0} := by
    ext y
    simp only [S, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro hy
      by_contra hne
      push_neg at hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hne hr)
      have hlt : r / ((n : ℝ) + 1) < Real.sqrt (ρ' y) := by
        calc r / ((n : ℝ) + 1) = r * (1 / ((n : ℝ) + 1)) := by ring
          _ < r * (Real.sqrt (ρ' y) / r) := mul_lt_mul_of_pos_left hn hr
          _ = Real.sqrt (ρ' y) := by field_simp
      linarith [hy n]
    · intro hy n
      exact hy.trans (div_nonneg hr.le (by positivity))
  have hfin : ∃ n, μ' (S n) ≠ ⊤ :=
    ⟨0, ne_top_of_le_ne_top hf (measure_mono fun y hy => by simpa [S] using hy)⟩
  have ht := tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet) hanti hfin
  rw [hInter] at ht
  have ht2 := ENNReal.Tendsto.const_mul ht (Or.inr hb)
  refine ge_of_tendsto' ht2 (fun n => ?_)
  have hpos : 0 < r / ((n : ℝ) + 1) := div_pos hr (by positivity)
  have hsub : μ {y | Real.sqrt (ρ y) ≤ 0} ≤ μ {y | Real.sqrt (ρ y) ≤ r / ((n : ℝ) + 1)} :=
    measure_mono fun y (hy : Real.sqrt (ρ y) ≤ 0) => hy.trans hpos.le
  calc a * μ {y | Real.sqrt (ρ y) ≤ 0} ≤ a * μ {y | Real.sqrt (ρ y) ≤ r / ((n : ℝ) + 1)} := by
        gcongr
    _ ≤ b * μ' (S n) := h _ hpos (div_le_self hr.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
end GlobalTheory.SmallBallProd
