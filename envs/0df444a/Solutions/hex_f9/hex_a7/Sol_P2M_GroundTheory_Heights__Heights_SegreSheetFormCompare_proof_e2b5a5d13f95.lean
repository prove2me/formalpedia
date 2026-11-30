-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreSheetFormCompare_proof_e2b5a5d13f95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:27.818101+00:00
-- url     : https://prove2.me/submissions/5dfd185c-6653-4481-be1f-9434327ac0b8

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Theorems.hex_dd.hex_59.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_add_sum_log_4626cd9bf1b6
import Theorems.hex_43.hex_95.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_norm_nrm_le_88e091b06370
import Theorems.hex_56.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_segre_eq_45916707081d
import Theorems.hex_fc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_pot_eq_78f7eb0c7ba9
import Theorems.hex_be.hex_61.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_contDiff_FSG_7910a5847b70
import Theorems.hex_26.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_contDiff_pot_ins_75d4fd6d3f71
import Theorems.hex_d1.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_FSG_lower_9a46291c5020
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_01.hex_12.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_mdisc_const_smul_7c4ee51ef668
import Theorems.hex_e5.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_hessC_congr_95d21ed4b111
import Theorems.hex_f0.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_TubeFormComparison_exists_hessC_bound_adf0c8df653f
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_AnForm_A_hessC_comp
import Theorems.hex_2b.hex_f4.Thm_ReciprocityTheory_AnForm_A_norm_mdisc_le_of_abs_le
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_c9.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Geo_osgood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open SegreSheetFormComparison
namespace GroundTheory.Heights₂.Heights
namespace SegreSheetFormCompare
theorem _root_.solution : SegreSheetFormCompare.Statement := by
  classical
  intro K _ _ ι _ e L hL
  have hb : ∀ jj : (k : K) → ι k, ∃ a : ℝ, 0 ≤ a ∧ ∀ j, ∀ t ∈ Metric.closedBall (0 : Fin (NN ι) → ℂ) 1,
      (hessC (fun t => pot L j (ins jj t)) t + (a : ℂ) • 1).PosSemidef ∧
        (-hessC (fun t => pot L j (ins jj t)) t + (a : ℂ) • 1).PosSemidef := fun jj =>
    TubeFormComparison.exists_hessC_bound (fun j t => pot L j (ins jj t)) _ (isCompact_closedBall 0 1)
      (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
      (fun j => (contDiff_pot_ins jj L j (hL j)).contDiffOn)
  choose a ha0 ha using hb
  set A : ℝ := ∑ jj, a jj with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun jj _ => ha0 jj
  set C0 : ℝ := 2 * A * (1 + NN ι : ℝ) ^ 2 with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨3 ^ e * C0 ^ e, fun z U y hU hyU hzd hzy => ?_⟩

  have hmax : ∀ k, ∃ j, ∀ j', ‖z y ⟨k, j'⟩‖ ≤ ‖z y ⟨k, j⟩‖ := fun k => by
    obtain ⟨j0, -⟩ := hzy k
    have : Nonempty (ι k) := ⟨j0⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z y ⟨k, j⟩‖) Finset.univ_nonempty
    exact ⟨j, fun j' => hj j' (Finset.mem_univ _)⟩
  choose jj hjj using hmax
  have hd0 : ∀ k, z y ⟨k, jj k⟩ ≠ 0 := fun k => by
    obtain ⟨j0, hj0⟩ := hzy k
    intro h0
    apply hj0
    have := hjj k j0
    rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hza : ∀ p, AnalyticAt ℂ (fun y' => z y' p) y := fun p =>
    ReciprocityTheory.AnForm.Osgood.osgood _ U (fun y' => z y' p) hU (differentiableOn_pi.1 hzd p) y hyU

  set τ : (Fin e → ℂ) → Fin (NN ι) → ℂ := fun y' => nrm jj (z y') with hτdef
  have hτa : AnalyticAt ℂ τ y := analyticAt_pi_iff.2 fun b => (hza _).div (hza _) (hd0 _)
  have hτK : τ y ∈ Metric.closedBall (0 : Fin (NN ι) → ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_nrm_le jj (z y) hjj)
  have hev : ∀ᶠ y' in 𝓝 y, ∀ k, z y' ⟨k, jj k⟩ ≠ 0 :=
    Filter.eventually_all.2 fun k => (hza _).continuousAt.eventually_ne (hd0 k)
  have hτc : ContDiffAt ℝ 2 τ y := (hτa.contDiffAt (n := 2)).restrict_scalars ℝ
  set Bm := (jacC τ y).map (starRingEnd ℂ) with hBm
  have hBJ : Bmᴴ = (jacC τ y)ᵀ := by
    ext a b
    simp [hBm]

  have hLs : hessC ((fun w => Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2))) ∘ z) y =
      Bmᴴ * hessC (FSG ι) (τ y) * Bm := by
    have hg : ((fun w => Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2))) ∘ z) =ᶠ[𝓝 y]
        fun y' => (FSG ι ∘ τ) y' + ∑ k, (1 : ℝ) * Real.log ‖z y' ⟨k, jj k⟩‖ := by
      filter_upwards [hev] with y' hy'
      exact log_segre_eq jj (z y') hy'
    rw [SheetFormComparison.hessC_congr hg, hessC_add_sum_log _ _ _ (fun k y' => z y' ⟨k, jj k⟩) y
      ((contDiff_FSG (ι := ι)).contDiffAt.comp y hτc) (fun k => hza _) hd0, hBJ]
    exact ReciprocityTheory.AnForm.A.hessC_comp (FSG ι) τ y hτa (contDiff_FSG (ι := ι)).contDiffAt
  have hη : ∀ j, hessC (pot L j ∘ z) y = Bmᴴ * hessC (fun t => pot L j (ins jj t)) (τ y) * Bm := fun j => by
    have hg : pot L j ∘ z =ᶠ[𝓝 y] fun y' => ((fun t => pot L j (ins jj t)) ∘ τ) y' +
        ∑ k, ((L j).a k : ℝ) * Real.log ‖z y' ⟨k, jj k⟩‖ := by
      filter_upwards [hev] with y' hy'
      exact pot_eq jj L j (z y') hy'
    rw [SheetFormComparison.hessC_congr hg, hessC_add_sum_log _ _ _ (fun k y' => z y' ⟨k, jj k⟩) y
      ((contDiff_pot_ins jj L j (hL j)).contDiffAt.comp y hτc) (fun k => hza _) hd0, hBJ]
    exact ReciprocityTheory.AnForm.A.hessC_comp _ τ y hτa (contDiff_pot_ins jj L j (hL j)).contDiffAt

  have hlow := hessC_FSG_lower (τ y) (mem_closedBall_zero_iff.1 hτK)
  have haj : a jj ≤ A := Finset.single_le_sum (f := a) (fun j _ => ha0 j) (Finset.mem_univ jj)
  have hAa : (0 : ℂ) ≤ ((A - a jj : ℝ) : ℂ) := Complex.zero_le_real.2 (by linarith)
  have hAc : (0 : ℂ) ≤ (A : ℂ) := Complex.zero_le_real.2 hA0
  have hmid : ∀ j, ((C0 : ℂ) • hessC (FSG ι) (τ y) - hessC (fun t => pot L j (ins jj t)) (τ y)).PosSemidef ∧
      (hessC (fun t => pot L j (ins jj t)) (τ y) + (C0 : ℂ) • hessC (FSG ι) (τ y)).PosSemidef := fun j => by
    obtain ⟨hP1, hP2⟩ := ha jj j (τ y) hτK
    constructor
    · have e1 : (C0 : ℂ) • hessC (FSG ι) (τ y) - hessC (fun t => pot L j (ins jj t)) (τ y) =
          (A : ℂ) • ((((2 * (1 + NN ι : ℝ) ^ 2 : ℝ)) : ℂ) • hessC (FSG ι) (τ y) - 1) +
            (-hessC (fun t => pot L j (ins jj t)) (τ y) + (a jj : ℂ) • 1) + ((A - a jj : ℝ) : ℂ) • 1 := by
        rw [hC0]
        push_cast
        module
      rw [e1]
      exact ((hlow.smul hAc).add hP2).add (Matrix.PosSemidef.one.smul hAa)
    · have e1 : hessC (fun t => pot L j (ins jj t)) (τ y) + (C0 : ℂ) • hessC (FSG ι) (τ y) =
          (A : ℂ) • ((((2 * (1 + NN ι : ℝ) ^ 2 : ℝ)) : ℂ) • hessC (FSG ι) (τ y) - 1) +
            (hessC (fun t => pot L j (ins jj t)) (τ y) + (a jj : ℂ) • 1) + ((A - a jj : ℝ) : ℂ) • 1 := by
        rw [hC0]
        push_cast
        module
      rw [e1]
      exact ((hlow.smul hAc).add hP1).add (Matrix.PosSemidef.one.smul hAa)

  have hmain := ReciprocityTheory.AnForm.A.norm_mdisc_le_of_abs_le
    (fun j => hessC (pot L j ∘ z) y)
    (fun _ => (C0 : ℂ) • hessC ((fun w => Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2))) ∘ z) y)
    (fun j => by
      rw [hLs, hη j, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (hmid j).1.conjTranspose_mul_mul_same Bm)
    (fun j => by
      rw [hLs, hη j, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      exact (hmid j).2.conjTranspose_mul_mul_same Bm)
  have hs : mdisc (fun _ : Fin e =>
      (C0 : ℂ) • hessC ((fun w => Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2))) ∘ z) y) =
      (C0 : ℂ) ^ e * mdisc (fun _ : Fin e =>
        hessC ((fun w => Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2))) ∘ z) y) :=
    IndefiniteRowSideFullHecke.ComplexSets.mdisc_const_smul _ _
  rw [hs, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hmain
  have hmd : ∀ Φ : Fin e → (Fin e → ℂ) → ℝ, maDens Φ y =
      (e.factorial : ℝ) * (2 / Real.pi) ^ e * (mdisc fun k => hessC (Φ k) y).re := fun Φ => rfl
  rw [hmd, hmd, abs_mul]
  have hK0 : 0 ≤ (e.factorial : ℝ) * (2 / Real.pi) ^ e := by positivity
  rw [abs_of_nonneg hK0]
  calc (e.factorial : ℝ) * (2 / Real.pi) ^ e * |(mdisc fun j => hessC (pot L j ∘ z) y).re|
      ≤ (e.factorial : ℝ) * (2 / Real.pi) ^ e * ‖mdisc fun j => hessC (pot L j ∘ z) y‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hK0
    _ ≤ (e.factorial : ℝ) * (2 / Real.pi) ^ e * (3 ^ e * (C0 ^ e * (mdisc fun _ : Fin e =>
          hessC ((fun w => Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2))) ∘ z) y).re)) :=
        mul_le_mul_of_nonneg_left hmain hK0
    _ = _ := by ring
end SegreSheetFormCompare
end GroundTheory.Heights₂.Heights
