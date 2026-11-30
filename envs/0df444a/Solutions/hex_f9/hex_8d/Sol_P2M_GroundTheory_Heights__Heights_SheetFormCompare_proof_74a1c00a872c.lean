-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SheetFormCompare_proof_74a1c00a872c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:27:45.097245+00:00
-- url     : https://prove2.me/submissions/7b8aab56-8a33-4399-883e-12be8f07e98b

import Mathlib
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_12.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeFormCompare
import Definitions.hex_3d.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PlaneIdealTwoOne
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Theorems.hex_e5.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_hessC_congr_95d21ed4b111
import Theorems.hex_1d.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_logPot_4747b6500dcc
import Theorems.hex_b0.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_posSemidef_hessC_logPot_sub_1f466ee84d9a
import Theorems.hex_e8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_mulVec_insertNth_104872a8d935
import Theorems.hex_8a.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_mulVec_insertNth_ne_zero_553fefede537
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_levi_logPot_nonneg_d44540ed0ab6
import Theorems.hex_01.hex_12.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_mdisc_const_smul_7c4ee51ef668
import Theorems.hex_f0.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_TubeFormComparison_exists_hessC_bound_adf0c8df653f
import Theorems.hex_82.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
import Theorems.hex_d7.hex_49.Thm_P2M_ReciprocityTheory_AnForm_A_hessC_add__d2d06fbdee79
import Theorems.hex_41.hex_22.Thm_P2M_ReciprocityTheory_AnForm_M_hessC_add__c2c0858c9e7b
import Theorems.hex_45.hex_7b.Thm_P2M_ReciprocityTheory_AnForm_M_hessC_const_mul__03a5d330ff52
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_AnForm_A_hessC_comp
import Theorems.hex_3b.hex_d3.Thm_ReciprocityTheory_AnForm_A_hessC_log_norm
import Theorems.hex_2b.hex_f4.Thm_ReciprocityTheory_AnForm_A_norm_mdisc_le_of_abs_le
import Theorems.hex_df.hex_55.Thm_ReciprocityTheory_AnForm_M_hessC_posSemidef
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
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
open Matrix Filter Topology ReciprocityTheory.AnForm ComplexSets
open scoped ContDiff ComplexOrder
noncomputable section
open SheetFormComparison
namespace GroundTheory.Heights₂.Heights
namespace SheetFormCompare
theorem _root_.solution : SheetFormCompare.Statement := by
  intro n D h c ψ hdeg hψ
  obtain _ | N := n
  · exact ⟨0, fun s U y _ _ _ hsy => absurd (Subsingleton.elim _ _) hsy⟩
  set T := h.matᵀ with hTdef
  have hT : IsUnit T.det := by rw [hTdef, Matrix.det_transpose]; exact h.isUnit_det
  have hTinv : ∀ x, T *ᵥ (T⁻¹ *ᵥ x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hT, Matrix.one_mulVec]
  set φ : Fin (N + 1) → Fin D → (Fin N → ℂ) → ℝ :=
    fun i k z => ψ k (T *ᵥ (Fin.insertNth i (1 : ℂ) z : Fin (N + 1) → ℂ)) with hφdef
  have hφs : ∀ i k, ContDiff ℝ 2 (φ i k) := fun i k =>
    contDiff_iff_contDiffAt.2 fun z =>
      (((hψ k).contDiffAt (isOpen_ne.mem_nhds (mulVec_insertNth_ne_zero hT i z))).of_le
        (WithTop.coe_le_coe.2 le_top)).comp z
        (((contDiff_mulVec_insertNth T i).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)
  have hb : ∀ i, ∃ a : ℝ, 0 ≤ a ∧ ∀ k, ∀ z ∈ Metric.closedBall (0 : Fin N → ℂ) 1,
      (hessC (φ i k) z + (a : ℂ) • 1).PosSemidef ∧ (-hessC (φ i k) z + (a : ℂ) • 1).PosSemidef :=
    fun i => TubeFormComparison.exists_hessC_bound (φ i) _ (isCompact_closedBall 0 1) (fun _ => Set.univ)
      (fun _ => isOpen_univ) (fun _ => Set.subset_univ _) (fun k => (hφs i k).contDiffOn)
  choose a ha0 ha using hb
  set A : ℝ := ∑ i, a i with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => ha0 i
  set m : ℝ := (1 + N) ^ 2 with hm
  set C0 : ℝ := ∑ k, |c k| + 2 * A * m with hC0
  have hm0 : 0 ≤ m := by positivity
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨3 ^ D * C0 ^ D, fun s U y hU hyU hsd hsy => ?_⟩

  have hsa : AnalyticAt ℂ s y := analyticAt_pi_iff.2 fun b =>
    ReciprocityTheory.AnForm.Osgood.osgood _ U (fun z => s z b) hU (differentiableOn_pi.1 hsd b) _ hyU
  set v : (Fin D → ℂ) → Fin (N + 1) → ℂ := fun z => T⁻¹ *ᵥ s z with hvdef
  have hva : ∀ b, AnalyticAt ℂ (fun z => v z b) y := fun b => by
    simp only [hvdef, Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ((analyticAt_pi_iff.1 hsa) j)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun b => ‖v y b‖) Finset.univ_nonempty
  have hvi : v y i ≠ 0 := by
    intro h0
    apply hsy
    have hv0 : v y = 0 := funext fun b => by
      have := hi b (Finset.mem_univ b)
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.1 this
    rw [← hTinv (s y)]
    change T *ᵥ v y = 0
    rw [hv0, Matrix.mulVec_zero]
  set τ : (Fin D → ℂ) → Fin N → ℂ := fun z j => v z (i.succAbove j) / v z i with hτdef
  have hτa : AnalyticAt ℂ τ y :=
    analyticAt_pi_iff.2 fun j => (hva (i.succAbove j)).div (hva i) hvi
  have hτK : τ y ∈ Metric.closedBall (0 : Fin N → ℂ) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    simp only [hτdef, norm_div]
    exact div_le_one_of_le₀ (hi _ (Finset.mem_univ _)) (norm_nonneg _)
  have hev : ∀ᶠ z in 𝓝 y, v z i ≠ 0 := (hva i).continuousAt.eventually_ne hvi
  have hins : ∀ z, v z i ≠ 0 → v z = v z i • (Fin.insertNth i (1 : ℂ) (τ z) : Fin (N + 1) → ℂ) :=
    fun z hz => funext fun b => by
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i b
      · simp
      · simp only [Pi.smul_apply, Fin.insertNth_apply_succAbove, hτdef, smul_eq_mul]
        field_simp
  have hψs : ∀ k z, v z i ≠ 0 → ψ k (s z) = φ i k (τ z) := fun k z hz => by
    have e : s z = v z i • (T *ᵥ (Fin.insertNth i (1 : ℂ) (τ z) : Fin (N + 1) → ℂ)) := by
      rw [← Matrix.mulVec_smul, ← hins z hz, hvdef, hTinv]
    rw [e, hdeg k _ _ hz]
  have hLs : ∀ z, v z i ≠ 0 → Real.log (h.dualNorm (s z)) =
      (1 / 2) * HilbertSamuel.ProjFS.logPot (τ z) + Real.log ‖v z i‖ := fun z hz => by
    have hsum : ∑ b, ‖v z b‖ ^ 2 = ‖v z i‖ ^ 2 * (1 + normSqSum (τ z)) := by
      have hb : ∀ b, ‖v z b‖ ^ 2 = ‖v z i‖ ^ 2 * ‖(Fin.insertNth i (1 : ℂ) (τ z) : Fin (N + 1) → ℂ) b‖ ^ 2 :=
        fun b => by
          conv_lhs => rw [hins z hz]
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      rw [Finset.sum_congr rfl (fun b _ => hb b), ← Finset.mul_sum]
      rw [Fin.sum_univ_succAbove _ i]
      simp [normSqSum]
    have hdn : h.dualNorm (s z) = Real.sqrt (∑ b, ‖v z b‖ ^ 2) := rfl
    have hq : 0 < 1 + normSqSum (τ z) := one_add_normSqSum_pos _
    have hn : 0 < ‖v z i‖ := norm_pos_iff.2 hz
    rw [hdn, hsum, Real.log_sqrt (by positivity), Real.log_mul (by positivity) hq.ne', Real.log_pow]
    unfold HilbertSamuel.ProjFS.logPot
    push_cast
    ring

  set G : (Fin N → ℂ) → ℝ := fun w => (1 / 2) * HilbertSamuel.ProjFS.logPot w with hGdef
  set F : Fin D → (Fin N → ℂ) → ℝ := fun k w => c k * G w + φ i k w with hFdef
  have hGc : ContDiff ℝ 2 G :=
    contDiff_const.mul ((contDiff_logPot N).of_le (WithTop.coe_le_coe.2 le_top))
  have hFc : ∀ k, ContDiff ℝ 2 (F k) := fun k => (contDiff_const.mul hGc).add (hφs i k)
  have hτc : ContDiffAt ℝ 2 τ y := (hτa.contDiffAt (n := 2)).restrict_scalars ℝ
  have hvic : ContDiffAt ℝ 2 (fun z => v z i) y := ((hva i).contDiffAt (n := 2)).restrict_scalars ℝ
  have hlogc : ContDiffAt ℝ 2 (fun z => Real.log ‖v z i‖) y :=
    (hvic.norm ℝ hvi).log (norm_ne_zero_iff.2 hvi)
  have hlog0 : hessC (fun z => Real.log ‖v z i‖) y = 0 :=
    ReciprocityTheory.AnForm.A.hessC_log_norm (fun z => v z i) y (hva i) hvi
  set Bm := (ReciprocityTheory.AnForm.A.jacC τ y).map (starRingEnd ℂ) with hBm
  have hBJ : Bmᴴ = (ReciprocityTheory.AnForm.A.jacC τ y)ᵀ := by
    ext a b
    simp [hBm]

  have hL : hessC ((fun x => Real.log (h.dualNorm x)) ∘ s) y = Bmᴴ * hessC G (τ y) * Bm := by
    have hg : ((fun x => Real.log (h.dualNorm x)) ∘ s) =ᶠ[𝓝 y]
        fun z => (G ∘ τ) z + Real.log ‖v z i‖ := by
      filter_upwards [hev] with z hz
      simp only [Function.comp_apply, hGdef]
      exact hLs z hz
    rw [hessC_congr hg, ReciprocityTheory.AnForm.M.hessC_add' _ _ y (hGc.contDiffAt.comp y hτc) hlogc, hlog0,
      add_zero, hBJ]
    exact ReciprocityTheory.AnForm.A.hessC_comp G τ y hτa hGc.contDiffAt
  have hη : ∀ k, hessC ((fun x => c k * Real.log (h.dualNorm x) + ψ k x) ∘ s) y =
      Bmᴴ * hessC (F k) (τ y) * Bm := fun k => by
    have hg : ((fun x => c k * Real.log (h.dualNorm x) + ψ k x) ∘ s) =ᶠ[𝓝 y]
        fun z => (F k ∘ τ) z + c k * Real.log ‖v z i‖ := by
      filter_upwards [hev] with z hz
      simp only [Function.comp_apply, hFdef, hGdef]
      rw [hLs z hz, hψs k z hz]
      ring
    rw [hessC_congr hg, ReciprocityTheory.AnForm.M.hessC_add' _ _ y ((hFc k).contDiffAt.comp y hτc)
      (contDiffAt_const.mul hlogc), ReciprocityTheory.AnForm.M.hessC_const_mul', hlog0, smul_zero, add_zero, hBJ]
    exact ReciprocityTheory.AnForm.A.hessC_comp (F k) τ y hτa (hFc k).contDiffAt

  set H1 := hessC (HilbertSamuel.ProjFS.logPot (N := N)) (τ y) with hH1
  have hHG : hessC G (τ y) = ((1 / 2 : ℝ) : ℂ) • H1 := ReciprocityTheory.AnForm.M.hessC_const_mul' _ _ _
  have hHF : ∀ k, hessC (F k) (τ y) = (c k : ℂ) • hessC G (τ y) + hessC (φ i k) (τ y) := fun k => by
    show hessC (fun w => c k * G w + φ i k w) (τ y) = _
    rw [ReciprocityTheory.AnForm.M.hessC_add' _ _ _ (contDiffAt_const.mul hGc.contDiffAt) (hφs i k).contDiffAt,
      ReciprocityTheory.AnForm.M.hessC_const_mul']
  have hH1p : H1.PosSemidef := ReciprocityTheory.AnForm.M.hessC_posSemidef _ _
    ((contDiff_logPot N).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    (fun w => HilbertSamuel.ProjFS.levi_logPot_nonneg _ w)
  have hGp : (((1 / 2 : ℝ) : ℂ) • H1).PosSemidef := hH1p.smul (Complex.zero_le_real.2 (by norm_num))
  have hlow : ((m : ℂ) • H1 - 1).PosSemidef :=
    posSemidef_hessC_logPot_sub (mem_closedBall_zero_iff.1 hτK)
  have hai : a i ≤ A := Finset.single_le_sum (fun j _ => ha0 j) (Finset.mem_univ i)
  have hmid : ∀ k, ((C0 : ℂ) • hessC G (τ y) - hessC (F k) (τ y)).PosSemidef ∧
      (hessC (F k) (τ y) + (C0 : ℂ) • hessC G (τ y)).PosSemidef := fun k => by
    have hck : |c k| ≤ ∑ k, |c k| :=
      Finset.single_le_sum (f := fun k => |c k|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
    have h1 : 0 ≤ C0 - c k - 2 * A * m := by rw [hC0]; linarith [le_abs_self (c k)]
    have h2 : 0 ≤ C0 + c k - 2 * A * m := by rw [hC0]; linarith [neg_abs_le (c k)]
    obtain ⟨hP1, hP2⟩ := ha i k (τ y) hτK
    set P := hessC (φ i k) (τ y) with hP
    have hAi : (0 : ℂ) ≤ ((A - a i : ℝ) : ℂ) := Complex.zero_le_real.2 (by linarith)
    have hPA1 : (P + (A : ℂ) • 1).PosSemidef := by
      have e : P + (A : ℂ) • 1 = (P + (a i : ℂ) • 1) + ((A - a i : ℝ) : ℂ) • 1 := by
        push_cast
        module
      rw [e]
      exact hP1.add (Matrix.PosSemidef.one.smul hAi)
    have hPA2 : (-P + (A : ℂ) • 1).PosSemidef := by
      have e : -P + (A : ℂ) • 1 = (-P + (a i : ℂ) • 1) + ((A - a i : ℝ) : ℂ) • 1 := by
        push_cast
        module
      rw [e]
      exact hP2.add (Matrix.PosSemidef.one.smul hAi)
    rw [hHF k, hHG]
    constructor
    · have e : (C0 : ℂ) • (((1 / 2 : ℝ) : ℂ) • H1) - ((c k : ℂ) • (((1 / 2 : ℝ) : ℂ) • H1) + P) =
          ((C0 - c k - 2 * A * m : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • H1) + (A : ℂ) • ((m : ℂ) • H1 - 1) +
            (-P + (A : ℂ) • 1) := by
        push_cast
        module
      rw [e]
      exact ((hGp.smul (Complex.zero_le_real.2 h1)).add (hlow.smul (Complex.zero_le_real.2 hA0))).add hPA2
    · have e : (c k : ℂ) • (((1 / 2 : ℝ) : ℂ) • H1) + P + (C0 : ℂ) • (((1 / 2 : ℝ) : ℂ) • H1) =
          ((C0 + c k - 2 * A * m : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • H1) + (A : ℂ) • ((m : ℂ) • H1 - 1) +
            (P + (A : ℂ) • 1) := by
        push_cast
        module
      rw [e]
      exact ((hGp.smul (Complex.zero_le_real.2 h2)).add (hlow.smul (Complex.zero_le_real.2 hA0))).add hPA1

  have hmain := ReciprocityTheory.AnForm.A.norm_mdisc_le_of_abs_le
    (fun k => hessC ((fun x => c k * Real.log (h.dualNorm x) + ψ k x) ∘ s) y)
    (fun _ => (C0 : ℂ) • hessC ((fun x => Real.log (h.dualNorm x)) ∘ s) y)
    (fun k => by
      rw [hL, hη k, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (hmid k).1.conjTranspose_mul_mul_same Bm)
    (fun k => by
      rw [hL, hη k, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      exact (hmid k).2.conjTranspose_mul_mul_same Bm)
  have hs : mdisc (fun _ : Fin D => (C0 : ℂ) • hessC ((fun x => Real.log (h.dualNorm x)) ∘ s) y) =
      (C0 : ℂ) ^ D * mdisc (fun _ : Fin D => hessC ((fun x => Real.log (h.dualNorm x)) ∘ s) y) :=
    IndefiniteRowSideFullHecke.ComplexSets.mdisc_const_smul _ _
  rw [hs, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hmain
  have hmd : ∀ Φ : Fin D → (Fin D → ℂ) → ℝ, maDens Φ y =
      (D.factorial : ℝ) * (2 / Real.pi) ^ D * (mdisc fun k => hessC (Φ k) y).re := fun Φ => rfl
  rw [hmd, hmd, abs_mul]
  have hK0 : 0 ≤ (D.factorial : ℝ) * (2 / Real.pi) ^ D := by positivity
  rw [abs_of_nonneg hK0]
  calc (D.factorial : ℝ) * (2 / Real.pi) ^ D *
        |(mdisc fun k => hessC ((fun x => c k * Real.log (h.dualNorm x) + ψ k x) ∘ s) y).re|
      ≤ (D.factorial : ℝ) * (2 / Real.pi) ^ D *
          ‖mdisc fun k => hessC ((fun x => c k * Real.log (h.dualNorm x) + ψ k x) ∘ s) y‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hK0
    _ ≤ (D.factorial : ℝ) * (2 / Real.pi) ^ D * (3 ^ D * (C0 ^ D *
          (mdisc fun _ => hessC ((fun x => Real.log (h.dualNorm x)) ∘ s) y).re)) :=
        mul_le_mul_of_nonneg_left hmain hK0
    _ = _ := by ring
end SheetFormCompare
end GroundTheory.Heights₂.Heights
