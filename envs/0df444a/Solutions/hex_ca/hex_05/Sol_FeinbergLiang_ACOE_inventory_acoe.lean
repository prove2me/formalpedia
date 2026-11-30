-- Prove2me | solution 1 for FeinbergLiang.ACOE.inventory_acoe
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:20:57.641147+00:00
-- url     : https://prove2.me/submissions/601e021b-9b9d-4b02-ab5a-3733bb2bfec9

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_e3.hex_e7.Thm_FeinbergLiang_ACOE_inventory_relvalue_subseq
import Theorems.hex_2a.hex_7f.Thm_FeinbergLiang_ACOE_inventory_acoe_limit_policy
import Theorems.hex_04.hex_37.Thm_FeinbergLiang_ACOE_inventory_wLower_tendsto
import Theorems.hex_ea.hex_b7.Thm_FeinbergLiang_ACOE_avgCost_stationary_le_of_super
import Theorems.hex_4e.hex_40.Thm_FeinbergLiang_ACOE_limsup_vDisc_le_avgCost
import Theorems.hex_4c.hex_6f.Thm_FeinbergLiang_ACOE_inventory_discounted_structure
import Theorems.hex_ec.hex_5a.Thm_FeinbergLiang_ACOE_inventory_uniform_bounds
import Theorems.hex_cc.hex_28.Thm_FeinbergLiang_ACOE_uRel_equicontinuous
import Theorems.hex_24.hex_4a.Thm_FeinbergLiang_ACOE_KConvex_sS
import Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open FeinbergLiang.ACOE

namespace FLA_MAIN

noncomputable def Lf (D : InventoryData) (y : ℝ) : ℝ := ∫ d, D.h (y - d) ∂D.μ

noncomputable def Jf (D : InventoryData) (u : ℝ → ℝ≥0∞) (y : ℝ) : ℝ :=
  (∫⁻ d, u (y - d) ∂D.μ).toReal

noncomputable def Hr (D : InventoryData) (u : ℝ → ℝ≥0∞) (y : ℝ) : ℝ :=
  D.cbar * y + Lf D y + Jf D u y

lemma hfun_eq (D : InventoryData) (u : ℝ → ℝ≥0∞) (hJ : ∀ y, ∫⁻ d, u (y - d) ∂D.μ ≠ ⊤) :
    Hfun D u = fun y => ((Hr D u y : ℝ) : EReal) := by
  funext y
  unfold Hfun Hr Jf Lf
  rw [← EReal.coe_ennreal_toReal (hJ y), ← EReal.coe_add]

lemma ite_nonneg' (a : ℝ≥0) : (0 : ℝ) ≤ (if 0 < a then 1 else 0) := by
  split_ifs <;> norm_num

lemma ite_le_one' (a : ℝ≥0) : (if 0 < a then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

lemma val_eq (D : InventoryData) (u : ℝ → ℝ≥0∞) (hum : Measurable u)
    (hker : ∀ (x : ℝ) (a : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ y, f y ∂((inventoryMDP D).q (x, a)) = ∫⁻ d, f (x + a - d) ∂D.μ)
    (hLnn : ∀ y, 0 ≤ Lf D y)
    (hJ : ∀ y, ∫⁻ d, u (y - d) ∂D.μ ≠ ⊤) (x : ℝ) (a : ℝ≥0) :
    (inventoryMDP D).cost x a + ∫⁻ y, u y ∂((inventoryMDP D).q (x, a)) =
      ENNReal.ofReal (D.K * (if 0 < a then 1 else 0) + Hr D u (x + a) - D.cbar * x) := by
  rw [hker x a u hum]
  have h1 : (inventoryMDP D).cost x a =
      ENNReal.ofReal (D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a)) := rfl
  have h2 : ∫⁻ d, u (x + a - d) ∂D.μ = ENNReal.ofReal (Jf D u (x + a)) := by
    unfold Jf; rw [ENNReal.ofReal_toReal (hJ _)]
  have hK := D.K_nonneg
  have hc := D.cbar_pos
  have hi := ite_nonneg' a
  have ha : (0 : ℝ) ≤ a := a.2
  rw [h1, h2, ← ENNReal.ofReal_add]
  · congr 1; unfold Hr; ring
  · have := hLnn (x + a); positivity
  · unfold Jf; exact ENNReal.toReal_nonneg

lemma Phi_nonneg (D : InventoryData) (u : ℝ → ℝ≥0∞) (hLnn : ∀ y, 0 ≤ Lf D y) (x : ℝ)
    (a : ℝ≥0) : 0 ≤ D.K * (if 0 < a then 1 else 0) + Hr D u (x + a) - D.cbar * x := by
  have hK := D.K_nonneg
  have hc := D.cbar_pos
  have hi := ite_nonneg' a
  have ha : (0 : ℝ) ≤ a := a.2
  have := hLnn (x + a)
  have hJ : 0 ≤ Jf D u (x + a) := ENNReal.toReal_nonneg
  unfold Hr
  nlinarith

lemma inv_iff (D : InventoryData) (u : ℝ → ℝ≥0∞) (ϕ : ℝ → ℝ≥0) (x : ℝ)
    (hw : wLower (inventoryMDP D) ≠ ⊤) (hux : u x ≠ ⊤)
    (hJ : ∀ y, ∫⁻ d, u (y - d) ∂D.μ ≠ ⊤) :
    InvACOE D u ϕ x ↔
      ((wLower (inventoryMDP D)).toReal + (u x).toReal =
          D.K * (if 0 < ϕ x then 1 else 0) + Hr D u (x + ϕ x) - D.cbar * x ∧
        (∀ a : ℝ≥0, (wLower (inventoryMDP D)).toReal + (u x).toReal ≤
          D.K + Hr D u (x + a) - D.cbar * x) ∧
        (wLower (inventoryMDP D)).toReal + (u x).toReal ≤ Hr D u x - D.cbar * x) := by
  unfold InvACOE
  rw [hfun_eq D u hJ, ← EReal.coe_ennreal_toReal hw, ← EReal.coe_ennreal_toReal hux,
    ← EReal.coe_add]
  simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff, EReal.coe_le_coe_iff]

lemma infCompact_of (f : ℝ → ℝ) (hf : Continuous f) (ht : Tendsto f (cocompact ℝ) atTop) :
    InfCompact f := by
  intro l
  have h := ht.eventually (eventually_gt_atTop l)
  obtain ⟨t, htc, hts⟩ := Filter.mem_cocompact.1 h
  refine htc.of_isClosed_subset (isClosed_le hf continuous_const) ?_
  intro x hx
  by_contra hxt
  have := hts hxt
  simp only [Set.mem_setOf_eq] at this hx
  linarith

lemma KConvex_add_convex (K : ℝ) (f g : ℝ → ℝ) (hf : KConvex K f)
    (hg : ConvexOn ℝ Set.univ g) : KConvex K (fun x => f x + g x) := by
  intro x y hxy l hl0 hl1
  have h1 := hf x y hxy l hl0 hl1
  have h2 := hg.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : (0:ℝ) ≤ 1 - l) hl0.le
    (by ring)
  simp only [smul_eq_mul] at h2
  linarith

lemma KConvex_integral (D : InventoryData) (K : ℝ) (f : ℝ → ℝ) (hf : KConvex K f)
    (hint : ∀ y, Integrable (fun d => f (y - d)) D.μ) :
    KConvex K (fun y => ∫ d, f (y - d) ∂D.μ) := by
  intro x y hxy l hl0 hl1
  have hle : ∀ d, f ((1 - l) * x + l * y - d) ≤ (1 - l) * f (x - d) + l * f (y - d) + l * K := by
    intro d
    have := hf (x - d) (y - d) (by linarith) l hl0 hl1
    have he : (1 - l) * (x - d) + l * (y - d) = (1 - l) * x + l * y - d := by ring
    rw [he] at this; exact this
  calc ∫ d, f ((1 - l) * x + l * y - d) ∂D.μ
      ≤ ∫ d, ((1 - l) * f (x - d) + l * f (y - d) + l * K) ∂D.μ :=
        integral_mono (hint _) ((((hint x).const_mul _).add ((hint y).const_mul _)).add
          (integrable_const _)) hle
    _ = (1 - l) * ∫ d, f (x - d) ∂D.μ + l * ∫ d, f (y - d) ∂D.μ + l * K := by
        have i1 : Integrable (fun d => (1 - l) * f (x - d)) D.μ := (hint x).const_mul _
        have i2 : Integrable (fun d => l * f (y - d)) D.μ := (hint y).const_mul _
        have i12 : Integrable (fun d => (1 - l) * f (x - d) + l * f (y - d)) D.μ := i1.add i2
        rw [integral_add i12 (integrable_const _), integral_add i1 i2, integral_const_mul,
          integral_const_mul, integral_const]
        simp

noncomputable def Phi (D : InventoryData) (u : ℝ → ℝ≥0∞) (x : ℝ) (a : ℝ≥0) : ℝ :=
  D.K * (if 0 < a then 1 else 0) + Hr D u (x + a) - D.cbar * x

lemma Jf_eq_integral (D : InventoryData) (u : ℝ → ℝ≥0∞) (hum : Measurable u)
    (hfin : ∀ x, u x ≠ ⊤) (y : ℝ) : Jf D u y = ∫ d, (u (y - d)).toReal ∂D.μ := by
  unfold Jf
  have hm : Measurable (fun d => u (y - d)) := hum.comp (measurable_const.sub measurable_id)
  exact (integral_toReal hm.aemeasurable (Eventually.of_forall fun d => (hfin _).lt_top)).symm

lemma integrable_shift (D : InventoryData) (u : ℝ → ℝ≥0∞) (hum : Measurable u)
    (hJ : ∀ y, ∫⁻ d, u (y - d) ∂D.μ ≠ ⊤) (y : ℝ) :
    Integrable (fun d => (u (y - d)).toReal) D.μ :=
  integrable_toReal_of_lintegral_ne_top (hum.comp (measurable_const.sub measurable_id)).aemeasurable
    (hJ y)

lemma Jf_cont (D : InventoryData) (u : ℝ → ℝ≥0∞) (hum : Measurable u)
    (huc : Continuous (fun x => (u x).toReal)) (hfin : ∀ x, u x ≠ ⊤)
    (Ub : ℝ → ℝ≥0∞) (hUbm : Measurable Ub) (hUbf : ∀ x, Ub x ≠ ⊤)
    (hUbint : ∀ x, ∫⁻ d, Ub (x - d) ∂D.μ ≠ ⊤) (hdom : ∀ z w : ℝ, |z - w| ≤ 1 → u z ≤ Ub w) :
    Continuous (Jf D u) := by
  have hfun : Jf D u = fun y => ∫ d, (u (y - d)).toReal ∂D.μ :=
    funext (Jf_eq_integral D u hum hfin)
  rw [hfun, continuous_iff_continuousAt]
  intro y0
  refine continuousAt_of_dominated (bound := fun d => (Ub (y0 - d)).toReal) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      (ENNReal.measurable_toReal.comp (hum.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds y0 one_pos] with y hy
    refine Eventually.of_forall fun d => ?_
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine ENNReal.toReal_mono (hUbf _) (hdom _ _ ?_)
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have : y - d - (y0 - d) = y - y0 := by ring
    rw [this]; exact hy.le
  · exact integrable_toReal_of_lintegral_ne_top
      (hUbm.comp (measurable_const.sub measurable_id)).aemeasurable (hUbint y0)
  · exact Eventually.of_forall fun d =>
      (huc.comp (continuous_id.sub continuous_const)).continuousAt

lemma sS_min (D : InventoryData) (u : ℝ → ℝ≥0∞) (s S : ℝ) (hsS : s ≤ S)
    (hS : ∀ x, Hr D u S ≤ Hr D u x)
    (hlt : ∀ x, x < s → D.K + Hr D u S < Hr D u x)
    (hge : ∀ x, s ≤ x → ∀ y, x ≤ y → Hr D u x ≤ D.K + Hr D u y) (x : ℝ) (a : ℝ≥0) :
    Phi D u x (sSPolicy s S x) ≤ Phi D u x a := by
  unfold Phi sSPolicy
  by_cases hx : x < s
  · have hpos : 0 < S - x := by linarith
    simp only [hx, if_true, Real.toNNReal_pos.2 hpos, Real.coe_toNNReal _ hpos.le]
    have e : x + (S - x) = S := by ring
    rw [e]
    rcases eq_zero_or_pos a with ha | ha
    · subst ha; simp only [lt_irrefl, if_false, NNReal.coe_zero, add_zero, mul_zero, zero_add]
      have := hlt x hx; linarith
    · simp only [ha, if_true]; have := hS (x + a); linarith
  · simp only [hx, if_false, lt_irrefl, NNReal.coe_zero, add_zero, mul_zero, zero_add]
    rcases eq_zero_or_pos a with ha | ha
    · subst ha; simp
    · simp only [ha, if_true, mul_one]
      have := hge x (not_lt.1 hx) (x + a) (le_add_of_nonneg_right a.2); linarith

lemma triple_of (D : InventoryData) (u : ℝ → ℝ≥0∞) (W : ℝ) (ϕ : ℝ → ℝ≥0) (x : ℝ)
    (hI : ∀ a : ℝ≥0, W + (u x).toReal ≤ Phi D u x a)
    (heq : W + (u x).toReal = Phi D u x (ϕ x)) :
    (W + (u x).toReal = D.K * (if 0 < ϕ x then 1 else 0) + Hr D u (x + ϕ x) - D.cbar * x ∧
      (∀ a : ℝ≥0, W + (u x).toReal ≤ D.K + Hr D u (x + a) - D.cbar * x) ∧
      W + (u x).toReal ≤ Hr D u x - D.cbar * x) := by
  refine ⟨heq, fun a => ?_, ?_⟩
  · have h := hI a
    unfold Phi at h
    have h1 := ite_le_one' a
    have hK := D.K_nonneg
    nlinarith
  · have h := hI 0
    unfold Phi at h
    simpa using h

end FLA_MAIN

open FLA_MAIN

theorem solution (D : InventoryData) (α : ℕ → ℝ) (hα : IsDiscountSeq α)
    (hα0 : alphaStar D < (α 0 : EReal)) :
    AssumptionEC (inventoryMDP D) α ∧
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      let ũ := uTilde (inventoryMDP D) (α ∘ ψ)
      (∀ x, ũ x ≠ ⊤) ∧
      (∀ x, Tendsto (fun k => uRel (inventoryMDP D) (α (ψ k)) x) atTop (𝓝 (ũ x))) ∧
      (∀ C : Set ℝ, IsCompact C →
        TendstoUniformlyOn (fun k x => (uRel (inventoryMDP D) (α (ψ k)) x).toReal)
          (fun x => (ũ x).toReal) atTop C) ∧
      wLower (inventoryMDP D) ≠ ⊤ ∧
      (∀ x, Hfun D ũ x ≠ ⊤) ∧
      (∃ ϕ : ℝ → ℝ≥0, Measurable ϕ ∧ ∀ x, InvACOE D ũ ϕ x) ∧
      (∀ (ϕ : ℝ → ℝ≥0) (hϕ : Measurable ϕ), (∀ x, InvACOE D ũ ϕ x) →
        IsAvgOptimal (inventoryMDP D) (Policy.ofStationary ϕ hϕ)) ∧
      KConvex D.K (fun x => (ũ x).toReal) ∧ Continuous (fun x => (ũ x).toReal) ∧
      InfCompact (fun x => (ũ x).toReal) ∧
      KConvex D.K (fun x => (Hfun D ũ x).toReal) ∧ Continuous (fun x => (Hfun D ũ x).toReal) ∧
      InfCompact (fun x => (Hfun D ũ x).toReal) ∧
      (∃ S : ℝ, ∀ x, Hfun D ũ S ≤ Hfun D ũ x) ∧
      (∀ S : ℝ, (∀ x, Hfun D ũ S ≤ Hfun D ũ x) →
        BddBelow {x : ℝ | x ≤ S ∧ Hfun D ũ x ≤ (D.K : EReal) + Hfun D ũ S} ∧
        lowerThreshold (Hfun D ũ) D.K S ≤ S ∧
        ∀ x, InvACOE D ũ (sSPolicy (lowerThreshold (Hfun D ũ) D.K S) S) x) ∧
      ∀ s' S' : ℝ → ℝ,
        (∀ β ∈ Set.Ico (0 : ℝ) 1, alphaStar D < (β : EReal) →
          s' β ≤ S' β ∧
          IsDiscOptimal (inventoryMDP D)
            (Policy.ofStationary (sSPolicy (s' β) (S' β)) (measurable_sSPolicy _ _)) β) →
        (∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ sS : ℝ × ℝ,
          Tendsto (fun k => (s' (α (ψ (ψ' k))), S' (α (ψ (ψ' k))))) atTop (𝓝 sS)) ∧
        ∀ ψ' : ℕ → ℕ, StrictMono ψ' → ∀ sS : ℝ × ℝ,
          Tendsto (fun k => (s' (α (ψ (ψ' k))), S' (α (ψ (ψ' k))))) atTop (𝓝 sS) →
          sS.1 ≤ sS.2 ∧ ∀ x, InvACOE D ũ (sSPolicy sS.1 sS.2) x := by
  obtain ⟨hcm, hker, hLc, hLconv, hLnn, hLco, hDint, hgrow⟩ := inventory_basic D
  have hLnn' : ∀ y, 0 ≤ Lf D y := hLnn
  have hα0I : α 0 ∈ Set.Ico (0 : ℝ) 1 := hα.1 0
  obtain ⟨b, U, Ub, hb, hUm, hUbm, hUf, hUbf, hUbint, hUUb, hU, hmb, hthr⟩ :=
    inventory_uniform_bounds D (α 0) hα0I hα0
  have hαI : ∀ n, α n ∈ Set.Ico (α 0) 1 := fun n => ⟨hα.2.1 (Nat.zero_le n), (hα.1 n).2⟩
  obtain ⟨hfinn, hequi⟩ := uRel_equicontinuous D α hα hα0
  have hEC : AssumptionEC (inventoryMDP D) α := by
    refine ⟨⟨hfinn, hequi⟩, U, hUm, hUf, fun n x => hU (α n) (hαI n) x, fun x a => ?_⟩
    rw [hker x a U hUm]
    exact ne_top_of_le_ne_top (hUbint (x + a)) (lintegral_mono fun d => hUUb _ _ (by simp))
  refine ⟨hEC, ?_⟩
  obtain ⟨ψ, hψ, ℓ, hℓ, hℓt, hfin, hpt, hunif, hcont, hKc⟩ :=
    inventory_relvalue_subseq D α hα hα0
  obtain ⟨hw, hwt⟩ := inventory_wLower_tendsto D α hα hα0
  have hℓw : ℓ = wLower (inventoryMDP D) := tendsto_nhds_unique hℓt (hwt.comp hψ.tendsto_atTop)
  subst hℓw
  refine ⟨ψ, hψ, ?_⟩
  dsimp only
  set ũ := uTilde (inventoryMDP D) (α ∘ ψ) with hũdef
  set w := wLower (inventoryMDP D) with hwdef
  obtain ⟨hI, hfam⟩ := inventory_acoe_limit_policy D α hα hα0 ψ hψ w hw hℓt ũ hfin hcont hunif

  have hex : ∀ β : ℝ, ∃ p : ℝ × ℝ, β ∈ Set.Ico (0 : ℝ) 1 → alphaStar D < (β : EReal) →
      p.1 ≤ p.2 ∧ IsDiscOptimal (inventoryMDP D)
        (Policy.ofStationary (sSPolicy p.1 p.2) (measurable_sSPolicy _ _)) β := by
    intro β
    by_cases h : β ∈ Set.Ico (0 : ℝ) 1 ∧ alphaStar D < (β : EReal)
    · obtain ⟨-, -, -, -, s, S, hsS, hopt⟩ := inventory_discounted_structure D β h.1 h.2
      exact ⟨(s, S), fun _ _ => ⟨hsS, hopt⟩⟩
    · exact ⟨(0, 0), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose p hp using hex
  obtain ⟨⟨ψ', hψ', sS, hsS⟩, hlim⟩ :=
    hfam (fun β => (p β).1) (fun β => (p β).2) (fun β h1 h2 => hp β h1 h2)
  obtain ⟨hsSle, hACOE⟩ := hlim ψ' hψ' sS hsS

  have hũU : ∀ x, ũ x ≤ U x := fun x => le_of_tendsto' (hpt x) (fun k => hU _ (hαI _) x)
  have hũm : Measurable ũ := by
    have : ũ = fun x => ENNReal.ofReal (ũ x).toReal :=
      funext fun x => (ENNReal.ofReal_toReal (hfin x)).symm
    rw [this]; exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hdomU : ∀ z w' : ℝ, |z - w'| ≤ 1 → ũ z ≤ Ub w' := fun z w' h => (hũU z).trans (hUUb z w' h)
  have hJ : ∀ y, ∫⁻ d, ũ (y - d) ∂D.μ ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top (hUbint y) (lintegral_mono fun d => hdomU _ _ (by simp))
  have hJc : Continuous (Jf D ũ) := Jf_cont D ũ hũm hcont hfin Ub hUbm hUbf hUbint hdomU
  have hHc : Continuous (Hr D ũ) := by
    unfold Hr; exact ((continuous_const.mul continuous_id).add hLc).add hJc
  have hHfun := hfun_eq D ũ hJ
  have hHtoReal : (fun x => (Hfun D ũ x).toReal) = Hr D ũ := by
    funext x; rw [hHfun]; exact EReal.toReal_coe _

  set Wr := w.toReal with hWr
  have hval := val_eq D ũ hũm hker hLnn' hJ
  have hLHS : ∀ x, w + ũ x = ENNReal.ofReal (Wr + (ũ x).toReal) := by
    intro x
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hw, ENNReal.ofReal_toReal (hfin x)]
  have hIr : ∀ x (a : ℝ≥0), Wr + (ũ x).toReal ≤ Phi D ũ x a := by
    intro x a
    have h := hI x a
    rw [hval x a, hLHS x] at h
    exact (ENNReal.ofReal_le_ofReal_iff (Phi_nonneg D ũ hLnn' x a)).1 h
  have hEq_of : ∀ (ϕ : ℝ → ℝ≥0) (x : ℝ),
      w + ũ x = (inventoryMDP D).cost x (ϕ x) + ∫⁻ y, ũ y ∂((inventoryMDP D).q (x, ϕ x)) →
      Wr + (ũ x).toReal = Phi D ũ x (ϕ x) := by
    intro ϕ x h
    rw [hval x (ϕ x), hLHS x] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (Phi_nonneg D ũ hLnn' x _)).1 h
  have hEnn_of : ∀ (ϕ : ℝ → ℝ≥0) (x : ℝ), Wr + (ũ x).toReal = Phi D ũ x (ϕ x) →
      w + ũ x = (inventoryMDP D).cost x (ϕ x) + ∫⁻ y, ũ y ∂((inventoryMDP D).q (x, ϕ x)) := by
    intro ϕ x h
    rw [hval x (ϕ x), hLHS x, h]; rfl
  have hEr : ∀ x, Wr + (ũ x).toReal = Phi D ũ x (sSPolicy sS.1 sS.2 x) :=
    fun x => hEq_of _ x (hACOE x)
  have hinv_of : ∀ (ϕ : ℝ → ℝ≥0) (x : ℝ), Wr + (ũ x).toReal = Phi D ũ x (ϕ x) →
      InvACOE D ũ ϕ x := fun ϕ x h =>
    (inv_iff D ũ ϕ x hw (hfin x) hJ).2 (triple_of D ũ Wr ϕ x (hIr x) h)

  set C0 := D.K + Hr D ũ sS.2 - Wr with hC0
  have hũlow : ∀ z, z < sS.1 → (ũ z).toReal = C0 - D.cbar * z := by
    intro z hz
    have h := hEr z
    have hpos : 0 < sS.2 - z := by linarith
    unfold Phi sSPolicy at h
    simp only [hz, if_true, Real.toNNReal_pos.2 hpos, Real.coe_toNNReal _ hpos.le,
      mul_one] at h
    have e : z + (sS.2 - z) = sS.2 := by ring
    rw [e] at h
    rw [hC0]; linarith
  have hũhigh : ∀ z, sS.1 ≤ z → Lf D z - Wr ≤ (ũ z).toReal := by
    intro z hz
    have h := hEr z
    unfold Phi sSPolicy at h
    simp only [not_lt.2 hz, if_false, lt_irrefl, NNReal.coe_zero, add_zero, mul_zero,
      zero_add] at h
    unfold Hr at h
    have : 0 ≤ Jf D ũ z := ENNReal.toReal_nonneg
    linarith
  have hJeq := Jf_eq_integral D ũ hũm hfin
  have hint := integrable_shift D ũ hũm hJ
  have hDnn : ∀ᵐ d ∂D.μ, 0 ≤ d := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
    rw [this]; exact D.demand_nonneg
  have hJlow : ∀ y, y < sS.1 → C0 - D.cbar * y ≤ Jf D ũ y := by
    intro y hy
    rw [hJeq]
    have h1 : ∫ _d, (C0 - D.cbar * y) ∂D.μ = C0 - D.cbar * y := by simp
    rw [← h1]
    refine integral_mono_ae (integrable_const _) (hint y) ?_
    filter_upwards [hDnn] with d hd
    rw [hũlow (y - d) (by linarith)]
    have := D.cbar_pos
    nlinarith

  have hcoc := cocompact_eq_atBot_atTop (α := ℝ)
  have hLtop : Tendsto (Lf D) atTop atTop := hLco.mono_left (by rw [hcoc]; exact le_sup_right)
  have hLbot : Tendsto (Lf D) atBot atTop := hLco.mono_left (by rw [hcoc]; exact le_sup_left)
  have hHco : Tendsto (Hr D ũ) (cocompact ℝ) atTop := by
    rw [hcoc]
    refine tendsto_sup.2 ⟨?_, ?_⟩
    · refine tendsto_atTop_mono' atBot ?_ (tendsto_atTop_add_const_right _ C0 hLbot)
      filter_upwards [Iio_mem_atBot sS.1] with y hy
      have := hJlow y hy
      unfold Hr; linarith
    · refine tendsto_atTop_mono (fun y => ?_) (tendsto_id.const_mul_atTop D.cbar_pos)
      have h1 := hLnn' y
      have h2 : 0 ≤ Jf D ũ y := ENNReal.toReal_nonneg
      unfold Hr; simp only [id]; linarith
  have hũco : Tendsto (fun x => (ũ x).toReal) (cocompact ℝ) atTop := by
    rw [hcoc]
    refine tendsto_sup.2 ⟨?_, ?_⟩
    · have ht : Tendsto (fun y : ℝ => C0 - D.cbar * y) atBot atTop := by
        have := tendsto_atTop_add_const_left atBot C0
          (tendsto_neg_atBot_atTop.const_mul_atTop D.cbar_pos)
        exact this.congr fun y => by ring
      refine tendsto_atTop_mono' atBot ?_ ht
      filter_upwards [Iio_mem_atBot sS.1] with y hy
      rw [hũlow y hy]
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-Wr) hLtop)
      filter_upwards [Ici_mem_atTop sS.1] with y hy
      have := hũhigh y hy
      linarith

  have hKH : KConvex D.K (Hr D ũ) := by
    have hJK : KConvex D.K (Jf D ũ) := by
      have := KConvex_integral D D.K (fun x => (ũ x).toReal) hKc hint
      have e : Jf D ũ = fun y => ∫ d, (ũ (y - d)).toReal ∂D.μ := funext hJeq
      rw [e]; exact this
    have hconv : ConvexOn ℝ Set.univ (fun y => D.cbar * y + Lf D y) := by
      refine ⟨convex_univ, fun x _ y _ a b' ha hb hab => ?_⟩
      have := hLconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [smul_eq_mul] at this ⊢
      unfold Lf at *
      nlinarith
    have := KConvex_add_convex D.K (Jf D ũ) _ hJK hconv
    have e : Hr D ũ = fun x => Jf D ũ x + (D.cbar * x + Lf D x) := by
      funext x; unfold Hr; ring
    rw [e]; exact this

  have hmin_iff : ∀ S, (∀ x, Hfun D ũ S ≤ Hfun D ũ x) ↔ ∀ x, Hr D ũ S ≤ Hr D ũ x := by
    intro S; rw [hHfun]; simp only [EReal.coe_le_coe_iff]
  have hset : ∀ S, {x : ℝ | x ≤ S ∧ Hfun D ũ x ≤ (D.K : EReal) + Hfun D ũ S} =
      {x : ℝ | x ≤ S ∧ Hr D ũ x ≤ D.K + Hr D ũ S} := by
    intro S; ext x; rw [hHfun]; simp only [Set.mem_setOf_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  refine ⟨hfin, hpt, hunif, hw, fun x => by rw [hHfun]; exact EReal.coe_ne_top _, ?_, ?_, hKc,
    hcont, infCompact_of _ hcont hũco, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, measurable_sSPolicy _ _, fun x => hinv_of _ x (hEr x)⟩
  · intro ϕ hϕ hinv x
    have heq : ∀ x, w + ũ x = (inventoryMDP D).cost x (ϕ x) +
        ∫⁻ y, ũ y ∂((inventoryMDP D).q (x, ϕ x)) :=
      fun x => hEnn_of ϕ x ((inv_iff D ũ ϕ x hw (hfin x) hJ).1 (hinv x)).1
    have h3 := avgCost_stationary_le_of_super (inventoryMDP D) hcm ϕ hϕ ũ hũm w
      (fun x => (heq x).symm.le) x (hfin x)
    have h5 : ∀ π, w ≤ avgCost (inventoryMDP D) π x :=
      fun π => (limsup_vDisc_le_avgCost (inventoryMDP D) hcm π x).2
    exact le_antisymm (h3.trans (le_iInf h5)) (iInf_le _ _)
  · rw [hHtoReal]; exact hKH
  · rw [hHtoReal]; exact hHc
  · rw [hHtoReal]; exact infCompact_of _ hHc hHco
  · obtain ⟨S0, hS0⟩ := hHc.exists_forall_le hHco
    exact ⟨S0, (hmin_iff S0).2 hS0⟩
  · intro S hS
    have hS' := (hmin_iff S).1 hS
    obtain ⟨h1, h2, h3, h4, h5⟩ := KConvex_sS D.K D.K_nonneg (Hr D ũ) hKH hHc hHco S hS'
    have hlt : lowerThreshold (Hfun D ũ) D.K S = sInf {x : ℝ | x ≤ S ∧ Hr D ũ x ≤ D.K + Hr D ũ S} := by
      unfold lowerThreshold; rw [hset S]
    refine ⟨by rw [hset S]; exact h1, by rw [hlt]; exact h2, fun x => ?_⟩
    rw [hlt]
    refine hinv_of _ x (le_antisymm (hIr x _) ?_)
    calc Phi D ũ x (sSPolicy _ S x) ≤ Phi D ũ x (sSPolicy sS.1 sS.2 x) :=
          sS_min D ũ _ S h2 hS' h4 h5 x _
      _ = Wr + (ũ x).toReal := (hEr x).symm
  · intro s' S' hopt
    obtain ⟨hex', hlim'⟩ := hfam s' S' hopt
    refine ⟨hex', fun ψ'' hψ'' sS' hsS' => ?_⟩
    obtain ⟨hle', hA'⟩ := hlim' ψ'' hψ'' sS' hsS'
    exact ⟨hle', fun x => hinv_of _ x (hEq_of _ x (hA' x))⟩
