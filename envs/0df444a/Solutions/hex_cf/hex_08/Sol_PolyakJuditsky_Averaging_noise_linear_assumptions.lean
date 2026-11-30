-- Prove2me | solution 1 for PolyakJuditsky.Averaging.noise_linear_assumptions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:18:33.94105+00:00
-- url     : https://prove2.me/submissions/3021e5f5-ab4c-493e-94b7-bd224d3b41b5

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions
open MeasureTheory ProbabilityTheory Filter Topology
namespace PJ_F4
theorem tim_add {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) (X Y : ℕ → Ω → ℝ) (a b : ℝ)
    (hX : TendstoInMeasure P X atTop (fun _ => a)) (hY : TendstoInMeasure P Y atTop (fun _ => b)) :
    TendstoInMeasure P (fun t ω => X t ω + Y t ω) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have h := (hX (ε / 2) (by positivity)).add (hY (ε / 2) (by positivity))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun t => bot_le) (fun t => ?_)
  refine le_trans (measure_mono (fun ω hω => ?_)) (measure_union_le _ _)
  simp only [Set.mem_setOf_eq, Set.mem_union, Real.dist_eq] at hω ⊢
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  have h1 := abs_add_le (X t ω - a) (Y t ω - b)
  have h2 : X t ω + Y t ω - (a + b) = (X t ω - a) + (Y t ω - b) := by ring
  rw [h2] at hω
  linarith [hc.1, hc.2]
theorem tim_const_mul {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) (X : ℕ → Ω → ℝ) (a c : ℝ)
    (hX : TendstoInMeasure P X atTop (fun _ => a)) :
    TendstoInMeasure P (fun t ω => c * X t ω) atTop (fun _ => c * a) := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  have hc1 : 0 < |c| + 1 := by positivity
  have h := hX (ε / (|c| + 1)) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun t => bot_le) (fun t => ?_)
  refine measure_mono (fun ω hω => ?_)
  simp only [Set.mem_setOf_eq, Real.dist_eq] at hω ⊢
  rw [div_le_iff₀ hc1]
  have h2 : c * X t ω - c * a = c * (X t ω - a) := by ring
  rw [h2, abs_mul] at hω
  nlinarith [abs_nonneg (X t ω - a), abs_nonneg c]
theorem tim_dom {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) (X Z : ℕ → Ω → ℝ) (κ η : ℝ)
    (hZ : TendstoInMeasure P Z atTop (fun _ => κ)) (hle : ∀ t, ∀ᵐ ω ∂P, |X t ω| ≤ Z t ω)
    (hκ : κ < η) : Tendsto (fun t => P {ω | η ≤ |X t ω|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hZ
  have h := hZ (η - κ) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun t => bot_le) (fun t => ?_)
  refine measure_mono_ae ?_
  filter_upwards [hle t] with ω h1 h2
  have h2' : η ≤ |X t ω| := h2
  show η - κ ≤ dist (Z t ω) κ
  rw [Real.dist_eq]
  have := le_abs_self (Z t ω - κ)
  linarith
theorem condExp_lin2 {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) (m : MeasurableSpace Ω)
    (f g : Ω → ℝ) (hf : Integrable f P) (hg : Integrable g P) (a b : ℝ) :
    P[fun ω => a * f ω + b * g ω | m] =ᵐ[P] fun ω => a * P[f | m] ω + b * P[g | m] ω := by
  have e : (fun ω => a * f ω + b * g ω) = a • f + b • g := rfl
  rw [e]
  filter_upwards [condExp_add (hf.smul a) (hg.smul b) m, condExp_smul a f m, condExp_smul b g m]
    with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  rfl
theorem coord_sq_le {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) : v i ^ 2 ≤ ‖v‖ ^ 2 := by
  have h : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2
theorem lind_pt {N : ℕ} (u a b : EuclideanSpace ℝ (Fin N)) (hu : u = a + b) (C : ℝ) :
    (if C < ‖u‖ then ‖u‖ ^ 2 else 0) ≤ 2 * (if C / 2 < ‖a‖ then ‖a‖ ^ 2 else 0) + 4 * ‖b‖ ^ 2 := by
  have hs : ‖u‖ ≤ ‖a‖ + ‖b‖ := hu ▸ norm_add_le a b
  have hu0 := norm_nonneg u
  have ha0 := norm_nonneg a
  have hb0 := norm_nonneg b
  split_ifs with h1 h2
  · nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  · have h3 : ‖u‖ ≤ 2 * ‖b‖ := by push Not at h2; linarith
    nlinarith
  · nlinarith
  · nlinarith
theorem real_ineq (ε κ ai aj bi bj B2 : ℝ) (hε : 0 < ε) (hεκ : ε * κ = 1)
    (hi : bi ^ 2 ≤ B2) (hj : bj ^ 2 ≤ B2) (hκ : 0 ≤ κ) :
    |ai * bj + bi * aj + bi * bj| ≤ ε / 2 * (ai * ai) + ε / 2 * (aj * aj) + (κ + 1) * B2 := by
  have amgm : ∀ p q s : ℝ, s = 1 ∨ s = -1 → s * (p * q) ≤ ε / 2 * (p * p) + κ / 2 * q ^ 2 := by
    intro p q s hs
    have h := mul_nonneg hε.le (sq_nonneg (p - s * κ * q))
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have e1 : ε * (p - s * κ * q) ^ 2 = ε * (p * p) - 2 * s * (ε * κ) * (p * q)
        + (ε * κ) * κ * s ^ 2 * q ^ 2 := by ring
    rw [e1, hεκ, hs2] at h
    linarith
  have hκ1 : κ / 2 * bj ^ 2 ≤ κ / 2 * B2 := mul_le_mul_of_nonneg_left hj (by linarith)
  have hκ2 : κ / 2 * bi ^ 2 ≤ κ / 2 * B2 := mul_le_mul_of_nonneg_left hi (by linarith)
  rw [abs_le]
  constructor
  · have a1 := amgm ai bj (-1) (Or.inr rfl)
    have a2 := amgm aj bi (-1) (Or.inr rfl)
    nlinarith [sq_nonneg (bi + bj)]
  · have a1 := amgm ai bj 1 (Or.inl rfl)
    have a2 := amgm aj bi 1 (Or.inl rfl)
    nlinarith [sq_nonneg (bi - bj)]
theorem int_coord_mul {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (u v : Ω → EuclideanSpace ℝ (Fin N)) (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) (i j : Fin N) :
    Integrable (fun ω => u ω i * v ω j) P := by
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.1).1 hu
  have hv2 := (memLp_two_iff_integrable_sq_norm hv.1).1 hv
  have hc : ∀ k : Fin N, Measurable (fun w : EuclideanSpace ℝ (Fin N) => w k) := fun k => by fun_prop
  refine (hu2.add hv2).mono' (((hc i).comp hum).mul ((hc j).comp hvm)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, Function.comp_apply]
  have h1 := coord_sq_le (u ω) i
  have h2 := coord_sq_le (v ω) j
  rw [abs_mul]
  nlinarith [sq_abs (u ω i), sq_abs (v ω j), sq_nonneg (|u ω i| - |v ω j|)]
end PJ_F4
open PolyakJuditsky.Averaging PJ_F4 in
theorem solution {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ ξ0 : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ)
    (h33 : NoiseAssumption P ℱ x₀ γ R ξ ξ0 xstar S)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun t => saIterate x₀ γ R ξ t ω) atTop (𝓝 xstar)) :
    LinearNoiseAssumptions P ℱ ξ S := by
  obtain ⟨K₂, hK₂⟩ := h33.growth
  obtain ⟨δf, hδf, t₀, hrem⟩ := h33.remainder
  have hξm : ∀ t, Measurable (ξ t) := fun t => (h33.adapted t).mono (ℱ.le t) le_rfl
  have hξ0m : ∀ t, Measurable (ξ0 t) := fun t => (h33.adapted0 t).mono (ℱ.le t) le_rfl
  have hζL2 : ∀ t, MemLp (fun ω => ξ t ω - ξ0 t ω) 2 P := fun t => (h33.memLp t).sub (h33.memLp0 t)
  have hsq : ∀ t, Integrable (fun ω => ‖ξ t ω‖ ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq_norm (h33.memLp t).1).1 (h33.memLp t)
  have hsq0 : ∀ t, Integrable (fun ω => ‖ξ0 t ω‖ ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq_norm (h33.memLp0 t).1).1 (h33.memLp0 t)
  have hsqb : ∀ t, Integrable (fun ω => ‖ξ t ω - ξ0 t ω‖ ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq_norm (hζL2 t).1).1 (hζL2 t)
  set W : ℕ → Ω → ℝ := fun t => P[fun ω' => ‖ξ (t + 1) ω' - ξ0 (t + 1) ω'‖ ^ 2 | ℱ t] with hWdef
  have hWconv : ∀ᵐ ω ∂P, Tendsto (fun t => W t ω) atTop (𝓝 0) := by
    have h1 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ W t ω :=
      ae_all_iff.2 (fun t => condExp_nonneg (ae_of_all _ (fun _ => by positivity)))
    have h2 : ∀ᵐ ω ∂P, ∀ t, t₀ ≤ t → W t ω ≤ δf (saIterate x₀ γ R ξ t ω - xstar) := by
      refine ae_all_iff.2 (fun t => ?_)
      by_cases ht : t₀ ≤ t
      · filter_upwards [hrem t ht] with ω h _
        exact h
      · exact ae_of_all _ (fun ω h => absurd h ht)
    filter_upwards [h1, h2, hconv] with ω h1 h2 h3
    have h4 : Tendsto (fun t => saIterate x₀ γ R ξ t ω - xstar) atTop (𝓝 0) := by
      have := h3.sub_const xstar
      rwa [sub_self] at this
    have hd := hδf.comp h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall h1) (eventually_atTop.2 ⟨t₀, h2⟩)
  have hWtim : TendstoInMeasure P W atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae
      (fun t => (stronglyMeasurable_condExp.mono (ℱ.le t)).aestronglyMeasurable) hWconv
  refine ⟨h33.adapted, h33.memLp, h33.mds, ?_, ?_, ?_, h33.posDef⟩
  · 
    have hg := ae_all_iff.2 hK₂
    filter_upwards [hg, hconv] with ω hg hc
    obtain ⟨B, hB⟩ := hc.norm.bddAbove_range
    refine ⟨|K₂| * (1 + B ^ 2), fun t => ?_⟩
    have hb : ‖saIterate x₀ γ R ξ t ω‖ ≤ B := hB ⟨t, rfl⟩
    have h0 := norm_nonneg (saIterate x₀ γ R ξ t ω)
    have h5 : ‖saIterate x₀ γ R ξ t ω‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 hb 2
    have h6 := hg t
    have h7 : K₂ * (1 + ‖saIterate x₀ γ R ξ t ω‖ ^ 2) ≤ |K₂| * (1 + ‖saIterate x₀ γ R ξ t ω‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self K₂) (by positivity)
    have h8 : |K₂| * (1 + ‖saIterate x₀ γ R ξ t ω‖ ^ 2) ≤ |K₂| * (1 + B ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K₂)
    have h9 := sq_nonneg ‖R (saIterate x₀ γ R ξ t ω)‖
    linarith
  · 
    intro η hη δ hδ
    obtain ⟨C₀', hC₀'⟩ := h33.lindeberg0 (η / 4) (by positivity) δ hδ
    refine ⟨2 * C₀', fun C hC => ?_⟩
    refine le_trans (measure_mono_ae ?_) (hC₀' (C / 2) (by linarith))
    have hb : ∀ t, P[Set.indicator {ω' | C < ‖ξ (t + 1) ω'‖} (fun ω' => ‖ξ (t + 1) ω'‖ ^ 2) | ℱ t]
        ≤ᵐ[P] fun ω => 2 * P[Set.indicator {ω' | C / 2 < ‖ξ0 (t + 1) ω'‖}
          (fun ω' => ‖ξ0 (t + 1) ω'‖ ^ 2) | ℱ t] ω + 4 * W t ω := by
      intro t
      have hfC : Integrable (Set.indicator {ω' | C < ‖ξ (t + 1) ω'‖}
          (fun ω' => ‖ξ (t + 1) ω'‖ ^ 2)) P :=
        (hsq (t + 1)).indicator (measurableSet_lt measurable_const (hξm (t + 1)).norm)
      have hf0 : Integrable (Set.indicator {ω' | C / 2 < ‖ξ0 (t + 1) ω'‖}
          (fun ω' => ‖ξ0 (t + 1) ω'‖ ^ 2)) P :=
        (hsq0 (t + 1)).indicator (measurableSet_lt measurable_const (hξ0m (t + 1)).norm)
      have hgI : Integrable (fun ω => 2 * Set.indicator {ω' | C / 2 < ‖ξ0 (t + 1) ω'‖}
          (fun ω' => ‖ξ0 (t + 1) ω'‖ ^ 2) ω + 4 * ‖ξ (t + 1) ω - ξ0 (t + 1) ω‖ ^ 2) P :=
        (hf0.const_mul 2).add ((hsqb (t + 1)).const_mul 4)
      have hmono := condExp_mono (m := ℱ t) hfC hgI (ae_of_all _ (fun ω' => by
          simp only [Set.indicator_apply, Set.mem_setOf_eq]
          exact lind_pt _ _ _ (by abel) C))
      filter_upwards [hmono, condExp_lin2 P (ℱ t) _ _ hf0 (hsqb (t + 1)) 2 4] with ω h1 h2
      rw [h2] at h1
      exact h1
    filter_upwards [ae_all_iff.2 hb, hWconv] with ω hb hW hfreq
    change ∃ᶠ t in atTop, _ at hfreq
    show ∃ t, _
    have hev : ∀ᶠ t in atTop, 4 * W t ω < η / 2 := by
      have := hW.const_mul 4
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (by linarith))
    obtain ⟨t, h1, h2⟩ := (hfreq.and_eventually hev).exists
    exact ⟨t, by linarith [hb t]⟩
  · 
    intro i j
    set U : Fin N → ℕ → Ω → ℝ := fun k t =>
      P[fun ω' => ξ0 (t + 1) ω' k * ξ0 (t + 1) ω' k | ℱ t] with hUdef
    have hD : TendstoInMeasure P (fun t ω => P[fun ω' => ξ (t + 1) ω' i * ξ (t + 1) ω' j | ℱ t] ω
        - P[fun ω' => ξ0 (t + 1) ω' i * ξ0 (t + 1) ω' j | ℱ t] ω) atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_dist]
      intro η hη
      set s : ℝ := |S i i| + |S j j| + 1 with hs
      have hs0 : 0 < s := by positivity
      set ε : ℝ := η / s with hεdef
      have hε : 0 < ε := by positivity
      have hεs : ε * s = η := by rw [hεdef]; field_simp
      set κ : ℝ := ε⁻¹ with hκdef
      have hκ0 : 0 ≤ κ := by positivity
      have hεκ : ε * κ = 1 := mul_inv_cancel₀ hε.ne'
      have hZ := tim_add P _ _ _ _ (tim_add P _ _ _ _ (tim_const_mul P (U i) (S i i) (ε / 2) (h33.condCov0 i i))
        (tim_const_mul P (U j) (S j j) (ε / 2) (h33.condCov0 j j)))
        (tim_const_mul P W 0 (κ + 1) hWtim)
      have hlt : ε / 2 * S i i + ε / 2 * S j j + (κ + 1) * 0 < η := by
        have a1 : ε / 2 * S i i ≤ ε / 2 * |S i i| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        have a2 : ε / 2 * S j j ≤ ε / 2 * |S j j| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        have a3 : 0 ≤ ε * (|S i i| + |S j j|) := by positivity
        rw [hs] at hεs
        nlinarith
      have hle : ∀ t, ∀ᵐ ω ∂P, |P[fun ω' => ξ (t + 1) ω' i * ξ (t + 1) ω' j | ℱ t] ω
          - P[fun ω' => ξ0 (t + 1) ω' i * ξ0 (t + 1) ω' j | ℱ t] ω|
          ≤ ε / 2 * U i t ω + ε / 2 * U j t ω + (κ + 1) * W t ω := by
        intro t
        have hI1 := int_coord_mul P _ _ (hξm (t + 1)) (hξm (t + 1)) (h33.memLp (t + 1))
          (h33.memLp (t + 1)) i j
        have hI2 := int_coord_mul P _ _ (hξ0m (t + 1)) (hξ0m (t + 1)) (h33.memLp0 (t + 1))
          (h33.memLp0 (t + 1)) i j
        have hIi := int_coord_mul P _ _ (hξ0m (t + 1)) (hξ0m (t + 1)) (h33.memLp0 (t + 1))
          (h33.memLp0 (t + 1)) i i
        have hIj := int_coord_mul P _ _ (hξ0m (t + 1)) (hξ0m (t + 1)) (h33.memLp0 (t + 1))
          (h33.memLp0 (t + 1)) j j
        set e : Ω → ℝ := fun ω' => ξ (t + 1) ω' i * ξ (t + 1) ω' j
          - ξ0 (t + 1) ω' i * ξ0 (t + 1) ω' j with hedef
        have hIe : Integrable e P := hI1.sub hI2
        set g : Ω → ℝ := fun ω' => ε / 2 * (ξ0 (t + 1) ω' i * ξ0 (t + 1) ω' i)
          + ε / 2 * (ξ0 (t + 1) ω' j * ξ0 (t + 1) ω' j)
          + (κ + 1) * ‖ξ (t + 1) ω' - ξ0 (t + 1) ω'‖ ^ 2 with hgdef
        have hIg : Integrable g P :=
          ((hIi.const_mul _).add (hIj.const_mul _)).add ((hsqb (t + 1)).const_mul _)
        have hpt : ∀ ω', |e ω'| ≤ g ω' := by
          intro ω'
          have hbi := coord_sq_le (ξ (t + 1) ω' - ξ0 (t + 1) ω') i
          have hbj := coord_sq_le (ξ (t + 1) ω' - ξ0 (t + 1) ω') j
          simp only [PiLp.sub_apply] at hbi hbj
          have h := real_ineq ε κ (ξ0 (t + 1) ω' i) (ξ0 (t + 1) ω' j)
            (ξ (t + 1) ω' i - ξ0 (t + 1) ω' i) (ξ (t + 1) ω' j - ξ0 (t + 1) ω' j) _ hε hεκ hbi hbj hκ0
          have he : e ω' = ξ0 (t + 1) ω' i * (ξ (t + 1) ω' j - ξ0 (t + 1) ω' j)
              + (ξ (t + 1) ω' i - ξ0 (t + 1) ω' i) * ξ0 (t + 1) ω' j
              + (ξ (t + 1) ω' i - ξ0 (t + 1) ω' i) * (ξ (t + 1) ω' j - ξ0 (t + 1) ω' j) := by
            simp only [hedef]; ring
          rw [he]
          exact h
        have hm1 := condExp_mono (m := ℱ t) hIe hIg (ae_of_all _ (fun ω' => (le_abs_self _).trans (hpt ω')))
        have hm2 := condExp_mono (m := ℱ t) hIe.neg hIg
          (ae_of_all _ (fun ω' => (neg_le_abs _).trans (hpt ω')))
        have hgl : P[g | ℱ t] =ᵐ[P] fun ω => ε / 2 * U i t ω + ε / 2 * U j t ω + (κ + 1) * W t ω := by
          have e1 : g = fun ω' => 1 * (ε / 2 * (ξ0 (t + 1) ω' i * ξ0 (t + 1) ω' i)
              + ε / 2 * (ξ0 (t + 1) ω' j * ξ0 (t + 1) ω' j))
              + (κ + 1) * ‖ξ (t + 1) ω' - ξ0 (t + 1) ω'‖ ^ 2 := by
            funext ω'; simp only [hgdef]; ring
          rw [e1]
          have hIij : Integrable (fun ω' => ε / 2 * (ξ0 (t + 1) ω' i * ξ0 (t + 1) ω' i)
              + ε / 2 * (ξ0 (t + 1) ω' j * ξ0 (t + 1) ω' j)) P := (hIi.const_mul _).add (hIj.const_mul _)
          filter_upwards [condExp_lin2 P (ℱ t) _ _ hIij
            (hsqb (t + 1)) 1 (κ + 1), condExp_lin2 P (ℱ t) _ _ hIi hIj (ε / 2) (ε / 2)] with ω h1 h2
          rw [h1, one_mul]
          simp only [hUdef, hWdef]
          rw [← h2]
        filter_upwards [hm1, hm2, hgl, condExp_sub hI1 hI2 (ℱ t), condExp_neg e (ℱ t)]
          with ω h1 h2 h3 h4 h5
        rw [h3] at h1 h2
        rw [h5] at h2
        have h6 : P[e | ℱ t] ω = P[fun ω' => ξ (t + 1) ω' i * ξ (t + 1) ω' j | ℱ t] ω
            - P[fun ω' => ξ0 (t + 1) ω' i * ξ0 (t + 1) ω' j | ℱ t] ω := h4
        rw [← h6]
        simp only [Pi.neg_apply] at h2
        exact abs_le.2 ⟨by linarith, h1⟩
      have := tim_dom P _ _ _ η hZ hle hlt
      simpa [Real.dist_eq] using this
    have := tim_add P _ _ _ _ hD (h33.condCov0 i j)
    simp only [zero_add, sub_add_cancel] at this
    exact this
