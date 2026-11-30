-- Prove2me | solution 1 for PeskirShiryaev.SharpInequalities.jump_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:41.188337+00:00
-- url     : https://prove2.me/submissions/d8aa9962-1110-4982-83f4-26843ed5a026

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
import Mathlib
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace JEaux
noncomputable section

def kap (u r : ℝ) : ℝ := if r ≤ u then r else u + 1

lemma measurable_kap (u : ℝ) : Measurable (kap u) := by
  unfold kap
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_id
    measurable_const

lemma kap_comp {u u' : ℝ} (h : u ≤ u') (r : ℝ) : kap u (kap u' r) = kap u r := by
  unfold kap
  split_ifs <;> first | rfl | (exfalso; linarith)

def G (φ ψ : ℝ → ℝ) (u r : ℝ) : ℝ := if u < r then φ u else ψ r

def F (x : ℝ) (φ ψ : ℝ → ℝ) (t r : ℝ) : ℝ := if t < 1 then x else G φ ψ (t - 1) r

lemma measurable_G {φ ψ : ℝ → ℝ} (hψm : Measurable ψ) (u : ℝ) : Measurable (G φ ψ u) := by
  unfold G
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const hψm

lemma measurable_F (x : ℝ) {φ ψ : ℝ → ℝ} (hψm : Measurable ψ) (t : ℝ) :
    Measurable (F x φ ψ t) := by
  unfold F
  by_cases ht : t < 1
  · simp only [ht, if_true]; exact measurable_const
  · simp only [ht, if_false]; exact measurable_G hψm _

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {φ ψ : ℝ → ℝ}

lemma integrable_G (hψi : Integrable ψ ν) (hψm : Measurable ψ) (u : ℝ) :
    Integrable (G φ ψ u) ν := by
  refine Integrable.mono' ((integrable_const (|φ u|)).add hψi.abs)
    (measurable_G hψm u).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  simp only [G, Real.norm_eq_abs, Pi.add_apply]
  split_ifs
  · linarith [abs_nonneg (ψ r)]
  · linarith [abs_nonneg (φ u)]

lemma integrable_F (x : ℝ) (hψi : Integrable ψ ν) (hψm : Measurable ψ) (t : ℝ) :
    Integrable (F x φ ψ t) ν := by
  unfold F
  by_cases ht : t < 1
  · simp only [ht, if_true]; exact integrable_const _
  · simp only [ht, if_false]; exact integrable_G hψi hψm _

lemma key (hψi : Integrable ψ ν) (hψm : Measurable ψ)
    (hmart : ∀ u, 0 ≤ u → ∫ r in Set.Ioi u, ψ r ∂ν = φ u * ν.real (Set.Ioi u))
    {u u' : ℝ} (hu : 0 ≤ u) (huu : u ≤ u') {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ r in kap u ⁻¹' B, G φ ψ u r ∂ν = ∫ r in kap u ⁻¹' B, G φ ψ u' r ∂ν := by
  have h1 : Set.EqOn (G φ ψ u) (G φ ψ u') (Set.Iic u ∩ B) := by
    intro r hr
    have : r ≤ u := hr.1
    simp only [G]
    rw [if_neg (by linarith), if_neg (by linarith)]
  have hmI : MeasurableSet (Set.Iic u ∩ B) := measurableSet_Iic.inter hB
  by_cases hb : u + 1 ∈ B
  · have hset : kap u ⁻¹' B = (Set.Iic u ∩ B) ∪ Set.Ioi u := by
      ext r
      simp only [Set.mem_preimage, kap, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic,
        Set.mem_Ioi]
      by_cases h : r ≤ u
      · simp only [h, if_true, true_and]
        constructor
        · intro h'; exact Or.inl h'
        · rintro (h' | h'); exact h'; exact absurd h (not_le.2 h')
      · simp only [h, if_false, false_and, false_or]
        exact ⟨fun _ => not_le.1 h, fun _ => hb⟩
    have hdisj : Disjoint (Set.Iic u ∩ B) (Set.Ioi u) :=
      Set.disjoint_left.2 fun r h1 h2 => not_lt.2 h1.1 (show u < r from h2)
    rw [hset, setIntegral_union hdisj measurableSet_Ioi (integrable_G hψi hψm u).integrableOn
      (integrable_G hψi hψm u).integrableOn,
      setIntegral_union hdisj measurableSet_Ioi (integrable_G hψi hψm u').integrableOn
      (integrable_G hψi hψm u').integrableOn]
    congr 1
    · exact setIntegral_congr_fun hmI h1
    · have e1 : ∫ r in Set.Ioi u, G φ ψ u r ∂ν = φ u * ν.real (Set.Ioi u) := by
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => φ u)
          (fun r hr => by simp only [G]; rw [if_pos (show u < r from hr)])]
        rw [setIntegral_const]; simp [smul_eq_mul, mul_comm]
      have e2 : ∫ r in Set.Ioi u, G φ ψ u' r ∂ν = φ u * ν.real (Set.Ioi u) := by
        have hsplit : Set.Ioi u = Set.Ioc u u' ∪ Set.Ioi u' :=
          (Set.Ioc_union_Ioi_eq_Ioi huu).symm
        have hd2 : Disjoint (Set.Ioc u u') (Set.Ioi u') := Set.Ioc_disjoint_Ioi le_rfl
        have hpsi : ∫ r in Set.Ioi u, ψ r ∂ν
            = ∫ r in Set.Ioc u u', ψ r ∂ν + ∫ r in Set.Ioi u', ψ r ∂ν := by
          conv_lhs => rw [hsplit]
          exact setIntegral_union hd2 measurableSet_Ioi hψi.integrableOn hψi.integrableOn
        rw [hsplit, setIntegral_union hd2 measurableSet_Ioi
          (integrable_G hψi hψm u').integrableOn (integrable_G hψi hψm u').integrableOn]
        rw [setIntegral_congr_fun measurableSet_Ioc (g := ψ)
          (fun r hr => by simp [G, not_lt.2 (hr.2 : r ≤ u')])]
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => φ u')
          (fun r hr => by simp only [G]; rw [if_pos (show u' < r from hr)])]
        rw [setIntegral_const]
        rw [hmart u hu, hmart u' (hu.trans huu)] at hpsi
        rw [← hsplit]
        simp only [smul_eq_mul]
        linarith
      rw [e1, e2]
  · have hset : kap u ⁻¹' B = Set.Iic u ∩ B := by
      ext r
      simp only [Set.mem_preimage, kap, Set.mem_inter_iff, Set.mem_Iic]
      by_cases h : r ≤ u
      · simp [h]
      · simp only [h, if_false, false_and, iff_false]; exact hb
    rw [hset]; exact setIntegral_congr_fun hmI h1

def emb : ℝ → (ℝ≥0 → ℝ) := fun r _ => r

lemma measurable_emb : Measurable emb := measurable_pi_lambda _ (fun _ => measurable_id)

def filt : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) where
  seq t := MeasurableSpace.comap (fun ω : ℝ≥0 → ℝ => kap ((t : ℝ) - 1) (ω 0)) inferInstance
  mono' s t hst := by
    have hst' : (s : ℝ) - 1 ≤ (t : ℝ) - 1 := by
      have : (s : ℝ) ≤ t := hst
      linarith
    have : (fun ω : ℝ≥0 → ℝ => kap ((s : ℝ) - 1) (ω 0))
        = kap ((s : ℝ) - 1) ∘ (fun ω : ℝ≥0 → ℝ => kap ((t : ℝ) - 1) (ω 0)) := by
      funext ω; simp only [Function.comp, kap_comp hst']
    simp only
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_kap _).comap_le
  le' t := ((measurable_kap _).comp (measurable_pi_apply 0)).comap_le

def Zp (x : ℝ) (φ ψ : ℝ → ℝ) (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : ℝ := F x φ ψ t (ω 0)

lemma adapted_Zp (x : ℝ) {φ ψ : ℝ → ℝ} (hψm : Measurable ψ) (t : ℝ≥0) :
    Measurable[filt t] (Zp x φ ψ t) := by
  by_cases ht : (t : ℝ) < 1
  · have : Zp x φ ψ t = fun _ => x := by funext ω; simp [Zp, F, ht]
    rw [this]; exact measurable_const
  · let u : ℝ := (t : ℝ) - 1
    let H : ℝ → ℝ := fun v => if v ≤ u then ψ v else φ u
    have hH : Measurable H :=
      Measurable.ite (measurableSet_le measurable_id measurable_const) hψm measurable_const
    have : Zp x φ ψ t = H ∘ (fun ω : ℝ≥0 → ℝ => kap u (ω 0)) := by
      funext ω
      simp only [Zp, F, ht, if_false, Function.comp, H, G, kap, u]
      by_cases h : ω 0 ≤ (t : ℝ) - 1
      · have h2 : ¬ ((t : ℝ) - 1 < ω 0) := not_lt.2 h
        simp only [h, h2, if_true, if_false]
      · have h2 : (t : ℝ) - 1 < ω 0 := not_le.1 h
        have h3 : ¬ ((t : ℝ) - 1 + 1 ≤ (t : ℝ) - 1) := by linarith
        simp only [h, h2, h3, if_true, if_false]
    rw [this]
    exact hH.comp (comap_measurable _)

section paths
variable {x : ℝ} {φ ψ : ℝ → ℝ} (hx : 0 ≤ x) (hφc : Continuous φ) (hφm : Monotone φ)
  (hφ0 : x ≤ φ 0) (hψ0 : ∀ r, 0 ≤ ψ r) (hψφ : ∀ r, 0 < r → ψ r ≤ φ r)
include hx hφm hφ0 hψ0 hψφ in
lemma bound_F {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    0 ≤ F x φ ψ t r ∧ F x φ ψ t r ≤ φ r := by
  unfold F G
  split_ifs with h1 h2
  · exact ⟨hx, hφ0.trans (hφm hr.le)⟩
  · have h0 : φ 0 ≤ φ (t - 1) := hφm (by linarith)
    exact ⟨by linarith, hφm h2.le⟩
  · exact ⟨hψ0 r, hψφ r hr⟩

lemma contc : Continuous (fun s : ℝ≥0 => ((s : ℝ) - 1)) :=
  NNReal.continuous_coe.sub continuous_const

include hφc in
lemma rc_F (r : ℝ) (t : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => F x φ ψ s r) (Set.Ici t) t := by
  by_cases ht : (t : ℝ) < 1
  · have hev : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ) < 1 :=
      (NNReal.continuous_coe.tendsto t).eventually (gt_mem_nhds ht)
    refine ((continuousAt_const (y := x)).congr ?_).continuousWithinAt
    filter_upwards [hev] with s hs
    simp [F, hs]
  · by_cases hr : (t : ℝ) - 1 < r
    · have hev : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ) - 1 < r :=
        (contc.tendsto t).eventually (gt_mem_nhds hr)
      have hc : ContinuousWithinAt (fun s : ℝ≥0 => φ ((s : ℝ) - 1)) (Set.Ici t) t :=
        (hφc.comp contc).continuousWithinAt
      refine hc.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs'
        have : (t : ℝ) ≤ s := hs'
        have h1 : ¬ ((s : ℝ) < 1) := by linarith
        simp [F, G, h1, hs]
      · simp [F, G, ht, hr]
    · refine (continuousWithinAt_const (b := ψ r)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs'
        have : (t : ℝ) ≤ s := hs'
        have h1 : ¬ ((s : ℝ) < 1) := by linarith
        have h2 : ¬ ((s : ℝ) - 1 < r) := by linarith
        simp [F, G, h1, h2]
      · simp [F, G, ht, hr]

include hφc in
lemma ll_F {r : ℝ} (hr0 : 0 < r) (t : ℝ≥0) :
    ∃ a : ℝ, Tendsto (fun s : ℝ≥0 => F x φ ψ s r) (𝓝[<] t) (𝓝 a) := by
  by_cases ht : (t : ℝ) ≤ 1
  · refine ⟨x, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : (s : ℝ) < t := hs
    have h1 : (s : ℝ) < 1 := by linarith
    simp [F, h1]
  · have hev1 : ∀ᶠ s : ℝ≥0 in 𝓝 t, (1 : ℝ) < s :=
      (NNReal.continuous_coe.tendsto t).eventually (lt_mem_nhds (not_le.1 ht))
    by_cases hr : (t : ℝ) - 1 ≤ r
    · refine ⟨φ ((t : ℝ) - 1), ?_⟩
      have hc : Tendsto (fun s : ℝ≥0 => φ ((s : ℝ) - 1)) (𝓝[<] t) (𝓝 (φ ((t : ℝ) - 1))) :=
        ((hφc.comp contc).tendsto t).mono_left nhdsWithin_le_nhds
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev1] with s hs h1
      have : (s : ℝ) < t := hs
      have h1' : ¬ ((s : ℝ) < 1) := by linarith
      have h2 : (s : ℝ) - 1 < r := by linarith
      simp [F, G, h1', h2]
    · refine ⟨ψ r, tendsto_const_nhds.congr' ?_⟩
      have hev2 : ∀ᶠ s : ℝ≥0 in 𝓝 t, r < (s : ℝ) - 1 :=
        (contc.tendsto t).eventually (lt_mem_nhds (not_le.1 hr))
      filter_upwards [nhdsWithin_le_nhds hev2] with s hs
      have h1' : ¬ ((s : ℝ) < 1) := by linarith
      have h2 : ¬ ((s : ℝ) - 1 < r) := by linarith
      simp [F, G, h1', h2]

lemma tl_F {r : ℝ} (hr0 : 0 < r) :
    Tendsto (fun s : ℝ≥0 => F x φ ψ s r) atTop (𝓝 (ψ r)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Real.toNNReal (r + 1))] with s hs
  have : r + 1 ≤ (s : ℝ) := Real.toNNReal_le_iff_le_coe.1 hs
  have h1' : ¬ ((s : ℝ) < 1) := by linarith
  have h2 : ¬ ((s : ℝ) - 1 < r) := by linarith
  simp [F, G, h1', h2]

include hx hφc hφm hφ0 hψ0 hψφ in
lemma sup_F {r : ℝ} (hr0 : 0 < r) :
    (⨆ t : ℝ≥0, ⨆ (_ : 0 < t), ENNReal.ofReal (F x φ ψ t r)) = ENNReal.ofReal (φ r) := by
  apply le_antisymm
  · exact iSup₂_le fun t _ => ENNReal.ofReal_le_ofReal
      (bound_F hx hφm hφ0 hψ0 hψφ hr0 t.2).2
  · have hT : Tendsto (fun u => ENNReal.ofReal (φ u)) (𝓝[<] r) (𝓝 (ENNReal.ofReal (φ r))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((hφc.tendsto r).mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsLT hr0] with u hu
    have hu0 : 0 < u := hu.1
    let t : ℝ≥0 := ⟨u + 1, by linarith⟩
    have htpos : 0 < t := by
      show (0 : ℝ) < u + 1
      linarith
    refine le_iSup₂_of_le t htpos (le_of_eq ?_)
    have h1' : ¬ ((t : ℝ) < 1) := by show ¬ (u + 1 < 1); linarith
    have hur : u < r := hu.2
    have h3 : (t : ℝ) - 1 = u := by show u + 1 - 1 = u; ring
    simp only [F, G, h1', if_false, h3, hur, if_true]
end paths

lemma measurable_cost (k : PeskirShiryaev.SharpInequalities.LogCost) :
    Measurable (PeskirShiryaev.SharpInequalities.logarithmicCost k) := by
  cases k
  · show Measurable (fun y : ℝ => y * Real.log y)
    exact measurable_id.mul Real.measurable_log
  · show Measurable (fun y : ℝ => y * max (Real.log y) 0)
    exact measurable_id.mul (Real.measurable_log.max measurable_const)

end
end JEaux

open PeskirShiryaev.SharpInequalities JEaux

theorem solution (x : ℝ) (hx : 0 ≤ x) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Iic 0) = 0) (φ ψ : ℝ → ℝ) (hφc : Continuous φ) (hφm : Monotone φ)
    (hφ0 : x ≤ φ 0) (hψm : Measurable ψ) (hψ0 : ∀ r, 0 ≤ ψ r)
    (hψφ : ∀ r, 0 < r → ψ r ≤ φ r) (hφi : Integrable φ ν)
    (hmart : ∀ u, 0 ≤ u → ∫ r in Set.Ioi u, ψ r ∂ν = φ u * ν.real (Set.Ioi u)) :
    ∃ (Q : Measure (ℝ≥0 → ℝ))
      (𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (L : (ℝ≥0 → ℝ) → ℝ),
      IsProbabilityMeasure Q ∧ IsUICadlagSubmartingale Q 𝒢 Z x ∧
      AEMeasurable L Q ∧ (∀ᵐ ω ∂Q, Tendsto (fun t => Z t ω) atTop (𝓝 (L ω))) ∧
      (∀ k, costExpectation Q k L = costExpectation ν k ψ) ∧
      fullMaximumExpectation Q Z = ((∫ r, φ r ∂ν : ℝ) : EReal) := by
  have hpos : ∀ᵐ r ∂ν, 0 < r := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext a; simp
    rw [this]; exact hν
  have hψi : Integrable ψ ν := by
    refine Integrable.mono' hφi hψm.aestronglyMeasurable ?_
    filter_upwards [hpos] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 r)]; exact hψφ r hr
  have hφnn : 0 ≤ᵐ[ν] φ := by
    filter_upwards [hpos] with r hr
    exact hx.trans (hφ0.trans (hφm hr.le))
  set Q : Measure (ℝ≥0 → ℝ) := ν.map emb with hQdef
  have hQ : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map measurable_emb.aemeasurable
  have hev : Measurable (fun ω : ℝ≥0 → ℝ => ω 0) := measurable_pi_apply 0
  have hposQ : ∀ᵐ ω ∂Q, 0 < ω 0 := by
    rw [hQdef, ae_map_iff measurable_emb.aemeasurable (measurableSet_lt measurable_const hev)]
    exact hpos
  have hmeasZ : ∀ t, Measurable (Zp x φ ψ t) := fun t =>
    (adapted_Zp x hψm t).mono (filt.le t) le_rfl
  have hintZ : ∀ t, Integrable (Zp x φ ψ t) Q := fun t =>
    (integrable_map_measure (hmeasZ t).aestronglyMeasurable measurable_emb.aemeasurable).2
      (integrable_F x hψi hψm t)
  have htrans : ∀ (t : ℝ≥0) (S : Set ℝ), MeasurableSet S →
      ∫ ω in (fun ω : ℝ≥0 → ℝ => ω 0) ⁻¹' S, Zp x φ ψ t ω ∂Q = ∫ r in S, F x φ ψ t r ∂ν := by
    intro t S hS
    rw [hQdef, setIntegral_map (hev hS) (hmeasZ t).aestronglyMeasurable
      measurable_emb.aemeasurable]
    rfl
  have hG0 : ∫ r, G φ ψ 0 r ∂ν = φ 0 := by
    rw [integral_congr_ae (g := fun _ => φ 0)]
    · simp
    · filter_upwards [hpos] with r hr
      simp [G, hr]
  have hFge : ∀ t : ℝ≥0, x ≤ ∫ r, F x φ ψ t r ∂ν := by
    intro t
    by_cases ht : (t : ℝ) < 1
    · simp [F, ht]
    · have : F x φ ψ t = G φ ψ ((t : ℝ) - 1) := by funext r; simp [F, ht]
      rw [this]
      have hk := key (φ := φ) hψi hψm hmart (le_refl (0 : ℝ))
        (show (0 : ℝ) ≤ (t : ℝ) - 1 by linarith) (B := Set.univ) MeasurableSet.univ
      simp only [Set.preimage_univ, Measure.restrict_univ] at hk
      rw [hG0] at hk
      rw [← hk]; exact hφ0
  have hsub : Submartingale (Zp x φ ψ) filt Q := by
    refine submartingale_of_setIntegral_le (fun t => (adapted_Zp x hψm t).stronglyMeasurable)
      hintZ ?_
    intro s t hst A hA
    obtain ⟨B, hB, rfl⟩ := hA
    have hst' : (s : ℝ) ≤ t := hst
    have e : (fun ω : ℝ≥0 → ℝ => kap ((s : ℝ) - 1) (ω 0)) ⁻¹' B
        = (fun ω : ℝ≥0 → ℝ => ω 0) ⁻¹' (kap ((s : ℝ) - 1) ⁻¹' B) := rfl
    rw [e, htrans s _ (measurable_kap _ hB), htrans t _ (measurable_kap _ hB)]
    by_cases hs : (s : ℝ) < 1
    · have hFs : F x φ ψ s = fun _ => x := by funext r; simp [F, hs]
      rw [hFs]
      by_cases hb : (s : ℝ) - 1 + 1 ∈ B
      · have hfull : ν.restrict (kap ((s : ℝ) - 1) ⁻¹' B) = ν := by
          apply Measure.restrict_eq_self_of_ae_mem
          filter_upwards [hpos] with r hr
          have : ¬ (r ≤ (s : ℝ) - 1) := by linarith
          simp only [Set.mem_preimage, kap, this, if_false]; exact hb
        rw [hfull]; simpa using hFge t
      · have hnull : ν (kap ((s : ℝ) - 1) ⁻¹' B) = 0 := by
          refine measure_mono_null (fun r hr => ?_) hν
          simp only [Set.mem_preimage, kap] at hr
          by_cases h : r ≤ (s : ℝ) - 1
          · show r ≤ 0; linarith
          · rw [if_neg h] at hr; exact absurd hr hb
        rw [setIntegral_measure_zero _ hnull, setIntegral_measure_zero _ hnull]
    · have ht : ¬ ((t : ℝ) < 1) := by linarith
      have hFs : F x φ ψ s = G φ ψ ((s : ℝ) - 1) := by funext r; simp [F, hs]
      have hFt : F x φ ψ t = G φ ψ ((t : ℝ) - 1) := by funext r; simp [F, ht]
      rw [hFs, hFt]
      exact le_of_eq (key hψi hψm hmart (by linarith) (by linarith) hB)
  have hbd : ∀ t, ∀ᵐ ω ∂Q, ‖Zp x φ ψ t ω‖ ≤ ‖φ (ω 0)‖ := by
    intro t
    filter_upwards [hposQ] with ω hω
    have hb := bound_F hx hφm hφ0 hψ0 hψφ hω t.2
    change ‖F x φ ψ t (ω 0)‖ ≤ ‖φ (ω 0)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_le.2 ⟨by linarith [hb.1, hb.2], hb.2⟩).trans (le_abs_self _)
  have hUc : UniformIntegrable (fun _ : ℝ≥0 => fun ω : ℝ≥0 → ℝ => φ (ω 0)) 1 Q :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 ((integrable_map_measure
        (hφc.measurable.comp hev).aestronglyMeasurable measurable_emb.aemeasurable).2 hφi))
  have hUI : UniformIntegrable (Zp x φ ψ) 1 Q := by
    refine ⟨fun t => (hmeasZ t).aestronglyMeasurable, ?_, ?_⟩
    · intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := hUc.2.1 hε
      refine ⟨δ, hδ, fun i S hS hμS => (eLpNorm_mono_ae ?_).trans (hδ' i S hS hμS)⟩
      filter_upwards [hbd i] with ω hω
      by_cases h : ω ∈ S
      · simp only [Set.indicator_of_mem h]; exact hω
      · simp [Set.indicator_of_notMem h]
    · obtain ⟨C, hC⟩ := hUc.2.2
      exact ⟨C, fun i => (eLpNorm_mono_ae (hbd i)).trans (hC i)⟩
  refine ⟨Q, filt, Zp x φ ψ, fun ω => ψ (ω 0), hQ, ⟨hsub, hUI, ?_⟩,
    (hψm.comp hev).aemeasurable, ?_, ?_, ?_⟩
  · filter_upwards [hposQ] with ω hω
    refine ⟨by simp [Zp, F], fun t => (bound_F hx hφm hφ0 hψ0 hψφ hω t.2).1,
      fun t => rc_F hφc (ω 0) t, fun t _ => ll_F hφc hω t⟩
  · filter_upwards [hposQ] with ω hω
    exact tl_F hω
  · intro k
    unfold costExpectation
    congr 2
    rw [hQdef, lintegral_map _ measurable_emb]
    · rfl
    · exact ENNReal.measurable_ofReal.comp
        (((measurable_cost k).comp (hψm.comp hev)).add_const _)
  · unfold fullMaximumExpectation
    have h1 : ∫⁻ ω, (⨆ t : ℝ≥0, ⨆ (_ : 0 < t), ENNReal.ofReal (Zp x φ ψ t ω)) ∂Q
        = ∫⁻ ω, ENNReal.ofReal (φ (ω 0)) ∂Q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hposQ] with ω hω
      exact sup_F hx hφc hφm hφ0 hψ0 hψφ hω
    rw [h1, hQdef, lintegral_map (f := fun ω : ℝ≥0 → ℝ => ENNReal.ofReal (φ (ω 0)))
      (ENNReal.measurable_ofReal.comp (hφc.measurable.comp hev)) measurable_emb]
    change ((∫⁻ r, ENNReal.ofReal (φ r) ∂ν : ℝ≥0∞) : EReal) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hφi hφnn, EReal.coe_ennreal_ofReal,
      max_eq_left (by exact_mod_cast integral_nonneg_of_ae hφnn)]
