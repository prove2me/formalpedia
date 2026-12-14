-- Prove2me | solution 1 for FalconerPath.starting_pair_available_pullback
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:32.07847+00:00
-- url     : https://prove2.me/submissions/25758d84-8219-4d8d-b558-34014e1a1334

import Definitions.hex_49.hex_fe.Def_FalconerPath_defs
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set MeasureTheory Filter FalconerPath NormedSpace
open scoped ENNReal NNReal Topology

private lemma normalized_distance {m : ℕ} (v w : Space m) (hw : ‖normalize w‖ = 1) :
    ‖v‖ * dist (normalize v) (normalize w) ≤ 2 * dist v w := by
  have h : dist (‖w‖ • normalize w) (‖v‖ • normalize w) ≤ dist v w := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, hw, mul_one, Real.norm_eq_abs,
      dist_comm v w, dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  rw [norm_smul_normalize] at h
  calc
    _ = dist (‖v‖ • normalize v) (‖v‖ • normalize w) := by
      rw [dist_smul₀, Real.norm_of_nonneg (norm_nonneg _)]
    _ ≤ 2 * dist v w := by
      rw [norm_smul_normalize, two_mul]
      exact (dist_triangle _ w _).trans (add_le_add le_rfl h)

private lemma radial_projection {d m : ℕ} (P : Space d →L[ℝ] Space m)
    (x y : Space d) (hxy : P y ≠ P x) :
    normalize (P (radial x y)) = radial (P x) (P y) ∧
      dist (P y) (P x) = dist y x * ‖P (radial x y)‖ := by
  have h : dist y x • P (radial x y) = P y - P x := by
    rw [← map_smul, dist_eq_norm]
    change P (‖y - x‖ • normalize (y - x)) = _
    rw [norm_smul_normalize, map_sub]
  have hyx : y ≠ x := fun he => hxy (congrArg P he)
  constructor
  · change _ = normalize (P y - P x)
    rw [← h, normalize_smul_of_pos (dist_pos.mpr hyx)]
  · rw [dist_eq_norm (P y), ← h, norm_smul, Real.norm_of_nonneg dist_nonneg]

private lemma projected_cap_dist {d m : ℕ} (P : Space d →L[ℝ] Space m)
    {R a D u : ℝ} (hR : 0 < R) (ha : 0 < a) (hD : 4 * R * ‖P‖ < D * a)
    (hu : 0 < u) {x y z w : Space d}
    (hy : dist y x ≤ R ∧ a ≤ dist (P y) (P x)) (hz : a ≤ dist (P z) (P x))
    (hyw : radial x y ∈ Metric.ball w u) (hzw : radial x z ∈ Metric.ball w u) :
    dist (radial (P x) (P y)) (radial (P x) (P z)) < D * u := by
  have hzx := dist_pos.mp (ha.trans_le hz)
  obtain ⟨hyn, hyd⟩ := radial_projection P x y (dist_pos.mp (ha.trans_le hy.2))
  have hzn := (radial_projection P x z hzx).1
  have hunit : ‖normalize (P (radial x z))‖ = 1 := by
    rw [hzn]
    exact norm_normalize (sub_ne_zero.mpr hzx)
  have hdist : dist (radial x y) (radial x z) ≤ u + u :=
    (dist_triangle_right _ _ w).trans
      (add_le_add (Metric.mem_ball.mp hyw).le (Metric.mem_ball.mp hzw).le)
  have hnorm := normalized_distance (P (radial x y)) (P (radial x z)) hunit
  rw [hyn, hzn] at hnorm
  apply lt_of_mul_lt_mul_left _ ha.le
  calc
    _ ≤ dist (P y) (P x) * dist (radial (P x) (P y)) (radial (P x) (P z)) :=
      mul_le_mul_of_nonneg_right hy.2 dist_nonneg
    _ ≤ R * (2 * (‖P‖ * (u + u))) := by
      rw [hyd, mul_assoc]
      exact mul_le_mul hy.1 (hnorm.trans (mul_le_mul_of_nonneg_left
        ((P.dist_le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _)))
        (by norm_num))) (by positivity) hR.le
    _ = 4 * R * ‖P‖ * u := by ring
    _ < D * a * u := mul_lt_mul_of_pos_right hD hu
    _ = a * (D * u) := by ring

private lemma radial_measurable {n : ℕ} (x : Space n) : Measurable (radial x) := by
  have h : Measurable (fun y : Space n => y - x) := measurable_id.sub measurable_const
  exact h.norm.inv.smul h

private lemma cap_pull {d m : ℕ} (P : Space d →L[ℝ] Space m)
    {R a D q K K' δ : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hD : 4 * R * ‖P‖ < D * a) (h1 : 1 ≤ D) (hq : 0 ≤ q)
    (hK : 1 ≤ K) (hK' : K * D ^ q ≤ K') (x : Space d)
    (μ : Measure (Space d)) (hμ : μ univ ≤ 1)
    (hxy : ∀ᵐ y ∂μ, dist y x ≤ R ∧ a ≤ dist (P y) (P x))
    (hc : capBound (μ.map (radial (P x) ∘ P)) q K δ) :
    capBound (μ.map (radial x)) q K' δ := by
  intro w _ u hu hδ _
  have hd : 0 < D := zero_lt_one.trans_le h1
  have hdu := mul_le_mul_of_nonneg_right h1 hu.le
  rw [one_mul] at hdu
  rw [Measure.map_apply (radial_measurable x) Metric.isOpen_ball.measurableSet]
  refine le_trans (b := ENNReal.ofReal (K * (D * u) ^ q)) ?_ ?_
  · by_cases hs : D * u ≤ 1
    · let T := {y : Space d | dist y x ≤ R ∧ a ≤ dist (P y) (P x)}
      have ht : μ Tᶜ = 0 := hxy
      rw [← measure_inter_conull ht]
      rcases (radial x ⁻¹' Metric.ball w u ∩ T).eq_empty_or_nonempty with hem | ⟨z, hzw, hz⟩
      · rw [hem, measure_empty]
        exact bot_le
      have hz' : radial (P x) (P z) ∈ unitSphere m := by
        rw [unitSphere, Metric.mem_sphere, dist_zero_right]
        exact norm_normalize (sub_ne_zero.mpr (dist_pos.mp (ha.trans_le hz.2)))
      have hcap := hc _ hz' _ (mul_pos hd hu) (hδ.trans hdu) hs
      rw [Measure.map_apply ((radial_measurable _).comp P.measurable)
        Metric.isOpen_ball.measurableSet] at hcap
      refine (measure_mono ?_).trans hcap
      rintro y ⟨hyw, hy⟩
      change radial (P x) (P y) ∈ Metric.ball (radial (P x) (P z)) (D * u)
      apply Metric.mem_ball.mpr
      exact projected_cap_dist P hR ha hD hu (x := x) (y := y) (z := z) (w := w)
        hy hz.2 hyw hzw
    · refine ((measure_mono (subset_univ _)).trans hμ).trans (ENNReal.one_le_ofReal.mpr ?_)
      exact one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow (le_of_not_ge hs) hq)
  · apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hd.le hu.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hu.le _)

private lemma support_pair_ae {d m : ℕ} (P : Space d →L[ℝ] Space m)
    (μ : Measure (Space d)) :
    ∀ᵐ x ∂μ, x ∈ μ.support ∧ P x ∈ (μ.map P).support := by
  have h : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  have hp : ∀ᵐ v ∂μ.map P, v ∈ (μ.map P).support := Measure.support_mem_ae
  exact h.and (ae_of_ae_map P.measurable.aemeasurable hp)

private lemma fibers_pull {d m : ℕ} (P : Space d →L[ℝ] Space m)
    (ν ρ : Measure (Space d)) [IsProbabilityMeasure ρ]
    {L a D q K K' δ : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hνL : ν.support ⊆ Metric.closedBall 0 L) (hρL : ρ.support ⊆ Metric.closedBall 0 L)
    (hsep : ∀ x ∈ (ν.map P).support, ∀ y ∈ (ρ.map P).support, a ≤ dist x y)
    (hD : 4 * (2 * L) * ‖P‖ < D * a) (h1 : 1 ≤ D) (hq : 0 ≤ q)
    (hK : 1 ≤ K) (hK' : K * D ^ q ≤ K')
    (F : Space m → Set (Space m)) (hF : ∀ v, MeasurableSet (F v))
    (hc : ∀ᵐ v ∂ν.map P, capBound (((ρ.map P).restrict (F v)).map (radial v)) q K δ) :
    ∀ᵐ x ∂ν, capBound ((ρ.restrict (P ⁻¹' F (P x))).map (radial x)) q K' δ := by
  filter_upwards [support_pair_ae P ν, ae_of_ae_map P.measurable.aemeasurable hc]
    with x hx hcx
  rw [Measure.restrict_map P.measurable (hF (P x)),
    Measure.map_map (radial_measurable (P x)) P.measurable] at hcx
  refine cap_pull P (by positivity) ha hD h1 hq hK hK' x
    (ρ.restrict (P ⁻¹' F (P x))) ?_ ?_ hcx
  · exact (Measure.restrict_le_self univ).trans prob_le_one
  · apply ae_restrict_of_ae
    filter_upwards [support_pair_ae P ρ] with y hy
    constructor
    · rw [two_mul]
      exact (dist_triangle_right y x 0).trans
        (add_le_add (Metric.mem_closedBall.mp (hρL hy.1)) (Metric.mem_closedBall.mp (hνL hx.1)))
    · rw [dist_comm]
      exact hsep (P x) hx.2 (P y) hy.2

theorem solution {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    (P : Space d →L[ℝ] Space m) (hP : OrthogonalSurjection P)
    (ν ρ : Measure (Space d)) (hν : Probability ν) (hρ : Probability ρ)
    (hsep : HasBoundedSeparated ν ρ)
    (hprojsep : HasBoundedSeparated (Measure.map P ν) (Measure.map P ρ))
    (G : ℕ → PairSet m) (hG : ∀ N, MeasurableSet (G N))
    (q : ℝ) (hq : 0 ≤ q) (hav : Available (Measure.map P ν) (Measure.map P ρ) G q) :
    Available ν ρ (fun N => (fun z : Space d × Space d => (P z.1,P z.2)) ⁻¹' G N) q := by
  -- The operator norm and projected separation suffice for any continuous linear map.
  clear hm hmd hP
  let _ : IsProbabilityMeasure ν := ⟨hν⟩
  let _ : IsProbabilityMeasure ρ := ⟨hρ⟩
  obtain ⟨L, _, hL, _, hνL, hρL, _⟩ := hsep
  obtain ⟨_, a, _, ha, _, _, hp⟩ := hprojsep
  let D := 1 + 4 * (2 * L) * ‖P‖ / a
  have h1 : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD : 4 * (2 * L) * ‖P‖ < D * a := by
    apply (div_lt_iff₀ ha).mp
    exact lt_add_of_pos_left _ zero_lt_one
  intro e he
  have he2 := half_pos he
  obtain ⟨c, C, hc, hC, N₀, havN⟩ := hav (e / 2) he2
  have hlim : Tendsto (fun N => (scale N) ^ (e / 2)) atTop atTop :=
    (tendsto_rpow_atTop he2).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hlim (D ^ q)
  refine ⟨c, C, hc, hC, max N₀ N₁, ?_⟩
  intro N hN
  obtain ⟨hN0, hN1⟩ := max_le_iff.mp hN
  obtain ⟨B, hB, hBG, hmass, hf, hr⟩ := havN N hN0
  have hK : 1 ≤ (scale N) ^ (e / 2) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) he2.le
  have hK' : (scale N) ^ (e / 2) * D ^ q ≤ (scale N) ^ e := by
    calc
      _ ≤ (scale N) ^ (e / 2) * (scale N) ^ (e / 2) :=
        mul_le_mul_of_nonneg_left (hN₁ N hN1) (zero_le_one.trans hK)
      _ = _ := by rw [← Real.rpow_add (by unfold scale; positivity), add_halves]
  have hQ := P.measurable.prodMap P.measurable
  refine ⟨Prod.map P P ⁻¹' B, hB.preimage hQ, preimage_mono hBG, ?_, ?_⟩
  · rw [Measure.map_prod_map ν ρ P.measurable P.measurable, Measure.map_apply hQ hB] at hmass
    exact hmass
  · have hrem := (hG N).diff hB
    constructor
    · exact fibers_pull P ν ρ hL ha hνL hρL hp hD h1 hq hK hK'
        (firstFiber (G N \ B))
        (fun v => hrem.preimage (measurable_const (a := v) |>.prodMk measurable_id)) hf
    · have hp' : ∀ y ∈ (ρ.map P).support, ∀ x ∈ (ν.map P).support, a ≤ dist y x := by
        intro y hy x hx
        rw [dist_comm]
        exact hp x hx y hy
      exact fibers_pull P ρ ν hL ha hρL hνL hp' hD h1 hq hK hK'
        (secondFiber (G N \ B))
        (fun v => hrem.preimage (measurable_id.prodMk (measurable_const (a := v)))) hr
