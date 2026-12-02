-- Prove2me | solution 1 for LefebvreVariations.minkowski_hlawka_unimodular_ball
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T19:25:18.583441+00:00
-- url     : https://prove2.me/submissions/4f090613-19a8-4ac0-a555-760044606340

import Mathlib

set_option autoImplicit false
open scoped BigOperators

section MHHelpers

private noncomputable def zVec {d : ℕ} (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (x i : ℝ))

private lemma zVec_apply {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    zVec x i = (x i : ℝ) := rfl

private lemma zVec_neg {d : ℕ} (x : Fin d → ℤ) :
    zVec (-x) = -zVec x := by
  ext i; simp [zVec_apply]

private lemma zVec_smul_int {d : ℕ} (k : ℤ) (x : Fin d → ℤ) :
    zVec (fun i => k * x i) = (k : ℝ) • zVec x := by
  ext i; simp [zVec_apply]

private lemma norm_zVec_ge_one {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0) :
    (1 : ℝ) ≤ ‖zVec x‖ := by
  have hex : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    have : 1 ≤ |x i| := Int.one_le_abs hi
    exact_mod_cast this
  have h2 : |(x i : ℝ)| ≤ ‖zVec x‖ := by
    simpa [zVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (zVec x) i
  linarith

private noncomputable def zBall (d : ℕ) (r : ℝ) : Finset (Fin d → ℤ) :=
  let M : ℤ := ⌈max r 0⌉ + 1
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-M) M)).filter (fun x => ‖zVec x‖ < r)

private lemma mem_zBall {d : ℕ} {r : ℝ} {x : Fin d → ℤ} :
    x ∈ zBall d r ↔ ‖zVec x‖ < r := by
  unfold zBall
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hlt i
  have hle : |(x i : ℝ)| ≤ ‖zVec x‖ := by
    simpa [zVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (zVec x) i
  have hlti : |(x i : ℝ)| < r := lt_of_le_of_lt hle hlt
  have hrm : r ≤ (⌈max r 0⌉ : ℝ) := (le_max_left r 0).trans (Int.le_ceil _)
  have i1 : -(⌈max r 0⌉ + 1 : ℤ) < x i := by
    exact_mod_cast (by linarith [(abs_lt.mp hlti).1] : -((⌈max r 0⌉ : ℝ) + 1) < (x i : ℝ))
  have i2 : x i < ⌈max r 0⌉ + 1 := by
    exact_mod_cast (by linarith [(abs_lt.mp hlti).2] : (x i : ℝ) < (⌈max r 0⌉ : ℝ) + 1)
  omega

private lemma volume_ball_real_eq {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      r ^ d * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h => by
      have := congrArg (fun v => v ⟨0, hd⟩) h
      simp at this⟩⟩
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.addHaar_ball MeasureTheory.volume 0 hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr d)]

private lemma volume_unitCube {d : ℕ} (x : Fin d → ℤ) :
    MeasureTheory.volume {y : EuclideanSpace ℝ (Fin d) | ∀ i, (x i : ℝ) ≤ y i ∧ y i < (x i : ℝ) + 1} = 1 := by
  have hmp : MeasureTheory.MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) :=
    PiLp.volume_preserving_ofLp (ι := Fin d)
  let S : Set (Fin d → ℝ) := Set.univ.pi (fun i => Set.Ico (x i : ℝ) ((x i : ℝ) + 1))
  have hpre : {y : EuclideanSpace ℝ (Fin d) | ∀ i, (x i : ℝ) ≤ y i ∧ y i < (x i : ℝ) + 1} = WithLp.ofLp ⁻¹' S := by
    ext y; simp [S, Set.mem_Ico]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private lemma zBall_card_bounds {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    ((zBall d r).card : ℝ) ≤
      (r + Real.sqrt d) ^ d * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
    (Real.sqrt d < r →
      (r - Real.sqrt d) ^ d * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        ((zBall d r).card : ℝ)) := by
  let C : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun x => {y | ∀ i, (x i : ℝ) ≤ y i ∧ y i < (x i : ℝ) + 1}
  have hmp : MeasureTheory.MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) :=
    PiLp.volume_preserving_ofLp (ι := Fin d)
  have hCmeas : ∀ x, MeasurableSet (C x) := by
    intro x
    have hpre : C x = WithLp.ofLp ⁻¹' Set.univ.pi (fun i => Set.Ico (x i : ℝ) ((x i : ℝ) + 1)) := by
      ext y; simp [C, Set.mem_Ico]
    rw [hpre]
    exact hmp.measurable (MeasurableSet.univ_pi (fun _ => measurableSet_Ico))
  have hCdisj : Pairwise fun x₁ x₂ => Disjoint (C x₁) (C x₂) := by
    intro x₁ x₂ hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    apply hne; ext i
    have h1 := hy1 i; have h2 := hy2 i
    have i1 : x₁ i < x₂ i + 1 := by exact_mod_cast (by linarith : (x₁ i : ℝ) < (x₂ i : ℝ) + 1)
    have i2 : x₂ i < x₁ i + 1 := by exact_mod_cast (by linarith : (x₂ i : ℝ) < (x₁ i : ℝ) + 1)
    omega
  have hCdist : ∀ x y, y ∈ C x → ‖y - zVec x‖ ≤ Real.sqrt d := by
    intro x y hy
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ i : Fin d, ‖(y - zVec x) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := hy i
          rw [PiLp.sub_apply, zVec_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          nlinarith
      _ = d := by simp
  have hvolU : MeasureTheory.volume (⋃ x ∈ zBall d r, C x) = ((zBall d r).card : ENNReal) := by
    rw [MeasureTheory.measure_biUnion_finset (fun x₁ _ x₂ _ hne => hCdisj hne) (fun x _ => hCmeas x)]
    simp [C, volume_unitCube]
  have hfin_ball : ∀ R : ℝ, MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≠ ⊤ :=
    fun R => MeasureTheory.measure_ball_lt_top.ne
  constructor
  · have hsub : (⋃ x ∈ zBall d r, C x) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + Real.sqrt d) := by
      intro y hy
      rw [Set.mem_iUnion₂] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      rw [Metric.mem_ball, dist_zero_right]
      have hxlt : ‖zVec x‖ < r := mem_zBall.mp hx
      have hdiff := hCdist x y hyx
      calc ‖y‖ = ‖(y - zVec x) + zVec x‖ := by abel_nf
        _ ≤ ‖y - zVec x‖ + ‖zVec x‖ := norm_add_le _ _
        _ < Real.sqrt d + r := by linarith
        _ = r + Real.sqrt d := add_comm _ _
    have hle : MeasureTheory.volume (⋃ x ∈ zBall d r, C x) ≤
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + Real.sqrt d)) :=
      MeasureTheory.volume.mono hsub
    rw [hvolU] at hle
    have hreal : ((zBall d r).card : ℝ) ≤
        MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + Real.sqrt d)) := by
      rw [MeasureTheory.measureReal_def]
      have := ENNReal.toReal_mono (hfin_ball (r + Real.sqrt d)) hle
      simpa using this
    rwa [volume_ball_real_eq hd (by positivity)] at hreal
  · intro hgt
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r - Real.sqrt d) ⊆ (⋃ x ∈ zBall d r, C x) := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      let x : Fin d → ℤ := fun i => ⌊y i⌋
      have hyx : y ∈ C x := fun i => ⟨Int.floor_le (y i), Int.lt_floor_add_one (y i)⟩
      have hdiff := hCdist x y hyx
      have hxlt : ‖zVec x‖ < r := by
        calc ‖zVec x‖ = ‖y - (y - zVec x)‖ := by abel_nf
          _ ≤ ‖y‖ + ‖y - zVec x‖ := norm_sub_le _ _
          _ < (r - Real.sqrt d) + Real.sqrt d := by linarith
          _ = r := by ring
      exact Set.mem_biUnion (mem_zBall.mpr hxlt) hyx
    have hle : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r - Real.sqrt d)) ≤
        MeasureTheory.volume (⋃ x ∈ zBall d r, C x) :=
      MeasureTheory.volume.mono hsub
    rw [hvolU] at hle
    have hreal : MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r - Real.sqrt d)) ≤
        ((zBall d r).card : ℝ) := by
      rw [MeasureTheory.measureReal_def]
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
      simpa using this
    rwa [volume_ball_real_eq hd (by linarith)] at hreal

private lemma tendsto_zBall_card_div {d : ℕ} (hd : 0 < d) (k : ℕ) (hk : 0 < k) :
    Filter.Tendsto
      (fun R : ℝ => ((zBall d (R / (k : ℝ))).card : ℝ) / R ^ d)
      Filter.atTop
      (nhds (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (k : ℝ) ^ d)) := by
  set V := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlo : Filter.Tendsto (fun R : ℝ => ((1 / (k : ℝ) - Real.sqrt d / R) ^ d) * V)
      Filter.atTop (nhds (V / (k : ℝ) ^ d)) := by
    have h1 : Filter.Tendsto (fun R : ℝ => (1 / (k : ℝ) - Real.sqrt d / R) ^ d * V)
        Filter.atTop (nhds ((1 / (k : ℝ) - 0) ^ d * V)) :=
      (((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)).pow d).mul
        tendsto_const_nhds)
    simpa [div_pow, one_div, mul_comm, div_eq_mul_inv] using h1
  have hhi : Filter.Tendsto (fun R : ℝ => ((1 / (k : ℝ) + Real.sqrt d / R) ^ d) * V)
      Filter.atTop (nhds (V / (k : ℝ) ^ d)) := by
    have h1 : Filter.Tendsto (fun R : ℝ => (1 / (k : ℝ) + Real.sqrt d / R) ^ d * V)
        Filter.atTop (nhds ((1 / (k : ℝ) + 0) ^ d * V)) :=
      (((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)).pow d).mul
        tendsto_const_nhds)
    simpa [div_pow, one_div, mul_comm, div_eq_mul_inv] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop ((k : ℝ) * Real.sqrt d + 1)] with R hR
    have hRpos : 0 < R := by linarith [mul_nonneg hkpos.le (Real.sqrt_nonneg d)]
    have hRkpos : 0 < R / (k : ℝ) := div_pos hRpos hkpos
    have hgt : Real.sqrt d < R / (k : ℝ) := by
      rw [lt_div_iff₀ hkpos]; linarith
    have hbd := (zBall_card_bounds hd hRkpos).2 hgt
    have heq : (1 / (k : ℝ) - Real.sqrt d / R) ^ d = (R / (k : ℝ) - Real.sqrt d) ^ d / R ^ d := by
      rw [← div_pow]; congr 1; field_simp
    rw [heq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hbd (pow_nonneg hRpos.le d)
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    have hRkpos : 0 < R / (k : ℝ) := div_pos hRpos hkpos
    have hbd := (zBall_card_bounds hd hRkpos).1
    have heq : (1 / (k : ℝ) + Real.sqrt d / R) ^ d = (R / (k : ℝ) + Real.sqrt d) ^ d / R ^ d := by
      rw [← div_pow]; congr 1; field_simp
    rw [heq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hbd (pow_nonneg hRpos.le d)

private lemma euler_finite_bound {d : ℕ} (hd : 0 < d) (Q : ℕ) :
    (∏ q ∈ (Finset.Icc 1 Q).filter Nat.Prime, (1 - (1 : ℝ) / (q : ℝ) ^ d)) *
      (∑ n ∈ Finset.range Q, (1 : ℝ) / ((n + 1 : ℝ) ^ d)) ≤ 1 := by
  set S := (Finset.Icc 1 Q).filter Nat.Prime
  have hPnonneg : 0 ≤ ∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ) ^ d) := by
    refine Finset.prod_nonneg fun q hq => ?_
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le
    have hle1 : (1 : ℝ) / (q : ℝ) ^ d ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hq1) (by positivity)
    linarith
  have hprod_le :
      (∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ) ^ d)) *
        (∏ q ∈ S, ∑ e ∈ Finset.range (Q + 1), ((1 : ℝ) / (q : ℝ) ^ d) ^ e) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_one (fun q hq => ?_) (fun q hq => ?_)
    · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le
      have hle1 : (1 : ℝ) / (q : ℝ) ^ d ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hq1) (by positivity)
      exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => by positivity)
    · set x : ℝ := (1 : ℝ) / (q : ℝ) ^ d
      have hgeom : (∑ e ∈ Finset.range (Q + 1), x ^ e) * (1 - x) = 1 - x ^ (Q + 1) := by
        linarith [geom_sum_mul_neg x (Q + 1)]
      rw [mul_comm, hgeom]; linarith [show 0 ≤ x ^ (Q + 1) by positivity]
  have hsum_le :
      (∑ n ∈ Finset.range Q, (1 : ℝ) / ((n + 1 : ℝ) ^ d)) ≤
        ∏ q ∈ S, ∑ e ∈ Finset.range (Q + 1), ((1 : ℝ) / (q : ℝ) ^ d) ^ e := by
    rw [Finset.prod_sum]
    let φ : ℕ → (q : ℕ) → q ∈ S → ℕ := fun n q _ => (n + 1).factorization q
    have hmem : ∀ n ∈ Finset.range Q, φ n ∈ S.pi (fun _ => Finset.range (Q + 1)) := by
      intro n hn
      rw [Finset.mem_pi]; intro q hq
      rw [Finset.mem_range] at hn ⊢
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have hle : q ^ (n + 1).factorization q ≤ n + 1 :=
        Nat.le_of_dvd (Nat.succ_pos n) (Nat.ordProj_dvd (n + 1) q)
      have hlt : (n + 1).factorization q < q ^ (n + 1).factorization q := Nat.lt_pow_self hqp.one_lt
      dsimp [φ]; omega
    have hprod_eq : ∀ n ∈ Finset.range Q,
        ∏ q ∈ S.attach, ((1 : ℝ) / (q.1 : ℝ) ^ d) ^ (φ n q.1 q.2) = (1 : ℝ) / ((n + 1 : ℝ) ^ d) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hnat : ∏ q ∈ S, q ^ (n + 1).factorization q = n + 1 := by
        have hsub : (n + 1).primeFactors ⊆ S := by
          intro q hq
          rw [Nat.mem_primeFactors] at hq
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hq.1.one_le, (Nat.le_of_dvd (Nat.succ_pos n) hq.2.1).trans hn⟩, hq.1⟩
        rw [← Finset.prod_subset hsub]
        · exact (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero n)).symm
        · intro q _ hqn
          have : (n + 1).factorization q = 0 := by
            rw [← Nat.support_factorization] at hqn
            exact Finsupp.notMem_support_iff.mp hqn
          simp [this]
      calc ∏ q ∈ S.attach, ((1 : ℝ) / (q.1 : ℝ) ^ d) ^ (φ n q.1 q.2)
          = ∏ q ∈ S, (1 : ℝ) / (((q : ℝ) ^ (n + 1).factorization q) ^ d) := by
              rw [← Finset.prod_attach S (fun q => (1 : ℝ) / (((q : ℝ) ^ (n + 1).factorization q) ^ d))]
              refine Finset.prod_congr rfl fun q _ => ?_
              simp [φ, ← pow_mul, mul_comm]
        _ = (1 : ℝ) / ((∏ q ∈ S, (q : ℝ) ^ (n + 1).factorization q) ^ d) := by
              rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
        _ = (1 : ℝ) / ((n + 1 : ℝ) ^ d) := by
              congr 2
              have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
              simpa using hcast
    have hinj : Set.InjOn φ (Finset.range Q : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 := hprod_eq n₁ hn₁; have h2 := hprod_eq n₂ hn₂; rw [heq] at h1
      have hpow : ((n₁ + 1 : ℝ) ^ d) = ((n₂ + 1 : ℝ) ^ d) := by
        simpa using congrArg Inv.inv (h1.symm.trans h2)
      have heqR : (n₁ + 1 : ℝ) = (n₂ + 1 : ℝ) :=
        (pow_left_inj₀ (by positivity) (by positivity) hd.ne').mp hpow
      exact_mod_cast (by linarith : (n₁ : ℝ) = (n₂ : ℝ))
    calc ∑ n ∈ Finset.range Q, (1 : ℝ) / ((n + 1 : ℝ) ^ d)
        = ∑ n ∈ Finset.range Q, ∏ q ∈ S.attach, ((1 : ℝ) / (q.1 : ℝ) ^ d) ^ (φ n q.1 q.2) :=
            Finset.sum_congr rfl fun n hn => (hprod_eq n hn).symm
      _ = ∑ f ∈ (Finset.range Q).image φ, ∏ q ∈ S.attach, ((1 : ℝ) / (q.1 : ℝ) ^ d) ^ (f q.1 q.2) := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ f ∈ S.pi (fun _ => Finset.range (Q + 1)),
            ∏ q ∈ S.attach, ((1 : ℝ) / (q.1 : ℝ) ^ d) ^ (f q.1 q.2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            intro f hf; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hf; exact hmem n hn
  exact (mul_le_mul_of_nonneg_left hsum_le hPnonneg).trans hprod_le

private lemma sieved_card_eq {d : ℕ} (S : Finset ℕ) (hSp : ∀ q ∈ S, q.Prime) (R : ℝ) :
    (((zBall d R).filter (fun x => ∀ q ∈ S, ¬ ∀ i : Fin d, (q : ℤ) ∣ x i)).card : ℝ) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((zBall d (R / (∏ q ∈ T, q : ℕ))).card : ℝ) := by
  have hbij : ∀ T ∈ S.powerset,
      ((zBall d R).filter (fun x => ∀ q ∈ T, ∀ i : Fin d, (q : ℤ) ∣ x i)).card =
        (zBall d (R / (∏ q ∈ T, q : ℕ))).card := by
    intro T hT
    set k : ℕ := ∏ q ∈ T, q
    have hkpos : 0 < k := Finset.prod_pos fun q hq => (hSp q (Finset.mem_powerset.mp hT hq)).pos
    have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hdvd_iff : ∀ a : ℤ, (∀ q ∈ T, (q : ℤ) ∣ a) ↔ ((k : ℤ) ∣ a) := by
      intro a; constructor
      · intro h
        have hcop : (T : Set ℕ).Pairwise fun q₁ q₂ => IsCoprime (q₁ : ℤ) (q₂ : ℤ) := fun q₁ hq₁ q₂ hq₂ hne =>
          Int.isCoprime_iff_nat_coprime.mpr ((Nat.coprime_primes (hSp q₁ (Finset.mem_powerset.mp hT hq₁))
            (hSp q₂ (Finset.mem_powerset.mp hT hq₂))).mpr hne)
        simpa [k] using Finset.prod_dvd_of_coprime hcop h
      · intro h q hq; exact (show (q : ℤ) ∣ (k : ℤ) by exact_mod_cast Finset.dvd_prod_of_mem (fun x => x) hq).trans h
    symm
    refine Finset.card_bij (fun y _ => fun i => (k : ℤ) * y i) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter, mem_zBall]
      refine ⟨?_, fun q hq i => (hdvd_iff ((k : ℤ) * y i)).mpr (dvd_mul_right _ _) q hq⟩
      rw [zVec_smul_int, norm_smul, Real.norm_eq_abs, Int.cast_natCast, abs_of_pos hkposR]
      exact (lt_div_iff₀' hkposR).mp (mem_zBall.mp hy)
    · intro y₁ _ y₂ _ heq; ext i
      exact mul_left_cancel₀ (by exact_mod_cast hkpos.ne') (congrFun heq i)
    · intro x hx
      rw [Finset.mem_filter, mem_zBall] at hx
      let y : Fin d → ℤ := fun i => x i / (k : ℤ)
      have hyx : (fun i => (k : ℤ) * y i) = x := by
        ext i; exact Int.mul_ediv_cancel' ((hdvd_iff (x i)).mp (fun q hq => hx.2 q hq i))
      refine ⟨y, ?_, hyx⟩
      rw [mem_zBall, lt_div_iff₀' hkposR]
      have hnorm : ‖zVec x‖ = (k : ℝ) * ‖zVec y‖ := by
        rw [← hyx, zVec_smul_int, norm_smul, Real.norm_eq_abs, Int.cast_natCast, abs_of_pos hkposR]
      linarith [hx.1]
  have hrhs :
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ((zBall d (R / (∏ q ∈ T, q : ℕ))).card : ℝ) =
        ∑ T ∈ S.powerset, ∑ x ∈ zBall d R,
          if (∀ q ∈ T, ∀ i : Fin d, (q : ℤ) ∣ x i) then (-1 : ℝ) ^ T.card else 0 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← hbij T hT, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hrhs, Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  set A : Finset ℕ := S.filter (fun q : ℕ => ∀ i : Fin d, (q : ℤ) ∣ x i)
  have hinner :
      (∑ T ∈ S.powerset, if (∀ q ∈ T, ∀ i : Fin d, (q : ℤ) ∣ x i) then (-1 : ℝ) ^ T.card else 0) =
        ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, A]
    exact ⟨fun h a ha => ⟨h.1 ha, h.2 a ha⟩, fun h => ⟨fun a ha => (h ha).1, fun a ha => (h ha).2⟩⟩
  rw [hinner]
  by_cases hA : A = ∅
  · have hall : ∀ q ∈ S, ¬ ∀ i : Fin d, (q : ℤ) ∣ x i := fun q hq hdiv => by
      have : q ∈ A := Finset.mem_filter.mpr ⟨hq, hdiv⟩
      rw [hA] at this; exact Finset.notMem_empty q this
    rw [if_pos hall, hA]; simp
  · have hnot : ¬ (∀ q ∈ S, ¬ ∀ i : Fin d, (q : ℤ) ∣ x i) := by
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      rw [Finset.mem_filter] at hq
      push Not; exact ⟨q, hq.1, hq.2⟩
    rw [if_neg hnot, Nat.cast_zero]
    have hprod : ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card = ∏ _q ∈ A, ((-1 : ℝ) + 1) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp [Finset.prod_const]
    rw [hprod, neg_add_cancel, Finset.prod_const, zero_pow (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)).ne']

private def mhMatrix {d : ℕ} (hd : 0 < d) (p : ℕ) (h : ℝ) (c : Fin d → ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  let i0 : Fin d := ⟨0, hd⟩
  Matrix.of fun i j =>
    if j = i0 then (if i = i0 then h else h * (c i : ℝ))
    else if i = j then h * (p : ℝ) else 0

private lemma mhMatrix_det {d : ℕ} (hd : 0 < d) (p : ℕ) (h : ℝ) (c : Fin d → ℕ) :
    (mhMatrix hd p h c).det = h * (h * (p : ℝ)) ^ (d - 1) := by
  let i0 : Fin d := ⟨0, hd⟩
  have htri : (mhMatrix hd p h c).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hj0 : j ≠ i0 := by
      intro h0; subst h0; exact Nat.not_lt_zero i.val hij'
    have hij_ne : i ≠ j := ne_of_lt hij'
    simp [mhMatrix, i0, hj0, hij_ne]
  rw [Matrix.det_of_isLowerTriangular (mhMatrix hd p h c) htri]
  have h1 : ∏ i : Fin d, mhMatrix hd p h c i i =
      mhMatrix hd p h c i0 i0 * ∏ i ∈ Finset.univ.erase i0, mhMatrix hd p h c i i :=
    (Finset.mul_prod_erase Finset.univ (fun i => mhMatrix hd p h c i i) (Finset.mem_univ i0)).symm
  rw [h1]
  have hdiag0 : mhMatrix hd p h c i0 i0 = h := by simp [mhMatrix, i0]
  have hdiag : ∀ i ∈ Finset.univ.erase i0, mhMatrix hd p h c i i = h * (p : ℝ) := by
    intro i hi; have hne := (Finset.mem_erase.mp hi).1; simp [mhMatrix, i0, hne]
  rw [hdiag0, Finset.prod_congr rfl hdiag, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin]

private lemma mhBasis_exists {d : ℕ} (hd : 0 < d) (p : ℕ) (h : ℝ) (c : Fin d → ℕ)
    (hdet : h * (h * (p : ℝ)) ^ (d - 1) = 1) :
    ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det b| = 1 ∧
      ∀ (z : Fin d → ℤ) (i : Fin d),
        (∑ j : Fin d, z j • b j) i =
          h * (if i = ⟨0, hd⟩ then (z ⟨0, hd⟩ : ℝ)
               else (z ⟨0, hd⟩ : ℝ) * (c i : ℝ) + (p : ℝ) * (z i : ℝ)) := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M := mhMatrix hd p h c
  have hMdet : M.det = 1 := (mhMatrix_det hd p h c).trans hdet
  have hLdet : LinearMap.det (Matrix.toLin e e M) = 1 := by
    rw [LinearMap.det_toLin, hMdet]
  let f : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toLin e e M).equivOfDetNeZero (by rw [hLdet]; exact one_ne_zero)
  let b := e.map f
  have hbj : ∀ j i : Fin d, (b j) i = M i j := by
    intro j i
    change (Matrix.toLin e e M (e j)) i = M i j
    rw [Matrix.toLin_apply, Module.Basis.repr_self]
    have h1 : Matrix.mulVec M (Finsupp.single j 1) = fun k => M k j := by
      ext k; simp [Matrix.mulVec, dotProduct, Finsupp.single_apply]
    rw [h1]
    simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
  refine ⟨b, ?_, ?_⟩
  · have hmat : e.toMatrix b = M := by
      ext i j
      rw [Module.Basis.toMatrix_apply]
      simpa [e, EuclideanSpace.basisFun_repr] using hbj j i
    rw [Module.Basis.det_apply, hmat, hMdet, abs_one]
  · intro z i
    have hsum : (∑ j : Fin d, z j • b j) i = ∑ j : Fin d, (z j : ℝ) * M i j := by
      have hlin : (∑ j : Fin d, z j • b j) i = ∑ j : Fin d, (z j : ℝ) * (b j) i := by
        induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
          congr 1
          rw [← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, smul_eq_mul]
      rw [hlin]
      exact Finset.sum_congr rfl fun j _ => by rw [hbj j i]
    rw [hsum]
    let i0 : Fin d := ⟨0, hd⟩
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl]
      have hterm : ∀ j : Fin d, (z j : ℝ) * M i0 j = if j = i0 then (z i0 : ℝ) * h else 0 := by
        intro j
        by_cases hj : j = i0
        · subst hj; simp [M, mhMatrix, i0]
        · simp [M, mhMatrix, i0, hj, Ne.symm hj]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    · rw [if_neg hi]
      have hterm : ∀ j : Fin d, (z j : ℝ) * M i j =
          (if j = i0 then (z i0 : ℝ) * (h * (c i : ℝ)) else 0) +
          (if j = i then (z i : ℝ) * (h * (p : ℝ)) else 0) := by
        intro j
        by_cases hj0 : j = i0
        · subst hj0; simp [M, mhMatrix, i0, hi, Ne.symm hi]
        · by_cases hji : j = i
          · subst hji; simp [M, mhMatrix, i0, hj0]
          · simp [M, mhMatrix, i0, hj0, hji, Ne.symm hji]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring

private lemma primitive_decomp {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0) :
    ∃ (g : ℕ) (y : Fin d → ℤ), 0 < g ∧ (∀ i, x i = (g : ℤ) * y i) ∧
      y ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ ∀ i : Fin d, (q : ℤ) ∣ y i := by
  let g : ℕ := Finset.univ.gcd (fun i : Fin d => (x i).natAbs)
  have hgpos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    apply hx; ext i
    have hdvd : g ∣ (x i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
    rw [hg0, zero_dvd_iff] at hdvd
    exact Int.natAbs_eq_zero.mp hdvd
  have hgdvd : ∀ i : Fin d, (g : ℤ) ∣ x i := fun i =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let y : Fin d → ℤ := fun i => x i / (g : ℤ)
  have hxy : ∀ i, x i = (g : ℤ) * y i := fun i => (Int.mul_ediv_cancel' (hgdvd i)).symm
  have hy0 : y ≠ 0 := by
    intro h0; apply hx; ext i; rw [hxy i, congrFun h0 i]; simp
  refine ⟨g, y, hgpos, hxy, hy0, fun q hq hdiv => ?_⟩
  have hqgdvd : q * g ∣ g := by
    refine Finset.dvd_gcd fun i _ => ?_
    have hqi : (q : ℤ) ∣ y i := hdiv i
    have hqgi : ((q * g : ℕ) : ℤ) ∣ x i := by
      rw [hxy i, Nat.cast_mul, mul_comm (q : ℤ) (g : ℤ)]
      exact mul_dvd_mul_left (g : ℤ) hqi
    exact Int.natCast_dvd.mp hqgi
  have hle : q * g ≤ g := Nat.le_of_dvd hgpos hqgdvd
  have := hq.two_le; nlinarith

private lemma lattice_norm_lower_bound {d : ℕ} (hd0 : 0 < d) (p : ℕ) (hp_prime : p.Prime)
    (ρ h : ℝ) (hρ : 0 < ρ) (hh_pos : 0 < h) (hhp_ge : ρ ≤ h * (p : ℝ))
    (S : Finset ℕ) (hSp : ∀ q ∈ S, q.Prime) (c : Fin d → ℕ)
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hb : ∀ (z : Fin d → ℤ) (i : Fin d),
      (∑ j : Fin d, z j • b j) i =
        h * (if i = ⟨0, hd0⟩ then (z ⟨0, hd0⟩ : ℝ)
             else (z ⟨0, hd0⟩ : ℝ) * (c i : ℝ) + (p : ℝ) * (z i : ℝ)))
    (hcGood : (((zBall d (ρ / h)).filter (fun x => ∀ q ∈ S, ¬ ∀ i : Fin d, (q : ℤ) ∣ x i)).filter
      (fun y => ((y ⟨0, hd0⟩ : ℤ) : ZMod p) ≠ 0 ∧
        ∀ i : Fin d, i ≠ ⟨0, hd0⟩ → ((y i : ℤ) : ZMod p) = ((y ⟨0, hd0⟩ : ℤ) : ZMod p) * ((c i : ℕ) : ZMod p))).card < 2) :
    ∀ z : Fin d → ℤ, z ≠ 0 → ρ ≤ ‖∑ i, z i • b i‖ := by
  have : Fact p.Prime := ⟨hp_prime⟩
  let i0 : Fin d := ⟨0, hd0⟩
  intro z hz
  by_contra hlt
  push Not at hlt
  let x : Fin d → ℤ := fun i =>
    if i = i0 then z i0 else z i0 * (c i : ℤ) + (p : ℤ) * z i
  have hv_eq : ∑ j : Fin d, z j • b j = h • zVec x := by
    ext i
    rw [hb z i, PiLp.smul_apply, smul_eq_mul, zVec_apply]
    by_cases hi : i = i0
    · simp [x, hi, i0]
    · simp [x, hi, i0]
  have hxne : x ≠ 0 := by
    intro h0; apply hz; ext i
    have hi0 : x i0 = 0 := congrFun h0 i0
    have hz0 : z i0 = 0 := by simpa [x, i0] using hi0
    by_cases hi : i = i0
    · subst hi; exact hz0
    · have hi' : x i = 0 := congrFun h0 i
      simp only [x, if_neg hi, hz0, zero_mul, zero_add] at hi'
      exact (mul_eq_zero.mp hi').resolve_left (by exact_mod_cast hp_prime.ne_zero)
  obtain ⟨g, y, hgpos, hxy, hyne, hyprim⟩ := primitive_decomp hxne
  have hv_norm : ‖∑ j : Fin d, z j • b j‖ = h * (g : ℝ) * ‖zVec y‖ := by
    rw [hv_eq, show x = fun i => (g : ℤ) * y i from funext hxy, zVec_smul_int,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Int.cast_natCast,
      abs_of_pos hh_pos, abs_of_pos (by exact_mod_cast hgpos)]
    ring
  have hynorm1 : (1 : ℝ) ≤ ‖zVec y‖ := norm_zVec_ge_one hyne
  have hg_lt_p : g < p := by
    by_contra hge; push Not at hge
    have hgeR : (p : ℝ) ≤ (g : ℝ) := by exact_mod_cast hge
    have h1 : h * (p : ℝ) ≤ h * (g : ℝ) * ‖zVec y‖ := by
      have : h * (p : ℝ) ≤ h * (g : ℝ) := mul_le_mul_of_nonneg_left hgeR hh_pos.le
      nlinarith [mul_nonneg hh_pos.le (show (0 : ℝ) ≤ (g : ℝ) by positivity)]
    linarith
  have hp_ndvd_g : ¬ p ∣ g := fun hd => by
    have := Nat.le_of_dvd hgpos hd; omega
  have hmod_y : ∀ i : Fin d, i ≠ i0 → ((y i : ℤ) : ZMod p) = ((y i0 : ℤ) : ZMod p) * ((c i : ℕ) : ZMod p) := by
    intro i hi
    have hxi : ((x i : ℤ) : ZMod p) = ((x i0 : ℤ) : ZMod p) * ((c i : ℕ) : ZMod p) := by
      have h1 : x i = x i0 * (c i : ℤ) + (p : ℤ) * z i := by simp [x, hi, i0]
      rw [h1]; push_cast; simp
    rw [hxy i, hxy i0] at hxi
    push_cast at hxi
    have hg0 : ((g : ℕ) : ZMod p) ≠ 0 := by
      intro h0; exact hp_ndvd_g ((ZMod.natCast_eq_zero_iff g p).mp h0)
    have hxi' : ((g : ℕ) : ZMod p) * ((y i : ℤ) : ZMod p) =
        ((g : ℕ) : ZMod p) * (((y i0 : ℤ) : ZMod p) * ((c i : ℕ) : ZMod p)) := by
      simpa [mul_assoc] using hxi
    exact mul_left_cancel₀ hg0 hxi'
  have hy0_ne : ((y i0 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    apply hyprim p hp_prime
    intro i
    have hi0 : ((y i : ℤ) : ZMod p) = 0 := by
      by_cases hi : i = i0
      · subst hi; exact h0
      · rw [hmod_y i hi, h0, zero_mul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) p).mp hi0
  have hy_norm_lt : ‖zVec y‖ < ρ / h := by
    rw [lt_div_iff₀' hh_pos]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
    have hle1 : h ≤ h * (g : ℝ) := le_mul_of_one_le_right hh_pos.le hg1
    have hle2 : h * ‖zVec y‖ ≤ h * (g : ℝ) * ‖zVec y‖ :=
      mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
    linarith
  have hmem_good : ∀ u : Fin d → ℤ, (u = y ∨ u = -y) →
      u ∈ ((zBall d (ρ / h)).filter (fun x => ∀ q ∈ S, ¬ ∀ i : Fin d, (q : ℤ) ∣ x i)).filter
        (fun y => ((y i0 : ℤ) : ZMod p) ≠ 0 ∧
          ∀ i : Fin d, i ≠ i0 → ((y i : ℤ) : ZMod p) = ((y i0 : ℤ) : ZMod p) * ((c i : ℕ) : ZMod p)) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_filter, mem_zBall]
    rcases hu with rfl | rfl
    · exact ⟨⟨hy_norm_lt, fun q hq => hyprim q (hSp q hq)⟩, hy0_ne, hmod_y⟩
    · refine ⟨⟨by rw [zVec_neg, norm_neg]; exact hy_norm_lt,
        fun q hq hdiv => hyprim q (hSp q hq) fun i => dvd_neg.mp (hdiv i)⟩, ?_, ?_⟩
      · simp [hy0_ne]
      · intro i hi; simp [hmod_y i hi]
  have hy_ne_neg : y ≠ -y := by
    intro heq; apply hyne; ext i
    have h0 : y i = (-y) i := congrFun heq i
    rw [Pi.neg_apply] at h0
    rw [Pi.zero_apply]
    omega
  set F := ((zBall d (ρ / h)).filter (fun x => ∀ q ∈ S, ¬ ∀ i : Fin d, (q : ℤ) ∣ x i)).filter
      (fun y => ((y i0 : ℤ) : ZMod p) ≠ 0 ∧
        ∀ i : Fin d, i ≠ i0 → ((y i : ℤ) : ZMod p) = ((y i0 : ℤ) : ZMod p) * ((c i : ℕ) : ZMod p))
  have h2le : 2 ≤ F.card := by
    have hsub : ({y, -y} : Finset (Fin d → ℤ)) ⊆ F := by
      intro u hu; simp at hu; exact hmem_good u hu
    have hpair : ({y, -y} : Finset (Fin d → ℤ)).card = 2 := Finset.card_pair hy_ne_neg
    exact hpair ▸ Finset.card_le_card hsub
  dsimp only [F, i0] at h2le
  exact Nat.not_lt.mpr h2le hcGood

end MHHelpers

theorem solution (d : ℕ) (hd : 2 ≤ d) (ρ : ℝ) (hρ : 0 < ρ)
    (hvol : MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) <
      2 * ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ d)) :
    ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det b| = 1 ∧
      ∀ z : Fin d → ℤ, z ≠ 0 → ρ ≤ ‖∑ i, z i • b i‖ := by
  have hd0 : 0 < d := by omega
  let i0 : Fin d := ⟨0, hd0⟩
  set V₁ := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ d)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ d)) :=
    (h1.comp_injective Nat.succ_injective).congr fun n => by simp [Nat.cast_succ]
  have htend_zeta : Filter.Tendsto (fun Q : ℕ => 2 * ∑ n ∈ Finset.range Q, (1 : ℝ) / ((n + 1 : ℝ) ^ d))
      Filter.atTop (nhds (2 * ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ d))) :=
    tendsto_const_nhds.mul hsum.hasSum.tendsto_sum_nat
  have hQ_ev := (htend_zeta.eventually (Ioi_mem_nhds hvol)).and (Filter.eventually_ge_atTop 2)
  obtain ⟨Q, hQlt, hQ2⟩ := hQ_ev.exists
  set S : Finset ℕ := (Finset.Icc 1 Q).filter Nat.Prime
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  set Pprod : ℝ := ∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ) ^ d)
  have hPpos : 0 < Pprod := by
    refine Finset.prod_pos fun q hq => ?_
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hSp q hq).two_le
    have hqd : (2 : ℝ) ≤ (q : ℝ) ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (q : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) hq2 d
    have hlt1 : (1 : ℝ) / (q : ℝ) ^ d < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hVP_lt : ρ ^ d * V₁ * Pprod < 2 := by
    have hvol_eq : MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) = ρ ^ d * V₁ :=
      volume_ball_real_eq hd0 hρ.le
    rw [hvol_eq] at hQlt
    have h1' : ρ ^ d * V₁ * Pprod < 2 * (Pprod * ∑ n ∈ Finset.range Q, (1 : ℝ) / ((n + 1 : ℝ) ^ d)) := by
      have := mul_lt_mul_of_pos_right hQlt hPpos
      linarith
    have h2' := euler_finite_bound hd0 Q
    linarith
  have htend_sieve : Filter.Tendsto
      (fun R : ℝ => (((zBall d R).filter (fun x => ∀ q ∈ S, ¬ ∀ i : Fin d, (q : ℤ) ∣ x i)).card : ℝ) / R ^ d)
      Filter.atTop (nhds (V₁ * Pprod)) := by
    have hlim_sum : Filter.Tendsto
        (fun R : ℝ => ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (((zBall d (R / (∏ q ∈ T, q : ℕ))).card : ℝ) / R ^ d))
        Filter.atTop
        (nhds (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (V₁ / ((∏ q ∈ T, q : ℕ) : ℝ) ^ d))) := by
      refine tendsto_finsetSum _ fun T hT => tendsto_const_nhds.mul ?_
      exact tendsto_zBall_card_div hd0 _ (Finset.prod_pos fun q hq => (hSp q (Finset.mem_powerset.mp hT hq)).pos)
    have hlim_eq : ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (V₁ / ((∏ q ∈ T, q : ℕ) : ℝ) ^ d) = V₁ * Pprod := by
      have hprod : Pprod = ∑ T ∈ S.powerset, ∏ q ∈ T, (-(1 : ℝ) / (q : ℝ) ^ d) := by
        have h1' : Pprod = ∏ q ∈ S, ((-(1 : ℝ) / (q : ℝ) ^ d) + 1) := by
          refine Finset.prod_congr rfl fun q _ => by ring
        rw [h1', Finset.prod_add]
        refine Finset.sum_congr rfl fun T _ => by simp
      rw [hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      have : ∏ q ∈ T, (-(1 : ℝ) / (q : ℝ) ^ d) = (-1 : ℝ) ^ T.card / ((∏ q ∈ T, q : ℕ) : ℝ) ^ d := by
        calc ∏ q ∈ T, (-(1 : ℝ) / (q : ℝ) ^ d)
            = ∏ q ∈ T, (-1 : ℝ) * ((1 : ℝ) / (q : ℝ) ^ d) := Finset.prod_congr rfl fun q _ => by ring
          _ = (∏ _q ∈ T, (-1 : ℝ)) * (∏ q ∈ T, (1 : ℝ) / (q : ℝ) ^ d) := Finset.prod_mul_distrib
          _ = (-1 : ℝ) ^ T.card * ((1 : ℝ) / (∏ q ∈ T, (q : ℝ) ^ d)) := by
              rw [Finset.prod_const, Finset.prod_div_distrib, Finset.prod_const_one]
          _ = (-1 : ℝ) ^ T.card / ((∏ q ∈ T, q : ℕ) : ℝ) ^ d := by
              rw [Finset.prod_pow, Nat.cast_prod]; ring
      rw [this]; ring
    rw [hlim_eq] at hlim_sum
    refine hlim_sum.congr fun R => ?_
    rw [sieved_card_eq S hSp R, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => by ring
  have hlt_div : V₁ * Pprod < 2 / ρ ^ d := by
    rw [lt_div_iff₀ (pow_pos hρ d)]; linarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (htend_sieve.eventually (Iio_mem_nhds hlt_div))
  let N0 : ℕ := max (Nat.ceil (ρ ^ d)) (Nat.ceil ((max R₀ 1 / ρ) ^ d)) + 2
  obtain ⟨p, hpge, hp_prime⟩ := Nat.exists_infinite_primes N0
  have hp_pos : 0 < p := hp_prime.pos
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hp_gt_rhod : ρ ^ d ≤ (p : ℝ) := by
    calc ρ ^ d ≤ (Nat.ceil (ρ ^ d) : ℝ) := Nat.le_ceil _
      _ ≤ (N0 : ℝ) := by exact_mod_cast (by omega : Nat.ceil (ρ ^ d) ≤ N0)
      _ ≤ (p : ℝ) := by exact_mod_cast hpge
  have hp_gt_R0 : (max R₀ 1 / ρ) ^ d ≤ (p : ℝ) := by
    calc (max R₀ 1 / ρ) ^ d ≤ (Nat.ceil ((max R₀ 1 / ρ) ^ d) : ℝ) := Nat.le_ceil _
      _ ≤ (N0 : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((max R₀ 1 / ρ) ^ d) ≤ N0)
      _ ≤ (p : ℝ) := by exact_mod_cast hpge
  set α : ℝ := (p : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hpR_pos _
  have hα_pow : α ^ d = (p : ℝ) := by
    rw [← Real.rpow_natCast α d, ← Real.rpow_mul hpR_pos.le]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    simp [hdR]
  set h : ℝ := α / (p : ℝ)
  have hh_pos : 0 < h := div_pos hα_pos hpR_pos
  have hhp : h * (p : ℝ) = α := div_mul_cancel₀ α hpR_pos.ne'
  have hα_ge_ρ : ρ ≤ α := by
    have : ρ ^ d ≤ α ^ d := by rw [hα_pow]; exact hp_gt_rhod
    exact le_of_pow_le_pow_left₀ hd0.ne' hα_pos.le this
  have hhp_ge : ρ ≤ h * (p : ℝ) := hhp ▸ hα_ge_ρ
  have hα_ge_1 : (1 : ℝ) ≤ α := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    exact Real.one_le_rpow hp1 (by positivity)
  have hdet_one : h * (h * (p : ℝ)) ^ (d - 1) = 1 := by
    rw [hhp]
    have hpow : α * α ^ (d - 1) = α ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    calc (α / (p : ℝ)) * α ^ (d - 1) = (α * α ^ (d - 1)) / (p : ℝ) := by ring
      _ = α ^ d / (p : ℝ) := by rw [hpow]
      _ = (p : ℝ) / (p : ℝ) := by rw [hα_pow]
      _ = 1 := div_self hpR_pos.ne'
  set R : ℝ := ρ / h
  have hR_ge_R0 : R₀ ≤ R := by
    have h1' : max R₀ 1 / ρ ≤ α := by
      have : (max R₀ 1 / ρ) ^ d ≤ α ^ d := by rw [hα_pow]; exact hp_gt_R0
      exact le_of_pow_le_pow_left₀ hd0.ne' hα_pos.le this
    have h2' : max R₀ 1 ≤ ρ * α := by rw [mul_comm]; exact (div_le_iff₀ hρ).mp h1'
    have h3 : R = ρ * α ^ (d - 1) := by
      rw [show R = ρ / (α / (p : ℝ)) from rfl, ← hα_pow]
      have hpow : α ^ d = α * α ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [hpow]; field_simp
    have h4 : α ≤ α ^ (d - 1) := by
      calc α = α ^ 1 := (pow_one α).symm
        _ ≤ α ^ (d - 1) := pow_le_pow_right₀ hα_ge_1 (by omega)
    nlinarith [le_max_left R₀ 1]
  have hR_pow : R ^ d = ρ ^ d * ((p : ℝ) ^ (d - 1)) := by
    have hhd : h ^ d * (p : ℝ) ^ (d - 1) = 1 := by
      have : h ^ d * (p : ℝ) ^ (d - 1) = h * (h * (p : ℝ)) ^ (d - 1) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [this, hdet_one]
    have hRpos : 0 < R := div_pos hρ hh_pos
    calc R ^ d = ρ ^ d / h ^ d := div_pow ρ h d
      _ = ρ ^ d * ((p : ℝ) ^ (d - 1)) := by
          rw [div_eq_iff (pow_ne_zero d hh_pos.ne')]
          calc ρ ^ d = ρ ^ d * 1 := (mul_one _).symm
            _ = ρ ^ d * (h ^ d * (p : ℝ) ^ (d - 1)) := by rw [hhd]
            _ = ρ ^ d * (p : ℝ) ^ (d - 1) * h ^ d := by ring
  set SB := (zBall d R).filter (fun x => ∀ q ∈ S, ¬ ∀ i : Fin d, (q : ℤ) ∣ x i)
  have hSB_lt : (SB.card : ℝ) < 2 * (p : ℝ) ^ (d - 1) := by
    have h1' := hR₀ R hR_ge_R0
    have hRpos : 0 < R := div_pos hρ hh_pos
    have h2' : (SB.card : ℝ) < (2 / ρ ^ d) * R ^ d :=
      (div_lt_iff₀ (pow_pos hRpos d)).mp h1'
    rw [hR_pow] at h2'
    have h3 : (2 / ρ ^ d) * (ρ ^ d * (p : ℝ) ^ (d - 1)) = 2 * (p : ℝ) ^ (d - 1) := by
      field_simp
    linarith
  have hSB_lt_nat : SB.card < 2 * p ^ (d - 1) := by
    exact_mod_cast hSB_lt
  let Cset : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun i : Fin d => if i = i0 then {0} else Finset.range p)
  have hCcard : Cset.card = p ^ (d - 1) := by
    rw [Fintype.card_piFinset]
    have h1' := (Finset.mul_prod_erase Finset.univ
      (fun i : Fin d => (if i = i0 then ({0} : Finset ℕ) else Finset.range p).card)
      (Finset.mem_univ i0)).symm
    rw [h1']
    have h0 : (if i0 = i0 then ({0} : Finset ℕ) else Finset.range p).card = 1 := by simp
    have hrest : ∀ i ∈ Finset.univ.erase i0,
        (if i = i0 then ({0} : Finset ℕ) else Finset.range p).card = p := by
      intro i hi; have hne := (Finset.mem_erase.mp hi).1; simp [hne]
    rw [h0, one_mul, Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have : Fact p.Prime := ⟨hp_prime⟩
  let Good : (Fin d → ℕ) → Finset (Fin d → ℤ) := fun c =>
    SB.filter (fun y => ((y i0 : ℤ) : ZMod p) ≠ 0 ∧
      ∀ i : Fin d, i ≠ i0 → ((y i : ℤ) : ZMod p) = ((y i0 : ℤ) : ZMod p) * ((c i : ℕ) : ZMod p))
  have hGood_disj : (Cset : Set (Fin d → ℕ)).Pairwise fun c₁ c₂ => Disjoint (Good c₁) (Good c₂) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_filter] at hy1 hy2
    apply hne; ext i
    by_cases hi : i = i0
    · subst hi
      have h1' := (Fintype.mem_piFinset.mp hc₁) i0
      have h2' := (Fintype.mem_piFinset.mp hc₂) i0
      simp at h1' h2'; omega
    · have h1' := hy1.2.2 i hi
      have h2' := hy2.2.2 i hi
      have hmod : ((c₁ i : ℕ) : ZMod p) = ((c₂ i : ℕ) : ZMod p) :=
        mul_left_cancel₀ hy1.2.1 (h1'.symm.trans h2')
      have hlt1 : c₁ i < p := by
        have := (Fintype.mem_piFinset.mp hc₁) i; simpa [hi] using this
      have hlt2 : c₂ i < p := by
        have := (Fintype.mem_piFinset.mp hc₂) i; simpa [hi] using this
      have hv := congrArg ZMod.val hmod
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact hv
  have hsum_le : ∑ c ∈ Cset, (Good c).card ≤ SB.card := by
    rw [← Finset.card_biUnion hGood_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ => Finset.filter_subset _ _)
  have hex_c : ∃ c ∈ Cset, (Good c).card < 2 := by
    by_contra hall
    push Not at hall
    have hge : 2 * p ^ (d - 1) ≤ ∑ c ∈ Cset, (Good c).card := by
      calc 2 * p ^ (d - 1) = ∑ _c ∈ Cset, 2 := by rw [Finset.sum_const, smul_eq_mul, hCcard, mul_comm]
        _ ≤ ∑ c ∈ Cset, (Good c).card := Finset.sum_le_sum hall
    omega
  obtain ⟨c, _, hcGood⟩ := hex_c
  obtain ⟨b, hbdet, hbcoord⟩ := mhBasis_exists hd0 p h c hdet_one
  exact ⟨b, hbdet, lattice_norm_lower_bound hd0 p hp_prime ρ h hρ hh_pos hhp_ge S hSp c b hbcoord hcGood⟩
