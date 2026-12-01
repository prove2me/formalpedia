-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_window
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:02:46.465228+00:00
-- url     : https://prove2.me/submissions/2e8c3973-5138-4c1b-ab5c-8a917a0515b0

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
import Theorems.hex_5c.hex_03.Thm_BOLDSelect_Balance_gammaRate_le_of_mem_uIcc

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance


/-- the real rate is bounded, nonnegative and uniformly continuous on a compact box of the
effective domain whose parameters lie in `H_x` -/
private lemma rate_box {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (a b : Fin M → ℝ)
    (hA2 : Assumption2 Fam a b) (x : Fin M) (p q c d : ℝ) (hJ : Icc c d ⊆ Icc (a x) (b x))
    (hdom : ∀ v ∈ Icc p q, ∀ θ ∈ Icc c d, (v, θ) ∈ effDom Fam x) :
    (∃ B : ℝ, ∀ v ∈ Icc p q, ∀ θ ∈ Icc c d, (rateI Fam x v θ).toReal ≤ B) ∧
      ∀ η > 0, ∃ δ > 0, ∀ v ∈ Icc p q, ∀ θ ∈ Icc c d, ∀ v' ∈ Icc p q, ∀ θ' ∈ Icc c d,
        |v - v'| < δ → |θ - θ'| < δ →
          |(rateI Fam x v θ).toReal - (rateI Fam x v' θ').toReal| < η := by
  set K := Icc p q ×ˢ Icc c d
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun z : ℝ × ℝ => (rateI Fam x z.1 z.2).toReal) K := by
    intro z hz
    have hd := hdom z.1 hz.1 z.2 hz.2
    have h1 := ((hA2 x).1 z.2 (hJ hz.2) z.1 hd).1
    have hne : rateI Fam x z.1 z.2 ∈ ({⊥, ⊤}ᶜ : Set EReal) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨?_, interior_subset hd⟩
      intro h
      have := rateI_nonneg Fam x z.1 z.2 (hFam _ _)
      rw [h] at this
      exact absurd this (by simp)
    have h1' : ContinuousAt (fun p : ℝ × ℝ => rateI Fam x p.1 p.2) z := h1
    have hR : ContinuousAt EReal.toReal (rateI Fam x z.1 z.2) :=
      EReal.continuousOn_toReal.continuousAt
        ((isOpen_compl_iff.2 (Set.toFinite _).isClosed).mem_nhds hne)
    exact (ContinuousAt.comp (g := EReal.toReal) (f := fun p : ℝ × ℝ => rateI Fam x p.1 p.2) (x := z) hR h1').continuousWithinAt
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
    exact ⟨B, fun v hv θ hθ => (le_abs_self _).trans (by
      have := hB (v, θ) ⟨hv, hθ⟩; rwa [Real.norm_eq_abs] at this)⟩
  · intro η hη
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hcont)
      η hη
    refine ⟨δ, hδ, fun v hv θ hθ v' hv' θ' hθ' h1 h2 => ?_⟩
    have := h (v, θ) ⟨hv, hθ⟩ (v', θ') ⟨hv', hθ'⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2)
    rwa [Real.dist_eq] at this

private lemma root_spec_of_mem' {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : θ x ∈ Θ x) (hy : θ y ∈ Θ y) :
    root Fam N θ x y ∈ uIcc (θ x) (θ y) := by
  obtain ⟨hix, hmx⟩ := hΘ.2.1 x _ hx
  obtain ⟨hiy, hmy⟩ := hΘ.2.1 y _ hy
  exact (root_spec Fam N θ x y (hFam _ _) hix hmx (hFam _ _) hiy hmy
    (fun u hu => hΘ.2.2 x y _ hx _ hy u hu)
    (fun u hu => hΘ.2.2 y x _ hy _ hx u (by rwa [uIcc_comm]))).1

private lemma sampleCount_le_add {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (t n : ℕ) (h : t ≤ n) :
    sampleCount xs n z ≤ sampleCount xs t z + (n - t) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsucc : sampleCount xs (n + 1) z = sampleCount xs n z + if xs n = z then 1 else 0 := by
      unfold sampleCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [hsucc]
    split_ifs <;> omega

private lemma sampleCount_mono' {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) {t n : ℕ} (h : t ≤ n) :
    sampleCount xs t z ≤ sampleCount xs n z := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma sampleCount_le_self {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (n : ℕ) :
    sampleCount xs n z ≤ n := by
  unfold sampleCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma rateE_eq_ofReal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (v s : ℝ)
    (h : (v, s) ∈ effDom Fam x) :
    rateE Fam x v s = ENNReal.ofReal (rateI Fam x v s).toReal := by
  have htop : rateI Fam x v s ≠ ⊤ := interior_subset h
  have hnn := rateI_nonneg Fam x v s (hFam _ _)
  have hbot : rateI Fam x v s ≠ ⊥ := by
    intro hb; rw [hb] at hnn; exact absurd hnn (by simp)
  obtain ⟨r, hr, hEq⟩ : ∃ r : ℝ, 0 ≤ r ∧ rateI Fam x v s = r :=
    ⟨_, EReal.toReal_nonneg hnn, (EReal.coe_toReal htop hbot).symm⟩
  unfold rateE
  rw [hEq, EReal.toReal_coe,
    show ((r : ℝ) : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr], EReal.toENNReal_coe]

private lemma rateI_toReal_nonneg' {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (v s : ℝ) :
    0 ≤ (rateI Fam x v s).toReal :=
  EReal.toReal_nonneg (rateI_nonneg Fam x v s (hFam _ _))

private lemma phi_eq_ofReal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M) (v : ℝ) (hx : (v, θ x) ∈ effDom Fam x) (hy : (v, θ y) ∈ effDom Fam y) :
    (N x : ℝ≥0∞) * rateE Fam x v (θ x) + (N y : ℝ≥0∞) * rateE Fam y v (θ y) =
      ENNReal.ofReal ((N x : ℝ) * (rateI Fam x v (θ x)).toReal +
        (N y : ℝ) * (rateI Fam y v (θ y)).toReal) := by
  rw [rateE_eq_ofReal Fam hFam x _ _ hx, rateE_eq_ofReal Fam hFam y _ _ hy,
    ENNReal.ofReal_add (by have := rateI_toReal_nonneg' Fam hFam x v (θ x); positivity)
      (by have := rateI_toReal_nonneg' Fam hFam y v (θ y); positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- clamp of a point of one segment onto a nearby segment -/
private lemma clamp_near (a b a' b' u δ : ℝ) (hu : u ∈ uIcc a b) (ha : |a - a'| < δ) (hb : |b - b'| < δ) :
    max (min a' b') (min u (max a' b')) ∈ uIcc a' b' ∧
      |max (min a' b') (min u (max a' b')) - u| < δ := by
  have hL : min a' b' ≤ max a' b' := min_le_max
  refine ⟨?_, ?_⟩
  · rw [uIcc]
    exact ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩
  · rw [mem_uIcc] at hu
    rw [abs_lt] at ha hb ⊢
    have h1 : min a' b' < u + δ := by
      rcases hu with hu | hu
      · exact (min_le_left _ _).trans_lt (by linarith)
      · exact (min_le_right _ _).trans_lt (by linarith)
    have h2 : u - δ < max a' b' := by
      rcases hu with hu | hu
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    constructor
    · have : u - δ < max (min a' b') (min u (max a' b')) :=
        lt_max_of_lt_right (lt_min (by linarith) h2)
      linarith
    · have : max (min a' b') (min u (max a' b')) < u + δ :=
        max_lt h1 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
      linarith

/-- The comparison core of the window argument: if two states have nearby parameters inside a
compact box of the effective domain, and the second state's sample sizes exceed the first's by
at most `K`, then `Γ` at the second state exceeds `Γ` at the first by at most
`2Lη + 2K(B+η)`. -/
private lemma gammaRate_compare {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (x y : Fin M)
    (lo hi cx dx cy dy : ℝ)
    (hdx : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cx dx, (v, s) ∈ effDom Fam x)
    (hdy : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cy dy, (v, s) ∈ effDom Fam y)
    (hΘx : Icc cx dx ⊆ Θ x) (hΘy : Icc cy dy ⊆ Θ y)
    (hlx : Icc cx dx ⊆ Icc lo hi) (hly : Icc cy dy ⊆ Icc lo hi)
    (B η δ : ℝ) (hη : 0 ≤ η)
    (hBx : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cx dx, (rateI Fam x v s).toReal ≤ B)
    (hBy : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cy dy, (rateI Fam y v s).toReal ≤ B)
    (hcx : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cx dx, ∀ v' ∈ Icc lo hi, ∀ s' ∈ Icc cx dx,
      |v - v'| < δ → |s - s'| < δ → |(rateI Fam x v s).toReal - (rateI Fam x v' s').toReal| < η)
    (hcy : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cy dy, ∀ v' ∈ Icc lo hi, ∀ s' ∈ Icc cy dy,
      |v - v'| < δ → |s - s'| < δ → |(rateI Fam y v s).toReal - (rateI Fam y v' s').toReal| < η)
    (N1 N2 : Fin M → ℕ) (θ1 θ2 : Fin M → ℝ)
    (h1x : θ1 x ∈ Icc cx dx) (h1y : θ1 y ∈ Icc cy dy)
    (h2x : θ2 x ∈ Icc cx dx) (h2y : θ2 y ∈ Icc cy dy)
    (hδx : |θ1 x - θ2 x| < δ) (hδy : |θ1 y - θ2 y| < δ)
    (K L : ℝ) (hK : 0 ≤ K)
    (hKx : (N2 x : ℝ) ≤ N1 x + K) (hKy : (N2 y : ℝ) ≤ N1 y + K)
    (hLx : (N1 x : ℝ) ≤ L) (hLy : (N1 y : ℝ) ≤ L) :
    gammaRate Fam N2 θ2 x y ≤
      gammaRate Fam N1 θ1 x y + ENNReal.ofReal (2 * L * η + 2 * K * (B + η)) := by
  have hseg : ∀ θ : Fin M → ℝ, θ x ∈ Icc cx dx → θ y ∈ Icc cy dy →
      ∀ u ∈ uIcc (θ x) (θ y), u ∈ Icc lo hi := by
    intro θ hx hy u hu
    have := hlx hx; have := hly hy
    rcases mem_uIcc.1 hu with h | h
    · exact ⟨by linarith [h.1, (hlx hx).1], by linarith [h.2, (hly hy).2]⟩
    · exact ⟨by linarith [h.1, (hly hy).1], by linarith [h.2, (hlx hx).2]⟩
  set u1 := root Fam N1 θ1 x y
  have hu1 : u1 ∈ uIcc (θ1 x) (θ1 y) :=
    root_spec_of_mem' Fam hFam μ Θ a b hΘ N1 θ1 x y (hΘx h1x) (hΘy h1y)
  have hu1' := hseg θ1 h1x h1y u1 hu1
  obtain ⟨hv, hvd⟩ := clamp_near (θ1 x) (θ1 y) (θ2 x) (θ2 y) u1 δ hu1 hδx hδy
  set v := max (min (θ2 x) (θ2 y)) (min u1 (max (θ2 x) (θ2 y)))
  have hv' := hseg θ2 h2x h2y v hv
  have hΓ1 : gammaRate Fam N1 θ1 x y = ENNReal.ofReal ((N1 x : ℝ) * (rateI Fam x u1 (θ1 x)).toReal +
      (N1 y : ℝ) * (rateI Fam y u1 (θ1 y)).toReal) :=
    phi_eq_ofReal Fam hFam N1 θ1 x y u1 (hdx _ hu1' _ h1x) (hdy _ hu1' _ h1y)
  have hΓ2 : gammaRate Fam N2 θ2 x y ≤ ENNReal.ofReal ((N2 x : ℝ) * (rateI Fam x v (θ2 x)).toReal +
      (N2 y : ℝ) * (rateI Fam y v (θ2 y)).toReal) := by
    rw [← phi_eq_ofReal Fam hFam N2 θ2 x y v (hdx _ hv' _ h2x) (hdy _ hv' _ h2y)]
    obtain ⟨hix, hmx⟩ := hΘ.2.1 x _ (hΘx h2x)
    obtain ⟨hiy, hmy⟩ := hΘ.2.1 y _ (hΘy h2y)
    exact gammaRate_le_of_mem_uIcc Fam N2 θ2 x y (hFam _ _) hix hmx (hFam _ _) hiy hmy
      (fun u hu => hdx _ (hseg θ2 h2x h2y u hu) _ h2x)
      (fun u hu => hdy _ (hseg θ2 h2x h2y u hu) _ h2y) v hv
  rw [hΓ1, ← ENNReal.ofReal_add (by
      have := rateI_toReal_nonneg' Fam hFam x u1 (θ1 x)
      have := rateI_toReal_nonneg' Fam hFam y u1 (θ1 y); positivity)
    (by
      have := (rateI_toReal_nonneg' Fam hFam x u1 (θ1 x)).trans (hBx _ hu1' _ h1x)
      have hL0 : (0:ℝ) ≤ L := (Nat.cast_nonneg _).trans hLx
      positivity)]
  refine hΓ2.trans (ENNReal.ofReal_le_ofReal ?_)
  -- real inequality
  set A1 := (rateI Fam x u1 (θ1 x)).toReal
  set A2 := (rateI Fam x v (θ2 x)).toReal
  set C1 := (rateI Fam y u1 (θ1 y)).toReal
  set C2 := (rateI Fam y v (θ2 y)).toReal
  have hA1 : 0 ≤ A1 := rateI_toReal_nonneg' Fam hFam x _ _
  have hA2 : 0 ≤ A2 := rateI_toReal_nonneg' Fam hFam x _ _
  have hC1 : 0 ≤ C1 := rateI_toReal_nonneg' Fam hFam y _ _
  have hC2 : 0 ≤ C2 := rateI_toReal_nonneg' Fam hFam y _ _
  have hA1B : A1 ≤ B := hBx _ hu1' _ h1x
  have hC1B : C1 ≤ B := hBy _ hu1' _ h1y
  have hA : A2 ≤ A1 + η := by
    have := hcx v hv' (θ2 x) h2x u1 hu1' (θ1 x) h1x hvd (by rwa [abs_sub_comm])
    linarith [le_abs_self (A2 - A1)]
  have hC : C2 ≤ C1 + η := by
    have := hcy v hv' (θ2 y) h2y u1 hu1' (θ1 y) h1y hvd (by rwa [abs_sub_comm])
    linarith [le_abs_self (C2 - C1)]
  have hN2x : (0:ℝ) ≤ N2 x := Nat.cast_nonneg _
  have hN2y : (0:ℝ) ≤ N2 y := Nat.cast_nonneg _
  have hN1x : (0:ℝ) ≤ N1 x := Nat.cast_nonneg _
  have hN1y : (0:ℝ) ≤ N1 y := Nat.cast_nonneg _
  have ex : (N2 x : ℝ) * A2 ≤ N1 x * A1 + L * η + K * (B + η) := by
    calc (N2 x : ℝ) * A2 ≤ (N1 x + K) * (A1 + η) :=
          mul_le_mul hKx hA hA2 (by positivity)
      _ = N1 x * A1 + N1 x * η + K * (A1 + η) := by ring
      _ ≤ N1 x * A1 + L * η + K * (B + η) := by
          gcongr
  have ey : (N2 y : ℝ) * C2 ≤ N1 y * C1 + L * η + K * (B + η) := by
    calc (N2 y : ℝ) * C2 ≤ (N1 y + K) * (C1 + η) :=
          mul_le_mul hKy hC hC2 (by positivity)
      _ = N1 y * C1 + N1 y * η + K * (C1 + η) := by ring
      _ ≤ N1 y * C1 + L * η + K * (B + η) := by
          gcongr
  linarith

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b) (xs : ℕ → Fin M) (θ : ℕ → Fin M → ℝ) (x y : Fin M)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    ∀ ε' > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (1 - ε) * (n : ℝ) ≤ t → t ≤ n →
      gammaRate Fam (sampleCount xs n) (θ n) x y ≤
          gammaRate Fam (sampleCount xs t) (θ t) x y + ENNReal.ofReal (ε' * n) ∧
        gammaRate Fam (sampleCount xs t) (θ t) x y ≤
          gammaRate Fam (sampleCount xs n) (θ n) x y + ENNReal.ofReal (ε' * n) := by
  intro ε' hε'
  set r := min (min ((μ x - a x) / 2) ((b x - μ x) / 2)) (min ((μ y - a y) / 2) ((b y - μ y) / 2))
  have hr1 : r ≤ (μ x - a x) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ (b x - μ x) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ (μ y - a y) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ (b y - μ y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrpos : 0 < r := lt_min (lt_min (by linarith [hμx.1]) (by linarith [hμx.2]))
    (lt_min (by linarith [hμy.1]) (by linarith [hμy.2]))
  have hJx : Icc (μ x - r) (μ x + r) ⊆ Icc (a x) (b x) := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hJy : Icc (μ y - r) (μ y + r) ⊆ Icc (a y) (b y) := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hΘx : Icc (μ x - r) (μ x + r) ⊆ Θ x := fun v hv => (hΘ.1 x).2.2.1 (hJx hv)
  have hΘy : Icc (μ y - r) (μ y + r) ⊆ Θ y := fun v hv => (hΘ.1 y).2.2.1 (hJy hv)
  set lo := min (μ x) (μ y) - r
  set hi := max (μ x) (μ y) + r
  have hlo : lo ∈ Θ x ∨ lo ∈ Θ y := by
    rcases le_total (μ x) (μ y) with h | h
    · left; apply hΘx; simp only [lo, min_eq_left h]; constructor <;> linarith
    · right; apply hΘy; simp only [lo, min_eq_right h]; constructor <;> linarith
  have hhi : hi ∈ Θ x ∨ hi ∈ Θ y := by
    rcases le_total (μ x) (μ y) with h | h
    · right; apply hΘy; simp only [hi, max_eq_right h]; constructor <;> linarith
    · left; apply hΘx; simp only [hi, max_eq_left h]; constructor <;> linarith
  have hdomgen : ∀ (z : Fin M) (c : ℝ), Icc (c - r) (c + r) ⊆ Θ z → min (μ x) (μ y) ≤ c →
      c ≤ max (μ x) (μ y) → ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (c - r) (c + r), (v, s) ∈ effDom Fam z := by
    intro z c hΘz hc1 hc2 v hv s hs
    have hsΘ := hΘz hs
    have hslo : lo ≤ s := by simp only [lo]; linarith [hs.1]
    have hshi : s ≤ hi := by simp only [hi]; linarith [hs.2]
    have key : ∀ e, (e ∈ Θ x ∨ e ∈ Θ y) → v ∈ uIcc s e → (v, s) ∈ effDom Fam z := by
      intro e he hve
      rcases he with he | he
      · exact hΘ.2.2 z x s hsΘ e he v hve
      · exact hΘ.2.2 z y s hsΘ e he v hve
    rcases le_total v s with h | h
    · exact key lo hlo (by rw [uIcc_comm, uIcc_of_le hslo]; exact ⟨hv.1, h⟩)
    · exact key hi hhi (by rw [uIcc_of_le hshi]; exact ⟨h, hv.2⟩)
  have hdx := hdomgen x (μ x) hΘx (min_le_left _ _) (le_max_left _ _)
  have hdy := hdomgen y (μ y) hΘy (min_le_right _ _) (le_max_right _ _)
  have hlx : Icc (μ x - r) (μ x + r) ⊆ Icc lo hi := fun v hv =>
    ⟨by simp only [lo]; linarith [hv.1, min_le_left (μ x) (μ y)],
     by simp only [hi]; linarith [hv.2, le_max_left (μ x) (μ y)]⟩
  have hly : Icc (μ y - r) (μ y + r) ⊆ Icc lo hi := fun v hv =>
    ⟨by simp only [lo]; linarith [hv.1, min_le_right (μ x) (μ y)],
     by simp only [hi]; linarith [hv.2, le_max_right (μ x) (μ y)]⟩
  obtain ⟨⟨Bx, hBx⟩, hux⟩ := rate_box Fam hFam a b hA2 x lo hi _ _ hJx hdx
  obtain ⟨⟨By, hBy⟩, huy⟩ := rate_box Fam hFam a b hA2 y lo hi _ _ hJy hdy
  set η := ε' / 8 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δx, hδx, hcx⟩ := hux η hη
  obtain ⟨δy, hδy, hcy⟩ := huy η hη
  set δ := min δx δy
  have hδ : 0 < δ := lt_min hδx hδy
  set B := max (max Bx By) 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBx' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μ x - r) (μ x + r), (rateI Fam x v s).toReal ≤ B :=
    fun v hv s hs => (hBx v hv s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBy' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μ y - r) (μ y + r), (rateI Fam y v s).toReal ≤ B :=
    fun v hv s hs => (hBy v hv s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hcx' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μ x - r) (μ x + r), ∀ v' ∈ Icc lo hi,
      ∀ s' ∈ Icc (μ x - r) (μ x + r), |v - v'| < δ → |s - s'| < δ →
        |(rateI Fam x v s).toReal - (rateI Fam x v' s').toReal| < η :=
    fun v hv s hs v' hv' s' hs' h1 h2 => hcx v hv s hs v' hv' s' hs'
      (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))
  have hcy' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μ y - r) (μ y + r), ∀ v' ∈ Icc lo hi,
      ∀ s' ∈ Icc (μ y - r) (μ y + r), |v - v'| < δ → |s - s'| < δ →
        |(rateI Fam y v s).toReal - (rateI Fam y v' s').toReal| < η :=
    fun v hv s hs v' hv' s' hs' h1 h2 => hcy v hv s hs v' hv' s' hs'
      (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _))
  set ε := min (1 / 2 : ℝ) (ε' / (8 * (B + η + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεB : ε * (B + η) ≤ ε' / 8 := by
    have h1 : ε ≤ ε' / (8 * (B + η + 1)) := min_le_right _ _
    have h2 : ε * (8 * (B + η + 1)) ≤ ε' := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  refine ⟨ε, hε, ?_⟩
  -- the means eventually stay in the boxes, within `δ/2` of the limits
  have evx : ∀ᶠ m in atTop, θ m x ∈ Icc (μ x - r) (μ x + r) ∧ |θ m x - μ x| < δ / 2 := by
    have h1 : ∀ᶠ m in atTop, θ m x ∈ Icc (μ x - r) (μ x + r) :=
      hθx (Icc_mem_nhds (by linarith) (by linarith))
    have h2 := (Metric.tendsto_nhds.1 hθx) (δ / 2) (by positivity)
    filter_upwards [h1, h2] with m h1 h2
    exact ⟨h1, by rwa [Real.dist_eq] at h2⟩
  have evy : ∀ᶠ m in atTop, θ m y ∈ Icc (μ y - r) (μ y + r) ∧ |θ m y - μ y| < δ / 2 := by
    have h1 : ∀ᶠ m in atTop, θ m y ∈ Icc (μ y - r) (μ y + r) :=
      hθy (Icc_mem_nhds (by linarith) (by linarith))
    have h2 := (Metric.tendsto_nhds.1 hθy) (δ / 2) (by positivity)
    filter_upwards [h1, h2] with m h1 h2
    exact ⟨h1, by rwa [Real.dist_eq] at h2⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (evx.and evy)
  filter_upwards [eventually_ge_atTop (2 * n0)] with n hn
  intro t ht1 ht2
  have htn0 : n0 ≤ t := by
    have h1 : (2 * n0 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (n : ℝ) / 2 ≤ t := by nlinarith
    have h3 : (n0 : ℝ) ≤ t := by push_cast at h1; linarith
    exact_mod_cast h3
  obtain ⟨⟨hnx, hnx'⟩, ⟨hny, hny'⟩⟩ := hn0 n (by omega)
  obtain ⟨⟨htx, htx'⟩, ⟨hty, hty'⟩⟩ := hn0 t htn0
  have dx : |θ t x - θ n x| < δ := by
    rw [abs_lt] at hnx' htx' ⊢; constructor <;> linarith
  have dy : |θ t y - θ n y| < δ := by
    rw [abs_lt] at hny' hty' ⊢; constructor <;> linarith
  have dx' : |θ n x - θ t x| < δ := by rwa [abs_sub_comm]
  have dy' : |θ n y - θ t y| < δ := by rwa [abs_sub_comm]
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have htnR : (t : ℝ) ≤ n := by exact_mod_cast ht2
  have hcnt : ∀ z, (sampleCount xs n z : ℝ) ≤ sampleCount xs t z + ((n : ℝ) - t) := by
    intro z
    have := sampleCount_le_add xs z t n ht2
    have h' : ((sampleCount xs n z : ℕ) : ℝ) ≤ ((sampleCount xs t z + (n - t) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_sub ht2] at h'
    exact h'
  have hcnt' : ∀ z, (sampleCount xs t z : ℝ) ≤ sampleCount xs n z + 0 := by
    intro z; rw [add_zero]; exact_mod_cast sampleCount_mono' xs z ht2
  have hLt : ∀ z, (sampleCount xs t z : ℝ) ≤ n := fun z =>
    (by exact_mod_cast sampleCount_le_self xs z t : (sampleCount xs t z : ℝ) ≤ t).trans htnR
  have hLn : ∀ z, (sampleCount xs n z : ℝ) ≤ n := fun z => by
    exact_mod_cast sampleCount_le_self xs z n
  constructor
  · have := gammaRate_compare Fam hFam μ Θ a b hΘ x y lo hi _ _ _ _ hdx hdy hΘx hΘy hlx hly
      B η δ hη.le hBx' hBy' hcx' hcy' (sampleCount xs t) (sampleCount xs n) (θ t) (θ n)
      htx hty hnx hny dx dy ((n : ℝ) - t) n (by linarith) (hcnt x) (hcnt y) (hLt x) (hLt y)
    refine this.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    have hk : (n : ℝ) - t ≤ ε * n := by linarith
    have : ((n : ℝ) - t) * (B + η) ≤ ε * n * (B + η) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have : ε * n * (B + η) ≤ ε' / 8 * n := by nlinarith
    rw [hηdef]; nlinarith
  · have := gammaRate_compare Fam hFam μ Θ a b hΘ x y lo hi _ _ _ _ hdx hdy hΘx hΘy hlx hly
      B η δ hη.le hBx' hBy' hcx' hcy' (sampleCount xs n) (sampleCount xs t) (θ n) (θ t)
      hnx hny htx hty dx' dy' 0 n le_rfl (hcnt' x) (hcnt' y) (hLn x) (hLn y)
    refine this.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    rw [hηdef]; nlinarith

