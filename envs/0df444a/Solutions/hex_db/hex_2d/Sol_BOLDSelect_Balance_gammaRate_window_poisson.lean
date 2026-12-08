-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_window_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:32:03.753486+00:00
-- url     : https://prove2.me/submissions/918da01b-de4b-4e51-b7ba-37b0eb00c8d6

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma bu_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma bu_psi_pos (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) (hne : v ≠ θ) :
    0 < v * Real.log (v / θ) - v + θ := by
  have hne1 : θ / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hθ hv) hne1
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) < v * (θ / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma bu_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v θ : ℝ) (hθ : 0 < θ) (hv : 0 < v) :
    rateE Fam x v θ = ENNReal.ofReal (v * Real.log (v / θ) - v + θ) := by
  unfold rateE
  rw [rateI_poisson Fam hFam x v θ hθ, if_pos hv]
  exact EReal.real_coe_toENNReal _


noncomputable def pw_psi (v s : ℝ) : ℝ := v * Real.log (v / s) - v + s

lemma pw_psi_nonneg (v s : ℝ) (hv : 0 < v) (hs : 0 < s) : 0 ≤ pw_psi v s :=
  bu_psi_nonneg v s hv hs

lemma pw_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v s : ℝ) (hs : 0 < s) (hv : 0 < v) :
    rateE Fam x v s = ENNReal.ofReal (pw_psi v s) :=
  bu_rate Fam hFam x v s hs hv

lemma pw_U_mem (A B p q : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) (hp : 0 < p) (hq : 0 < q) :
    Real.exp ((A * Real.log p + B * Real.log q) / (A + B)) ∈ uIcc p q := by
  set L := (A * Real.log p + B * Real.log q) / (A + B) with hL
  have key : (A + B) * L = A * Real.log p + B * Real.log q := by rw [hL]; field_simp
  rcases le_total p q with h | h
  · have hl : Real.log p ≤ Real.log q := Real.log_le_log hp h
    rw [uIcc_of_le h]
    have h1 : Real.log p ≤ L := by nlinarith
    have h2 : L ≤ Real.log q := by nlinarith
    constructor
    · calc p = Real.exp (Real.log p) := (Real.exp_log hp).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h1
    · calc Real.exp L ≤ Real.exp (Real.log q) := Real.exp_le_exp.mpr h2
        _ = q := Real.exp_log hq
  · have hl : Real.log q ≤ Real.log p := Real.log_le_log hq h
    rw [uIcc_of_ge h]
    have h1 : Real.log q ≤ L := by nlinarith
    have h2 : L ≤ Real.log p := by nlinarith
    constructor
    · calc q = Real.exp (Real.log q) := (Real.exp_log hq).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h1
    · calc Real.exp L ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr h2
        _ = p := Real.exp_log hp

lemma pw_root_mem {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y) :
    root Fam N θ x y ∈ uIcc (θ x) (θ y) := by
  rcases Nat.eq_zero_or_pos (N x + N y) with h0 | hN
  · have hx0 : N x = 0 := by omega
    have hy0 : N y = 0 := by omega
    have hex : ∃ u ∈ uIcc (θ x) (θ y),
        (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 :=
      ⟨θ x, left_mem_uIcc, by rw [hx0, hy0]; simp⟩
    unfold root
    rw [dif_pos hex]
    exact hex.choose_spec.1
  · rw [(gammaRate_poisson Fam hFam N θ x y hθx hθy hN _ rfl).1]
    exact pw_U_mem _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hN) hθx hθy

lemma pw_pos_of_mem (p q u : ℝ) (hp : 0 < p) (hq : 0 < q) (hu : u ∈ uIcc p q) : 0 < u := by
  rcases le_total p q with h | h
  · rw [uIcc_of_le h] at hu; linarith [hu.1]
  · rw [uIcc_of_ge h] at hu; linarith [hu.1]

lemma pw_eq {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y) :
    gammaRate Fam N θ x y = ENNReal.ofReal ((N x : ℝ) * pw_psi (root Fam N θ x y) (θ x) +
      (N y : ℝ) * pw_psi (root Fam N θ x y) (θ y)) := by
  have hu := pw_pos_of_mem _ _ _ hθx hθy (pw_root_mem Fam hFam N θ x y hθx hθy)
  unfold gammaRate
  rw [pw_rate Fam hFam x _ _ hθx hu, pw_rate Fam hFam y _ _ hθy hu,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (pw_psi_nonneg _ _ hu hθx))
      (mul_nonneg (Nat.cast_nonneg _) (pw_psi_nonneg _ _ hu hθy)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

lemma pw_le {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (v : ℝ) (hv : 0 < v) :
    gammaRate Fam N θ x y ≤ ENNReal.ofReal ((N x : ℝ) * pw_psi v (θ x) + (N y : ℝ) * pw_psi v (θ y)) := by
  rcases Nat.eq_zero_or_pos (N x + N y) with h0 | hN
  · have hx0 : N x = 0 := by omega
    have hy0 : N y = 0 := by omega
    unfold gammaRate
    rw [hx0, hy0]; simp
  set A : ℝ := (N x : ℝ) with hA
  set B : ℝ := (N y : ℝ) with hB
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hAB : 0 < A + B := by rw [hA, hB]; exact_mod_cast hN
  set L : ℝ := (A * Real.log (θ x) + B * Real.log (θ y)) / (A + B) with hL
  set U : ℝ := Real.exp L with hU
  obtain ⟨-, hg⟩ := gammaRate_poisson Fam hFam N θ x y hθx hθy hN U rfl
  rw [hg]
  apply ENNReal.ofReal_le_ofReal
  have hU0 : 0 < U := Real.exp_pos _
  have hlogU : Real.log U = L := by rw [hU, Real.log_exp]
  have key : (A + B) * L = A * Real.log (θ x) + B * Real.log (θ y) := by
    rw [hL]; field_simp
  have hψ := bu_psi_nonneg v U hv hU0
  rw [Real.log_div hv.ne' hU0.ne', hlogU] at hψ
  unfold pw_psi
  rw [Real.log_div hv.ne' hθx.ne', Real.log_div hv.ne' hθy.ne']
  have e : A * (v * (Real.log v - Real.log (θ x)) - v + θ x) +
      B * (v * (Real.log v - Real.log (θ y)) - v + θ y) -
      (A * θ x + B * θ y - (A + B) * U) = (A + B) * (v * (Real.log v - L) - v + U) := by
    linear_combination v * key
  nlinarith [mul_nonneg hAB.le hψ]

/-- `ψ` is bounded and uniformly continuous on a compact box of positive reals. -/
lemma pw_box (p q c d : ℝ) (hp : 0 < p) (hc : 0 < c) :
    (∃ B : ℝ, ∀ v ∈ Icc p q, ∀ s ∈ Icc c d, pw_psi v s ≤ B) ∧
      ∀ η > 0, ∃ δ > 0, ∀ v ∈ Icc p q, ∀ s ∈ Icc c d, ∀ v' ∈ Icc p q, ∀ s' ∈ Icc c d,
        |v - v'| < δ → |s - s'| < δ → |pw_psi v s - pw_psi v' s'| < η := by
  set K := Icc p q ×ˢ Icc c d
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun z : ℝ × ℝ => pw_psi z.1 z.2) K := by
    intro z hz
    have h1 : z.1 ≠ 0 := by linarith [hz.1.1]
    have h2 : z.2 ≠ 0 := by linarith [hz.2.1]
    have hf : ContinuousAt (fun w : ℝ × ℝ => w.1) z := continuous_fst.continuousAt
    have hs : ContinuousAt (fun w : ℝ × ℝ => w.2) z := continuous_snd.continuousAt
    have hd : z.1 / z.2 ≠ 0 := div_ne_zero h1 h2
    exact (((hf.mul ((hf.div hs h2).log hd)).sub hf).add hs).continuousWithinAt
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
    exact ⟨B, fun v hv s hs => (le_abs_self _).trans (by
      have := hB (v, s) ⟨hv, hs⟩; rwa [Real.norm_eq_abs] at this)⟩
  · intro η hη
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hcont)
      η hη
    refine ⟨δ, hδ, fun v hv s hs v' hv' s' hs' h1 h2 => ?_⟩
    have := h (v, s) ⟨hv, hs⟩ (v', s') ⟨hv', hs'⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2)
    rwa [Real.dist_eq] at this

lemma sampleCount_le_add {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (t n : ℕ) (h : t ≤ n) :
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

lemma sampleCount_mono' {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) {t n : ℕ} (h : t ≤ n) :
    sampleCount xs t z ≤ sampleCount xs n z := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma sampleCount_le_self {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (n : ℕ) :
    sampleCount xs n z ≤ n := by
  unfold sampleCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- clamp of a point of one segment onto a nearby segment -/
lemma clamp_near (a b a' b' u δ : ℝ) (hu : u ∈ uIcc a b) (ha : |a - a'| < δ) (hb : |b - b'| < δ) :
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



lemma pw_compare {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x y : Fin M) (lo hi cx dx cy dy : ℝ) (hlo : 0 < lo) (hcx0 : 0 < cx) (hcy0 : 0 < cy)
    (hlx : Icc cx dx ⊆ Icc lo hi) (hly : Icc cy dy ⊆ Icc lo hi)
    (B η δ : ℝ) (hη : 0 ≤ η)
    (hBx : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cx dx, pw_psi v s ≤ B)
    (hBy : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cy dy, pw_psi v s ≤ B)
    (hcx : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cx dx, ∀ v' ∈ Icc lo hi, ∀ s' ∈ Icc cx dx,
      |v - v'| < δ → |s - s'| < δ → |pw_psi v s - pw_psi v' s'| < η)
    (hcy : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc cy dy, ∀ v' ∈ Icc lo hi, ∀ s' ∈ Icc cy dy,
      |v - v'| < δ → |s - s'| < δ → |pw_psi v s - pw_psi v' s'| < η)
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
    rcases mem_uIcc.1 hu with h | h
    · exact ⟨by linarith [h.1, (hlx hx).1], by linarith [h.2, (hly hy).2]⟩
    · exact ⟨by linarith [h.1, (hly hy).1], by linarith [h.2, (hlx hx).2]⟩
  have p1x : 0 < θ1 x := by linarith [h1x.1]
  have p1y : 0 < θ1 y := by linarith [h1y.1]
  have p2x : 0 < θ2 x := by linarith [h2x.1]
  have p2y : 0 < θ2 y := by linarith [h2y.1]
  set u1 := root Fam N1 θ1 x y
  have hu1 : u1 ∈ uIcc (θ1 x) (θ1 y) := pw_root_mem Fam hFam N1 θ1 x y p1x p1y
  have hu1' := hseg θ1 h1x h1y u1 hu1
  obtain ⟨hv, hvd⟩ := clamp_near (θ1 x) (θ1 y) (θ2 x) (θ2 y) u1 δ hu1 hδx hδy
  set v := max (min (θ2 x) (θ2 y)) (min u1 (max (θ2 x) (θ2 y)))
  have hv' := hseg θ2 h2x h2y v hv
  have hv0 : 0 < v := by linarith [hv'.1]
  have hu0 : 0 < u1 := by linarith [hu1'.1]
  have hΓ1 := pw_eq Fam hFam N1 θ1 x y p1x p1y
  have hΓ2 := pw_le Fam hFam N2 θ2 x y p2x p2y v hv0
  set A1 := pw_psi u1 (θ1 x)
  set A2 := pw_psi v (θ2 x)
  set C1 := pw_psi u1 (θ1 y)
  set C2 := pw_psi v (θ2 y)
  have hA1 : 0 ≤ A1 := pw_psi_nonneg _ _ hu0 p1x
  have hA2 : 0 ≤ A2 := pw_psi_nonneg _ _ hv0 p2x
  have hC1 : 0 ≤ C1 := pw_psi_nonneg _ _ hu0 p1y
  have hC2 : 0 ≤ C2 := pw_psi_nonneg _ _ hv0 p2y
  rw [hΓ1, ← ENNReal.ofReal_add (by positivity)
    (by
      have := hA1.trans (hBx _ hu1' _ h1x)
      have hL0 : (0:ℝ) ≤ L := (Nat.cast_nonneg _).trans hLx
      positivity)]
  refine hΓ2.trans (ENNReal.ofReal_le_ofReal ?_)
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


end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (xs : ℕ → Fin M) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx) (hμy : 0 < μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∀ ε' > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (1 - ε) * (n : ℝ) ≤ t → t ≤ n →
      gammaRate Fam (sampleCount xs n) (θ n) x y ≤
          gammaRate Fam (sampleCount xs t) (θ t) x y + ENNReal.ofReal (ε' * n) ∧
        gammaRate Fam (sampleCount xs t) (θ t) x y ≤
          gammaRate Fam (sampleCount xs n) (θ n) x y + ENNReal.ofReal (ε' * n) := by
  intro ε' hε'
  set r := min μx μy / 2 with hr
  have hm : 0 < min μx μy := lt_min hμx hμy
  have hrpos : 0 < r := by rw [hr]; linarith
  have hrx : r ≤ μx / 2 := by rw [hr]; linarith [min_le_left μx μy]
  have hry : r ≤ μy / 2 := by rw [hr]; linarith [min_le_right μx μy]
  set lo := min μx μy - r with hlo
  set hi := max μx μy + r with hhi
  have hlo0 : 0 < lo := by rw [hlo, hr]; linarith
  have hcx0 : 0 < μx - r := by linarith
  have hcy0 : 0 < μy - r := by linarith
  have hlx : Icc (μx - r) (μx + r) ⊆ Icc lo hi := fun v hv =>
    ⟨by rw [hlo]; linarith [hv.1, min_le_left μx μy],
     by rw [hhi]; linarith [hv.2, le_max_left μx μy]⟩
  have hly : Icc (μy - r) (μy + r) ⊆ Icc lo hi := fun v hv =>
    ⟨by rw [hlo]; linarith [hv.1, min_le_right μx μy],
     by rw [hhi]; linarith [hv.2, le_max_right μx μy]⟩
  obtain ⟨⟨Bx, hBx⟩, hux⟩ := pw_box lo hi (μx - r) (μx + r) hlo0 hcx0
  obtain ⟨⟨By, hBy⟩, huy⟩ := pw_box lo hi (μy - r) (μy + r) hlo0 hcy0
  set η := ε' / 8 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δx, hδx, hcx⟩ := hux η hη
  obtain ⟨δy, hδy, hcy⟩ := huy η hη
  set δ := min δx δy
  have hδ : 0 < δ := lt_min hδx hδy
  set B := max (max Bx By) 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBx' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μx - r) (μx + r), pw_psi v s ≤ B :=
    fun v hv s hs => (hBx v hv s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBy' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μy - r) (μy + r), pw_psi v s ≤ B :=
    fun v hv s hs => (hBy v hv s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hcx' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μx - r) (μx + r), ∀ v' ∈ Icc lo hi,
      ∀ s' ∈ Icc (μx - r) (μx + r), |v - v'| < δ → |s - s'| < δ →
        |pw_psi v s - pw_psi v' s'| < η :=
    fun v hv s hs v' hv' s' hs' h1 h2 => hcx v hv s hs v' hv' s' hs'
      (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))
  have hcy' : ∀ v ∈ Icc lo hi, ∀ s ∈ Icc (μy - r) (μy + r), ∀ v' ∈ Icc lo hi,
      ∀ s' ∈ Icc (μy - r) (μy + r), |v - v'| < δ → |s - s'| < δ →
        |pw_psi v s - pw_psi v' s'| < η :=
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
  have evx : ∀ᶠ m in atTop, θ m x ∈ Icc (μx - r) (μx + r) ∧ |θ m x - μx| < δ / 2 := by
    have h1 : ∀ᶠ m in atTop, θ m x ∈ Icc (μx - r) (μx + r) :=
      hθx (Icc_mem_nhds (by linarith) (by linarith))
    have h2 := (Metric.tendsto_nhds.1 hθx) (δ / 2) (by positivity)
    filter_upwards [h1, h2] with m h1 h2
    exact ⟨h1, by rwa [Real.dist_eq] at h2⟩
  have evy : ∀ᶠ m in atTop, θ m y ∈ Icc (μy - r) (μy + r) ∧ |θ m y - μy| < δ / 2 := by
    have h1 : ∀ᶠ m in atTop, θ m y ∈ Icc (μy - r) (μy + r) :=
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
  · have := pw_compare Fam hFam x y lo hi _ _ _ _ hlo0 hcx0 hcy0 hlx hly
      B η δ hη.le hBx' hBy' hcx' hcy' (sampleCount xs t) (sampleCount xs n) (θ t) (θ n)
      htx hty hnx hny dx dy ((n : ℝ) - t) n (by linarith) (hcnt x) (hcnt y) (hLt x) (hLt y)
    refine this.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    have hk : (n : ℝ) - t ≤ ε * n := by linarith
    have : ((n : ℝ) - t) * (B + η) ≤ ε * n * (B + η) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have : ε * n * (B + η) ≤ ε' / 8 * n := by nlinarith
    rw [hηdef]; nlinarith
  · have := pw_compare Fam hFam x y lo hi _ _ _ _ hlo0 hcx0 hcy0 hlx hly
      B η δ hη.le hBx' hBy' hcx' hcy' (sampleCount xs n) (sampleCount xs t) (θ n) (θ t)
      hnx hny htx hty dx' dy' 0 n le_rfl (hcnt' x) (hcnt' y) (hLn x) (hLn y)
    refine this.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    rw [hηdef]; nlinarith



