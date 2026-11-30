-- Prove2me | solution 1 for RobustFracMP.claim_3_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:39:21.206903+00:00
-- url     : https://prove2.me/submissions/8a931141-b2e1-4eef-8321-35d41a9d1482

import Mathlib
import Definitions.hex_fe.hex_c9.Def_RobustFracMP_fracCost
import Definitions.hex_8c.hex_90.Def_RobustFracMP_optFL
import Definitions.hex_e0.hex_c9.Def_RobustFracMP_mpOutput
import Definitions.hex_07.hex_51.Def_RobustFracMP_ball
import Definitions.hex_79.hex_a0.Def_RobustFracMP_ring
import Definitions.hex_b5.hex_85.Def_RobustFracMP_xBeta

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RobustFracMP
namespace Core

/-- the left-hand side of (8) -/
noncomputable def Phi {P : Type*} [Fintype P] (z : ℕ) (D : P → P → ℝ) (β : ℝ) (p : P) (r : ℝ) :
    ℝ := ∑ q, max (r - β * D p q ^ z) 0

section
variable {P : Type*} [Fintype P] (z : ℕ) (D : P → P → ℝ) (β : ℝ) (p : P)

theorem Phi_mono {r s : ℝ} (h : r ≤ s) : Phi z D β p r ≤ Phi z D β p s := by
  unfold Phi
  apply Finset.sum_le_sum
  intro q _
  exact max_le_max (by linarith) le_rfl

theorem Phi_le_add {r s : ℝ} (h : r ≤ s) :
    Phi z D β p s ≤ Phi z D β p r + (Fintype.card P : ℝ) * (s - r) := by
  unfold Phi
  have : ∀ q, max (s - β * D p q ^ z) 0 ≤ max (r - β * D p q ^ z) 0 + (s - r) := by
    intro q
    rcases le_total (s - β * D p q ^ z) 0 with h1 | h1
    · rw [max_eq_right h1]; have := le_max_right (r - β * D p q ^ z) 0; linarith
    · rw [max_eq_left h1]; have := le_max_left (r - β * D p q ^ z) 0; linarith
  calc ∑ q, max (s - β * D p q ^ z) 0 ≤ ∑ q, (max (r - β * D p q ^ z) 0 + (s - r)) :=
        Finset.sum_le_sum (fun q _ => this q)
    _ = _ := by rw [Finset.sum_add_distrib]; simp; ring

theorem Phi_nonneg (r : ℝ) : 0 ≤ Phi z D β p r :=
  Finset.sum_nonneg (fun q _ => le_max_right _ _)

variable {z D β p}

theorem Phi_neg_eq (hβ : 0 ≤ β) (hD : ∀ p q, 0 ≤ D p q) {r : ℝ} (hr : r ≤ 0) :
    Phi z D β p r = 0 := by
  unfold Phi
  apply Finset.sum_eq_zero
  intro q _
  have : 0 ≤ β * D p q ^ z := mul_nonneg hβ (pow_nonneg (hD p q) z)
  exact max_eq_right (by linarith)

theorem Phi_add_le (hz : 1 ≤ z) (hDpp : D p p = 0) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    Phi z D β p r + (s - r) ≤ Phi z D β p s := by
  classical
  unfold Phi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hp : ∀ t : ℝ, 0 ≤ t → max (t - β * D p p ^ z) 0 = t := by
    intro t ht
    rw [hDpp, zero_pow (by omega), mul_zero, sub_zero, max_eq_left ht]
  rw [hp r hr, hp s (le_trans hr h)]
  have : ∑ x ∈ Finset.univ.erase p, max (r - β * D p x ^ z) 0 ≤
      ∑ x ∈ Finset.univ.erase p, max (s - β * D p x ^ z) 0 :=
    Finset.sum_le_sum (fun q _ => max_le_max (by linarith) le_rfl)
  linarith

/-- Hypotheses on the distance function under which (8) is well posed. -/
structure Good (z : ℕ) (D : P → P → ℝ) (β lam : ℝ) : Prop where
  hz : 1 ≤ z
  hβ : 0 < β
  hlam : 0 < lam
  hD : ∀ p q, 0 ≤ D p q
  hDpp : ∀ p, D p p = 0

variable {lam : ℝ}

theorem Phi_ge_self (hg : Good z D β lam) {r : ℝ} (hr : 0 ≤ r) : r ≤ Phi z D β p r := by
  have := Phi_add_le (z := z) (D := D) (β := β) (p := p) hg.hz (hg.hDpp p) le_rfl hr
  have h0 := Phi_neg_eq (z := z) (D := D) (β := β) (p := p) hg.hβ.le hg.hD (le_refl (0:ℝ))
  linarith

theorem bdd (hg : Good z D β lam) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∑ q, max (r - β * D p q ^ z) 0 ≤ lam} := by
  refine ⟨lam, fun r hr => ?_⟩
  have := Phi_ge_self (p := p) hg hr.1
  unfold Phi at this
  linarith [hr.2]

theorem mem_zero (hg : Good z D β lam) :
    (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∑ q, max (r - β * D p q ^ z) 0 ≤ lam} := by
  refine ⟨le_rfl, ?_⟩
  have := Phi_neg_eq (z := z) (D := D) (β := β) (p := p) hg.hβ.le hg.hD (le_refl (0:ℝ))
  unfold Phi at this; rw [this]; exact hg.hlam.le

/-- (i): any `r ≥ 0` with `Φ(r) ≤ λ` is at most the radius. -/
theorem le_radius (hg : Good z D β lam) {r : ℝ} (hr : 0 ≤ r) (h : Phi z D β p r ≤ lam) :
    r ≤ mpRadius z D β lam p :=
  le_csSup (bdd hg) ⟨hr, h⟩

theorem radius_nonneg (hg : Good z D β lam) : 0 ≤ mpRadius z D β lam p :=
  le_csSup (bdd hg) (mem_zero hg)

theorem radius_le_lam (hg : Good z D β lam) : mpRadius z D β lam p ≤ lam :=
  csSup_le ⟨0, mem_zero hg⟩ (fun r hr => by
    have := Phi_ge_self (p := p) hg hr.1
    unfold Phi at this
    linarith [hr.2])

theorem Phi_radius_le (hg : Good z D β lam) : Phi z D β p (mpRadius z D β lam p) ≤ lam := by
  set R := mpRadius z D β lam p
  have hc : (0 : ℝ) < Fintype.card P := by
    have : Nonempty P := ⟨p⟩
    exact_mod_cast Fintype.card_pos
  by_contra hcon
  push Not at hcon
  set δ := (Phi z D β p R - lam) / (Fintype.card P : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) hc
  obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup ⟨0, mem_zero hg⟩ (show R - δ < R by linarith)
  have hrR : r ≤ R := le_csSup (bdd hg) hrS
  have h1 := Phi_le_add z D β p hrR
  have h2 : Phi z D β p r ≤ lam := hrS.2
  have h3 : (Fintype.card P : ℝ) * (R - r) < (Fintype.card P : ℝ) * δ :=
    mul_lt_mul_of_pos_left (by linarith) hc
  have h4 : (Fintype.card P : ℝ) * δ = Phi z D β p R - lam := by
    simp only [δ]; field_simp
  linarith

theorem Phi_radius_ge (hg : Good z D β lam) : lam ≤ Phi z D β p (mpRadius z D β lam p) := by
  set R := mpRadius z D β lam p
  have hc : (0 : ℝ) < Fintype.card P := by
    have : Nonempty P := ⟨p⟩
    exact_mod_cast Fintype.card_pos
  by_contra hcon
  push Not at hcon
  set s := R + (lam - Phi z D β p R) / (Fintype.card P : ℝ)
  have hδ : 0 < (lam - Phi z D β p R) / (Fintype.card P : ℝ) := div_pos (by linarith) hc
  have h1 := Phi_le_add z D β p (show R ≤ s by linarith)
  have h4 : (Fintype.card P : ℝ) * (s - R) = lam - Phi z D β p R := by
    simp only [s]; field_simp; ring
  have hs : s ≤ R := le_radius hg (by linarith [radius_nonneg (p := p) hg]) (by linarith)
  linarith

theorem Phi_radius (hg : Good z D β lam) : Phi z D β p (mpRadius z D β lam p) = lam :=
  le_antisymm (Phi_radius_le hg) (Phi_radius_ge hg)

theorem radius_pos (hg : Good z D β lam) : 0 < mpRadius z D β lam p := by
  rcases (radius_nonneg (p := p) hg).lt_or_eq with h | h
  · exact h
  · have := Phi_radius (p := p) hg
    rw [← h, Phi_neg_eq hg.hβ.le hg.hD le_rfl] at this
    exact absurd this hg.hlam.ne

/-- (ii): any `r` with `Φ(r) ≥ λ` is at least the radius. -/
theorem radius_le (hg : Good z D β lam) {r : ℝ} (h : lam ≤ Phi z D β p r) :
    mpRadius z D β lam p ≤ r := by
  by_contra hcon
  push Not at hcon
  set R := mpRadius z D β lam p
  rcases le_or_gt r 0 with hr | hr
  · rw [Phi_neg_eq hg.hβ.le hg.hD hr] at h
    exact absurd h (not_le.2 hg.hlam)
  · have := Phi_add_le (z := z) (D := D) (β := β) (p := p) hg.hz (hg.hDpp p) hr.le hcon.le
    rw [Phi_radius hg] at this
    linarith

/-- (iii): `Φ(r) < λ` and `r ≥ 0` give `r < R`. -/
theorem lt_radius (hg : Good z D β lam) {r : ℝ} (h : Phi z D β p r < lam) :
    r < mpRadius z D β lam p := by
  by_contra hcon
  push Not at hcon
  have := Phi_mono z D β p hcon
  rw [Phi_radius hg] at this
  linarith

theorem radius_unique (hg : Good z D β lam) {r : ℝ} (h : Phi z D β p r = lam) :
    r = mpRadius z D β lam p := by
  apply le_antisymm
  · rcases le_or_gt r 0 with hr | hr
    · exact le_trans hr (radius_nonneg hg)
    · exact le_radius hg hr.le h.le
  · exact radius_le hg h.ge

end

section metric
variable {P : Type*} [Fintype P] [MetricSpace P]

theorem good_dist {z : ℕ} {β lam : ℝ} (hz : 1 ≤ z) (hβ : 0 < β) (hlam : 0 < lam) :
    Good z (dist : P → P → ℝ) β lam :=
  ⟨hz, hβ, hlam, fun _ _ => dist_nonneg, fun _ => dist_self _⟩

/-- the sum over the ball -/
theorem Phi_eq_sum_ball {z : ℕ} {β : ℝ} (p : P) (r : ℝ) :
    Phi z dist β p r = ∑ q ∈ ball z β p r, (r - β * dist p q ^ z) := by
  unfold Phi
  rw [ball, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  split_ifs with hq
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by push Not at hq; linarith)]

/-- eq. (12) -/
theorem eq12 {z : ℕ} {β lam : ℝ} (hz : 1 ≤ z) (hβ : 0 < β) (hlam : 0 < lam) (p : P) :
    ∑ q ∈ ball z β p (mpRadius z dist β lam p), (mpRadius z dist β lam p - β * dist p q ^ z)
      = lam := by
  rw [← Phi_eq_sum_ball]
  exact Phi_radius (good_dist (P := P) hz hβ hlam)

end metric

theorem add_pow_succ_le (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (k + 1) ≤ 2 ^ k * (a ^ (k + 1) + b ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : 0 ≤ (a - b) * (a ^ (k + 1) - b ^ (k + 1)) := by
      rcases le_total a b with h | h
      · have := pow_le_pow_left₀ ha h (k + 1)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have := pow_le_pow_left₀ hb h (k + 1)
        exact mul_nonneg (by linarith) (by linarith)
    have h2 : (a + b) * (a ^ (k + 1) + b ^ (k + 1)) ≤ 2 * (a ^ (k + 2) + b ^ (k + 2)) := by
      have e : 2 * (a ^ (k + 2) + b ^ (k + 2)) - (a + b) * (a ^ (k + 1) + b ^ (k + 1))
          = (a - b) * (a ^ (k + 1) - b ^ (k + 1)) := by ring
      linarith
    calc (a + b) ^ (k + 1 + 1) = (a + b) * (a + b) ^ (k + 1) := by ring
      _ ≤ (a + b) * (2 ^ k * (a ^ (k + 1) + b ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 2 ^ k * ((a + b) * (a ^ (k + 1) + b ^ (k + 1))) := by ring
      _ ≤ 2 ^ k * (2 * (a ^ (k + 2) + b ^ (k + 2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ (k + 1) * (a ^ (k + 1 + 1) + b ^ (k + 1 + 1)) := by ring

/-- Fact 2.1 -/
theorem fact21 {P : Type*} [MetricSpace P] {z : ℕ} (hz : 1 ≤ z) (p q t : P) :
    dist p q ^ z ≤ 2 ^ (z - 1) * (dist p t ^ z + dist t q ^ z) := by
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
  calc dist p q ^ (k + 1) ≤ (dist p t + dist t q) ^ (k + 1) :=
        pow_le_pow_left₀ dist_nonneg (dist_triangle p t q) _
    _ ≤ 2 ^ k * (dist p t ^ (k + 1) + dist t q ^ (k + 1)) :=
        add_pow_succ_le k _ _ dist_nonneg dist_nonneg
    _ = 2 ^ (k + 1 - 1) * (dist p t ^ (k + 1) + dist t q ^ (k + 1)) := by simp

end Core
end RobustFracMP


set_option autoImplicit false

namespace RobustFracMP
namespace ASG

/-- interpolation between a lower and an upper vector to hit row sum 1 -/
theorem exists_between_sum_one {P : Type*} [Fintype P] (a b : P → ℝ) (hab : ∀ q, a q ≤ b q)
    (ha : ∑ q, a q ≤ 1) (hb : 1 ≤ ∑ q, b q) :
    ∃ w : P → ℝ, (∀ q, a q ≤ w q) ∧ (∀ q, w q ≤ b q) ∧ ∑ q, w q = 1 := by
  by_cases hd : ∑ q, b q - ∑ q, a q = 0
  · refine ⟨a, fun q => le_rfl, hab, ?_⟩
    linarith
  · have hpos : 0 < ∑ q, b q - ∑ q, a q := by
      have : ∑ q, a q ≤ ∑ q, b q := Finset.sum_le_sum (fun q _ => hab q)
      exact lt_of_le_of_ne (by linarith) (Ne.symm hd)
    set θ := (1 - ∑ q, a q) / (∑ q, b q - ∑ q, a q) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
    have hθ1 : θ ≤ 1 := (div_le_one hpos).2 (by linarith)
    refine ⟨fun q => a q + θ * (b q - a q), fun q => ?_, fun q => ?_, ?_⟩
    · have := hab q; nlinarith
    · have := hab q; nlinarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hθ]
      field_simp
      ring

theorem fracCost_le {P : Type*} [Fintype P] [MetricSpace P] (z : ℕ) (y : P → ℝ)
    (x : P → P → ℝ) (hx : Feasible x y) : fracCost z y ≤ assignCost z x := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨x', hx', rfl⟩
    unfold assignCost
    exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ =>
      mul_nonneg (hx'.1 p q) (pow_nonneg dist_nonneg z)))
  · exact ⟨x, hx, rfl⟩

theorem claim_3_13' {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (y : P → ℝ) (x : P → P → ℝ) (μ : P → ℝ)
    (hy : ∀ p, 0 ≤ y p) (hx : ∀ p q, 0 ≤ x p q) (hμ : ∀ p, 0 ≤ μ p)
    (h1 : ∀ p, 1 ≤ ∑ q ∈ Finset.univ.filter (fun q => dist p q ^ z ≤ μ p), y q)
    (h2 : ∀ p, ∑ q, x p q = 1)
    (h3 : ∀ p q, 0 < x p q → dist p q ^ z ≤ μ p) :
    fracCost z y ≤ assignCost z x + ∑ p, ∑ q, max (x p q - y q) 0 * μ p := by
  classical
  -- lower and upper vectors
  set a : P → P → ℝ := fun p q => min (x p q) (y q) with ha
  set b : P → P → ℝ := fun p q => if dist p q ^ z ≤ μ p then y q else 0 with hb
  have hab : ∀ p q, a p q ≤ b p q := by
    intro p q
    simp only [ha, hb]
    rcases (hx p q).lt_or_eq with h | h
    · rw [if_pos (h3 p q h)]; exact min_le_right _ _
    · rw [← h, min_eq_left (hy q)]
      split_ifs
      · exact hy q
      · exact le_rfl
  have hsa : ∀ p, ∑ q, a p q ≤ 1 := by
    intro p; rw [← h2 p]
    exact Finset.sum_le_sum (fun q _ => min_le_left _ _)
  have hsb : ∀ p, 1 ≤ ∑ q, b p q := by
    intro p
    have := h1 p
    rw [Finset.sum_filter] at this
    exact this
  choose w hwa hwb hws using fun p => exists_between_sum_one (a p) (b p) (hab p) (hsa p) (hsb p)
  have ha0 : ∀ p q, 0 ≤ a p q := fun p q => le_min (hx p q) (hy q)
  have hfeas : Feasible w y := by
    refine ⟨fun p q => le_trans (ha0 p q) (hwa p q), fun p => (hws p).ge, fun p q => ?_⟩
    refine le_trans (hwb p q) ?_
    simp only [hb]; split_ifs
    · exact le_rfl
    · exact hy q
  refine le_trans (fracCost_le z y w hfeas) ?_
  unfold assignCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  -- row inequality
  have key : ∀ q, w p q * dist p q ^ z ≤ x p q * dist p q ^ z + (w p q - a p q) * μ p := by
    intro q
    have hd : 0 ≤ dist p q ^ z := pow_nonneg dist_nonneg z
    have e1 : w p q * dist p q ^ z = a p q * dist p q ^ z + (w p q - a p q) * dist p q ^ z := by ring
    have e2 : a p q * dist p q ^ z ≤ x p q * dist p q ^ z :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hd
    have e3 : (w p q - a p q) * dist p q ^ z ≤ (w p q - a p q) * μ p := by
      rcases (sub_nonneg.2 (hwa p q)).lt_or_eq with h | h
      · have hbpos : a p q < b p q := lt_of_lt_of_le (by linarith) (hwb p q)
        have : dist p q ^ z ≤ μ p := by
          by_contra hc
          have : b p q = 0 := by simp only [hb]; rw [if_neg hc]
          linarith [ha0 p q]
        exact mul_le_mul_of_nonneg_left this h.le
      · rw [← h]; simp
    linarith
  have hsum : ∑ q, (w p q - a p q) = ∑ q, max (x p q - y q) 0 := by
    rw [Finset.sum_sub_distrib, hws p]
    have : ∀ q, max (x p q - y q) 0 = x p q - a p q := by
      intro q; simp only [ha]
      rcases le_total (x p q) (y q) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, h2 p]
  calc ∑ q, w p q * dist p q ^ z ≤ ∑ q, (x p q * dist p q ^ z + (w p q - a p q) * μ p) :=
        Finset.sum_le_sum (fun q _ => key q)
    _ = ∑ q, x p q * dist p q ^ z + (∑ q, (w p q - a p q)) * μ p := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = ∑ q, x p q * dist p q ^ z + ∑ q, max (x p q - y q) 0 * μ p := by
        rw [hsum, Finset.sum_mul]

end ASG
end RobustFracMP

theorem solution {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (y : P → ℝ) (x : P → P → ℝ) (μ : P → ℝ)
    (hy : ∀ p, 0 ≤ y p) (hx : ∀ p q, 0 ≤ x p q) (hμ : ∀ p, 0 ≤ μ p)
    (h1 : ∀ p, 1 ≤ ∑ q ∈ Finset.univ.filter (fun q => dist p q ^ z ≤ μ p), y q)
    (h2 : ∀ p, ∑ q, x p q = 1)
    (h3 : ∀ p q, 0 < x p q → dist p q ^ z ≤ μ p) :
    RobustFracMP.fracCost z y ≤
      RobustFracMP.assignCost z x + ∑ p, ∑ q, max (x p q - y q) 0 * μ p :=
  RobustFracMP.ASG.claim_3_13' z hz y x μ hy hx hμ h1 h2 h3
