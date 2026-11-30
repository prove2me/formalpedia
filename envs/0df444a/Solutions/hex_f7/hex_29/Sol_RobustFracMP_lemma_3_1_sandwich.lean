-- Prove2me | solution 1 for RobustFracMP.lemma_3_1_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:37:14.576323+00:00
-- url     : https://prove2.me/submissions/8faaadf6-3e94-47df-9d60-07251cd27d63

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


namespace RobustFracMP
namespace BAS
open RobustFracMP.Core

theorem sol36 {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (β β' : ℝ) (hβ' : 0 < β') (hle : β' ≤ β) :
    ∀ p : P, β' / β * mpRadius z dist β lam p ≤ mpRadius z dist β' lam p ∧
      mpRadius z dist β' lam p ≤ mpRadius z dist β lam p := by
  intro p
  have hβ : 0 < β := lt_of_lt_of_le hβ' hle
  have g : Good z (dist : P → P → ℝ) β lam := good_dist hz hβ hlam
  have g' : Good z (dist : P → P → ℝ) β' lam := good_dist hz hβ' hlam
  set R := mpRadius z dist β lam p
  have hc : 0 < β' / β := div_pos hβ' hβ
  have hc1 : β' / β ≤ 1 := (div_le_one hβ).2 hle
  constructor
  · apply le_radius g' (mul_nonneg hc.le (radius_nonneg g))
    have h := Phi_radius (p := p) g
    have : Phi z dist β' p (β' / β * R) = β' / β * Phi z dist β p R := by
      unfold Phi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      have e : β' / β * R - β' * dist p q ^ z = β' / β * (R - β * dist p q ^ z) := by
        field_simp
      have hm := mul_max_of_nonneg (R - β * dist p q ^ z) 0 hc.le
      rw [mul_zero] at hm
      rw [e, hm]
    rw [this, h]
    nlinarith
  · apply radius_le g'
    rw [← Phi_radius (p := p) g]
    unfold Phi
    apply Finset.sum_le_sum
    intro q _
    have : β' * dist p q ^ z ≤ β * dist p q ^ z :=
      mul_le_mul_of_nonneg_right hle (pow_nonneg dist_nonneg _)
    exact max_le_max (by linarith) le_rfl

theorem sol37 {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (β : ℝ) (hβ : 0 < β) (p q : P) :
    mpRadius z dist β lam p ≤
        mpRadius z dist (2 ^ (z - 1) * β) lam q + 2 ^ (z - 1) * β * dist p q ^ z ∧
      mpRadius z dist (2 ^ (z - 1) * β) lam q + 2 ^ (z - 1) * β * dist p q ^ z ≤
        2 ^ (z - 1) * (mpRadius z dist β lam q + β * dist p q ^ z) := by
  have h2 : (1 : ℝ) ≤ 2 ^ (z - 1) := one_le_pow₀ (by norm_num)
  have hβ2 : 0 < 2 ^ (z - 1) * β := by positivity
  have g : Good z (dist : P → P → ℝ) β lam := good_dist hz hβ hlam
  have g2 : Good z (dist : P → P → ℝ) (2 ^ (z - 1) * β) lam := good_dist hz hβ2 hlam
  set R' := mpRadius z dist (2 ^ (z - 1) * β) lam q
  constructor
  · apply radius_le g
    refine le_trans (Phi_radius (p := q) g2).ge ?_
    unfold Phi
    apply Finset.sum_le_sum
    intro t _
    have hf := fact21 hz p t q
    rw [dist_comm q t] at hf ⊢
    have : β * dist p t ^ z ≤ 2 ^ (z - 1) * β * dist p q ^ z + 2 ^ (z - 1) * β * dist t q ^ z := by
      have := mul_le_mul_of_nonneg_left hf hβ.le
      nlinarith [this]
    exact max_le_max (by linarith) le_rfl
  · have h36 := (sol36 z hz lam hlam (2 ^ (z - 1) * β) β hβ (by nlinarith) q).1
    have e : β / (2 ^ (z - 1) * β) = 1 / 2 ^ (z - 1) := by field_simp
    rw [e] at h36
    have : R' ≤ 2 ^ (z - 1) * mpRadius z dist β lam q := by
      have hpos : (0:ℝ) < 2 ^ (z - 1) := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos] at h36
      linarith
    nlinarith

theorem solSand {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (distT : P → P → ℝ)
    (h9 : ∀ p q, dist p q ≤ distT p q ∧ distT p q ≤ (ε ^ 2)⁻¹ * dist p q) :
    (∀ p : P,
      mpRadius z dist (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ≤
          mpRadius z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ∧
        mpRadius z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ≤
          mpRadius z dist (1 / 2 ^ (z + 1)) lam p) ∧
    ∀ p : P,
      mpOutput (P := P) z dist (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ≤
          mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ∧
        mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ≤
          mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam p := by
  set βs : ℝ := 1 / 2 ^ (z + 1)
  have hβs : 0 < βs := by positivity
  set β := βs * ε ^ (2 * z)
  have hβ : 0 < β := by positivity
  have hT0 : ∀ p q, 0 ≤ distT p q := fun p q => le_trans dist_nonneg (h9 p q).1
  have hTpp : ∀ p, distT p p = 0 := fun p =>
    le_antisymm (by have := (h9 p p).2; rwa [dist_self, mul_zero] at this) (hT0 p p)
  have gT : Good z distT β lam := ⟨hz, hβ, hlam, hT0, hTpp⟩
  have gd : Good z (dist : P → P → ℝ) β lam := good_dist hz hβ hlam
  have gs : Good z (dist : P → P → ℝ) βs lam := good_dist hz hβs hlam
  have key : ∀ p q, β * distT p q ^ z ≤ βs * dist p q ^ z := by
    intro p q
    have h1 : distT p q ^ z ≤ ((ε ^ 2)⁻¹ * dist p q) ^ z :=
      pow_le_pow_left₀ (hT0 p q) (h9 p q).2 z
    rw [mul_pow, inv_pow, ← pow_mul] at h1
    have hε : 0 < ε ^ (2 * z) := by positivity
    calc β * distT p q ^ z ≤ β * ((ε ^ (2 * z))⁻¹ * dist p q ^ z) :=
          mul_le_mul_of_nonneg_left h1 hβ.le
      _ = βs * dist p q ^ z := by simp only [β]; field_simp
  have part1 : ∀ p : P, mpRadius z dist β lam p ≤ mpRadius z distT β lam p ∧
      mpRadius z distT β lam p ≤ mpRadius z dist βs lam p := by
    intro p
    constructor
    · apply radius_le gd
      refine le_trans (Phi_radius (p := p) gT).ge ?_
      unfold Phi
      apply Finset.sum_le_sum
      intro q _
      have : β * dist p q ^ z ≤ β * distT p q ^ z :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (h9 p q).1 z) hβ.le
      exact max_le_max (by linarith) le_rfl
    · apply le_radius gs (radius_nonneg gT)
      refine le_trans ?_ (Phi_radius (p := p) gT).le
      unfold Phi
      apply Finset.sum_le_sum
      intro q _
      exact max_le_max (by linarith [key p q]) le_rfl
  refine ⟨part1, fun p => ?_⟩
  unfold mpOutput
  exact ⟨div_le_div_of_nonneg_right (part1 p).1 hlam.le,
    div_le_div_of_nonneg_right (part1 p).2 hlam.le⟩

theorem sol315 {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (β : ℝ) (hβ : 0 < β)
    (p : P) :
    mpRadius z dist β lam p +
        ∑ q, 1 / lam * max (mpRadius z dist β lam p - β * dist p q ^ z) 0 * (β * dist p q ^ z) ≤
      mpRadius z dist (2 * β) lam p := by
  have g : Good z (dist : P → P → ℝ) β lam := good_dist hz hβ hlam
  have g2 : Good z (dist : P → P → ℝ) (2 * β) lam := good_dist hz (by linarith) hlam
  set R := mpRadius z dist β lam p
  have hR : 0 < R := radius_pos g
  set u : P → ℝ := fun q => max (R - β * dist p q ^ z) 0
  set b : P → ℝ := fun q => β * dist p q ^ z
  have hb : ∀ q, 0 ≤ b q := fun q => mul_nonneg hβ.le (pow_nonneg dist_nonneg _)
  have hu : ∀ q, 0 ≤ u q := fun q => le_max_right _ _
  have hsu : ∑ q, u q = lam := Phi_radius (p := p) g
  have hub : ∀ q, u q * b q = u q * R - u q ^ 2 := by
    intro q
    simp only [u, b]
    rcases le_total (R - β * dist p q ^ z) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  set c := (∑ q, u q ^ 2) / lam
  have hS : ∑ q, 1 / lam * u q * b q = R - c := by
    have : ∑ q, 1 / lam * u q * b q = 1 / lam * ∑ q, u q * b q := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
    rw [this]
    simp only [hub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsu]
    simp only [c]; field_simp
  have hc0 : 0 < c := by
    apply div_pos _ hlam
    rcases (Finset.sum_nonneg (fun q _ => sq_nonneg (u q)) :
      (0:ℝ) ≤ ∑ q, u q ^ 2).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∀ q ∈ Finset.univ, u q ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (u q))).1 h.symm
      have : ∑ q, u q = 0 := Finset.sum_eq_zero (fun q hq => pow_eq_zero_iff (n := 2)
        (by norm_num) |>.1 (h0 q hq))
      linarith
  have hS0 : 0 ≤ ∑ q, 1 / lam * u q * b q :=
    Finset.sum_nonneg (fun q _ => mul_nonneg (mul_nonneg (by positivity) (hu q)) (hb q))
  show R + ∑ q, 1 / lam * u q * b q ≤ _
  rw [hS]
  apply le_radius g2 (by linarith [hc0])
  -- c * Phi ≤ Σ u^2 = c * lam
  have hterm : ∀ q, c * max (R + (R - c) - 2 * β * dist p q ^ z) 0 ≤ u q ^ 2 := by
    intro q
    have hbq := hb q
    simp only [u, b] at hbq ⊢
    rcases le_total (R - β * dist p q ^ z) 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; simp
    · rw [max_eq_left h]
      rcases le_total (R + (R - c) - 2 * β * dist p q ^ z) 0 with h' | h'
      · rw [max_eq_right h']; simp; positivity
      · rw [max_eq_left h']
        nlinarith [sq_nonneg (R - β * dist p q ^ z - c)]
  have hsum : c * Phi z dist (2 * β) p (R + (R - c)) ≤ c * lam := by
    unfold Phi
    rw [Finset.mul_sum]
    calc ∑ q, c * max (R + (R - c) - 2 * β * dist p q ^ z) 0 ≤ ∑ q, u q ^ 2 :=
          Finset.sum_le_sum (fun q _ => hterm q)
      _ = c * lam := by simp only [c]; field_simp
  exact le_of_mul_le_mul_left hsum hc0

/-- lemma 3.5 -/
theorem sol35 {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (β : ℝ) (hβ : 0 < β) (p : P) (r : ℝ)
    (hr : 0 < r) (hrr : r < mpRadius z dist β lam p) :
    ((ball z β p r).card : ℝ) ≤ lam / (mpRadius z dist β lam p - r) := by
  set R := mpRadius z dist β lam p
  have h := Phi_radius (p := p) (good_dist (P := P) hz hβ hlam)
  unfold Phi at h
  rw [le_div_iff₀ (by linarith)]
  calc ((ball z β p r).card : ℝ) * (R - r) = ∑ q ∈ ball z β p r, (R - r) := by simp; ring
    _ ≤ ∑ q ∈ ball z β p r, max (R - β * dist p q ^ z) 0 := by
        apply Finset.sum_le_sum
        intro q hq
        simp only [ball, Finset.mem_filter] at hq
        exact le_trans (by linarith [hq.2]) (le_max_left _ _)
    _ ≤ ∑ q, max (R - β * dist p q ^ z) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => le_max_right _ _)
    _ = lam := h

end BAS
end RobustFracMP

open RobustFracMP RobustFracMP.Core

theorem solution {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (distT : P → P → ℝ)
    (h9 : ∀ p q, dist p q ≤ distT p q ∧ distT p q ≤ (ε ^ 2)⁻¹ * dist p q) :
    (∀ p : P,
      mpRadius z dist (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ≤
          mpRadius z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ∧
        mpRadius z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ≤
          mpRadius z dist (1 / 2 ^ (z + 1)) lam p) ∧
    ∀ p : P,
      mpOutput (P := P) z dist (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ≤
          mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ∧
        mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ≤
          mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam p := by
  exact RobustFracMP.BAS.solSand z hz lam hlam ε hε0 hε1 distT h9
