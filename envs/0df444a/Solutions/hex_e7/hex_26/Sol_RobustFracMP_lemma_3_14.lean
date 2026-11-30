-- Prove2me | solution 1 for RobustFracMP.lemma_3_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:38:01.885028+00:00
-- url     : https://prove2.me/submissions/6e3eec85-e13c-4b6f-a572-8031e2aa532c

import Mathlib
import Definitions.hex_fe.hex_c9.Def_RobustFracMP_fracCost
import Definitions.hex_8c.hex_90.Def_RobustFracMP_optFL
import Definitions.hex_e0.hex_c9.Def_RobustFracMP_mpOutput
import Definitions.hex_07.hex_51.Def_RobustFracMP_ball
import Definitions.hex_79.hex_a0.Def_RobustFracMP_ring
import Definitions.hex_b5.hex_85.Def_RobustFracMP_xBeta
import Theorems.hex_2d.hex_8d.Thm_RobustFracMP_claim_3_15
import Theorems.hex_7d.hex_60.Thm_RobustFracMP_lemma_3_7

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

/-- weak duality for a single primal solution and assignment -/
theorem weak_dual_one {P : Type*} [Fintype P] [MetricSpace P] (z : ℕ) (lam : ℝ)
    (v : P → ℝ) (hv : ∀ p, 0 ≤ v p) (hdual : ∀ q, ∑ p, max (v p - dist p q ^ z) 0 ≤ lam)
    (y : P → ℝ) (hy : ∀ p, 0 ≤ y p) (x : P → P → ℝ) (hx : Feasible x y) :
    ∑ p, v p ≤ lam * ∑ p, y p + assignCost z x := by
  obtain ⟨hx0, hx1, hx2⟩ := hx
  have s1 : ∑ p, v p ≤ ∑ p, ∑ q, x p q * v p := by
    apply Finset.sum_le_sum; intro p _
    rw [← Finset.sum_mul]
    nlinarith [hv p, hx1 p]
  have s2 : ∀ p q, x p q * v p ≤ y q * max (v p - dist p q ^ z) 0 + x p q * dist p q ^ z := by
    intro p q
    have h1 : v p ≤ max (v p - dist p q ^ z) 0 + dist p q ^ z := by
      have := le_max_left (v p - dist p q ^ z) 0; linarith
    have h2 : x p q * max (v p - dist p q ^ z) 0 ≤ y q * max (v p - dist p q ^ z) 0 :=
      mul_le_mul_of_nonneg_right (hx2 p q) (le_max_right _ _)
    nlinarith [hx0 p q]
  have s3 : ∑ p, ∑ q, x p q * v p ≤
      ∑ p, ∑ q, y q * max (v p - dist p q ^ z) 0 + assignCost z x := by
    unfold assignCost
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro p _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun q _ => s2 p q)
  have s4 : ∑ p, ∑ q, y q * max (v p - dist p q ^ z) 0 ≤ lam * ∑ p, y p := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q _
    rw [mul_comm lam]
    exact mul_le_mul_of_nonneg_left (hdual q) (hy q)
  linarith

/-- weak duality: a feasible dual solution lower-bounds the optimum -/
theorem weak_dual {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P] (z : ℕ) (lam : ℝ)
    (v : P → ℝ) (hv : ∀ p, 0 ≤ v p) (hdual : ∀ q, ∑ p, max (v p - dist p q ^ z) 0 ≤ lam) :
    ∑ p, v p ≤ optFL P z lam := by
  classical
  obtain ⟨p0⟩ := (inferInstance : Nonempty P)
  apply le_csInf
  · refine ⟨lam * ∑ p, (if p = p0 then (1:ℝ) else 0) + fracCost z (fun p => if p = p0 then 1 else 0),
      fun p => if p = p0 then 1 else 0, fun p => by dsimp only; split_ifs <;> norm_num, ?_, rfl⟩
    simp
  · rintro c ⟨y, hy, hy1, rfl⟩
    have : ∑ p, v p - lam * ∑ p, y p ≤ fracCost z y := by
      apply le_csInf
      · exact ⟨_, fun _ q => y q, ⟨fun _ q => hy q, fun _ => hy1, fun _ _ => le_rfl⟩, rfl⟩
      · rintro c ⟨x, hx, rfl⟩
        have := weak_dual_one z lam v hv hdual y hy x hx
        linarith
    linarith

theorem lemma_3_14' {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (β : ℝ) (hβ : 0 < β)
    (hβs : β ≤ 1 / 2 ^ (z + 1)) :
    assignCost z (xBeta (P := P) z β lam) ≤
      β⁻¹ * (optFL P z lam - lam * ∑ p, mpOutput (P := P) z dist β lam p) := by
  set r : P → ℝ := fun p => mpRadius z dist β lam p with hr
  set r2 : P → ℝ := fun p => mpRadius z dist (2 * β) lam p with hr2
  -- dual feasibility of r^{(2β)}
  set β' : ℝ := 2 ^ (z - 1) * (2 * β) with hβ'
  have hβ'pos : 0 < β' := by positivity
  have hβ'eq : β' = 2 ^ z * β := by
    rw [hβ']
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
    simp [pow_succ]; ring
  have hβ'le : 2 * β' ≤ 1 := by
    rw [hβ'eq]
    have h2 : (0:ℝ) < 2 ^ (z + 1) := by positivity
    have : β * 2 ^ (z + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hβs h2.le
      rwa [one_div, inv_mul_cancel₀ h2.ne'] at this
    rw [pow_succ] at this; linarith
  have hdual : ∀ q, ∑ p, max (r2 p - dist p q ^ z) 0 ≤ lam := by
    intro q
    have hg := Core.good_dist (P := P) hz hβ'pos hlam
    have hR := Core.Phi_radius (p := q) hg
    unfold Core.Phi at hR
    rw [← hR]
    apply Finset.sum_le_sum; intro p _
    apply max_le_max _ le_rfl
    have h7 := (lemma_3_7 z hz lam hlam (2 * β) (by positivity) p q).1
    have hd : 0 ≤ dist p q ^ z := pow_nonneg dist_nonneg z
    rw [dist_comm q p]
    simp only [hr2]
    rw [← hβ'] at h7
    nlinarith
  have hwd := weak_dual z lam r2 (fun p => Core.radius_nonneg (Core.good_dist hz (by positivity) hlam))
    hdual
  -- Claim 3.15 rowwise
  have hrow : ∀ p, ∑ q, xBeta z β lam p q * dist p q ^ z ≤ β⁻¹ * (r2 p - r p) := by
    intro p
    have h := claim_3_15 z hz lam hlam β hβ hβs p
    rw [le_inv_mul_iff₀ hβ]
    have e : β * ∑ q, xBeta z β lam p q * dist p q ^ z =
        ∑ q, 1 / lam * max (mpRadius z dist β lam p - β * dist p q ^ z) 0 * (β * dist p q ^ z) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
      simp only [xBeta]; ring
    rw [e]; simp only [hr, hr2]; linarith
  have hsumr : lam * ∑ p, mpOutput (P := P) z dist β lam p = ∑ p, r p := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
    simp only [mpOutput, hr]; field_simp
  unfold assignCost
  calc ∑ p, ∑ q, xBeta z β lam p q * dist p q ^ z ≤ ∑ p, β⁻¹ * (r2 p - r p) :=
        Finset.sum_le_sum (fun p _ => hrow p)
    _ = β⁻¹ * (∑ p, r2 p - ∑ p, r p) := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ β⁻¹ * (optFL P z lam - lam * ∑ p, mpOutput (P := P) z dist β lam p) := by
        rw [hsumr]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hβ.le)

end ASG
end RobustFracMP

theorem solution {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (β : ℝ) (hβ : 0 < β)
    (hβs : β ≤ 1 / 2 ^ (z + 1)) :
    RobustFracMP.assignCost z (RobustFracMP.xBeta (P := P) z β lam) ≤
      β⁻¹ * (RobustFracMP.optFL P z lam - lam * ∑ p, RobustFracMP.mpOutput (P := P) z dist β lam p) :=
  RobustFracMP.ASG.lemma_3_14' z hz lam hlam β hβ hβs
