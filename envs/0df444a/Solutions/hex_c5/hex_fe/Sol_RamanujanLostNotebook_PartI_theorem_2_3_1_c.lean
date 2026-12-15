-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_2_3_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:03:20.533391+00:00
-- url     : https://prove2.me/submissions/804a9cd7-868d-44ff-80e5-cd5816b981d7

import Definitions.hex_07.hex_8e.Def_RamanujanLostNotebook_PartI_ch02_ch02A1
import Definitions.hex_3b.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02ClassG__3b3349
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_9d.hex_97.Def_RNotes_P2M_PartI_theorem_2_3_2_aux
import Definitions.hex_21.hex_55.Def_RNotes_P2M_PartI_theorem_2_5_1_d_complex_aux
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Mathlib
import Definitions.hex_15.hex_3d.Def_RamanujanLostNotebook_PartI_ch02_ch02A

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_2_3_1_a`

Title: Class-invariant evaluation relation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.3.1, p. 67, eq. (2.3.11).
Follows from: no rnote theorem of this shape; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

theorem classInv_abs_exp (c : ℝ) (hc : c < 0) : |Real.exp c| < 1 := by
  rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr hc

theorem classInv_FReal_pos (x : ℝ) (hx : |x| < 1) : 0 < ch02FReal x := by
  rw [classInv_FReal x hx]; exact classInv_qPochR_self_pos x hx

theorem classInv_euler_cast (x : ℝ) (hx : |x| < 1) :
    RNotes.eulerFunction (x : ℂ) = ((ch02FReal x : ℝ) : ℂ) := by
  rw [classInv_FReal x hx]; exact classInv_qPochInf_ofReal x x hx

theorem classInv_recip_alg (r E T : ℂ) (hr : r ≠ 0) (hE : E ≠ 0) (hT : T ≠ 0) :
    E * (1 / T - r - r ^ 2 * T) / (r * E) = 1 / (r * T) - 1 - r * T := by
  field_simp <;> ring

open RNotes RNotes.PartI.Chapter01.Entry_1_3_1_Products
  RNotes.PartI.Chapter03.RRDegreeTwoAnalytic in
theorem classInv_U_pair (q : ℂ) :
    U q = pairC q 1 5 1 / pairC q 1 5 2 ∧
    U (q ^ 2) = pairC q 1 10 2 / pairC q 1 10 4 := by
  constructor
  · unfold U residueProduct pairC
    norm_num only [one_mul, pow_one, show (5:ℕ)-1=4 by norm_num,
      show (5:ℕ)-2=3 by norm_num]
  · unfold U residueProduct pairC
    norm_num only [one_mul, pow_one, show (10:ℕ)-2=8 by norm_num,
      show (10:ℕ)-4=6 by norm_num]
    rw [show (q^2)^5 = q^10 by ring, show (q^2)^4 = q^8 by ring,
      show (q^2)^2 = q^4 by ring, show (q^2)^3 = q^6 by ring]

open RNotes RNotes.P2M.PartI RNotes.PartI.Chapter01.Entry_1_3_1_Products
  RNotes.PartI.Chapter03.RRDegreeTwoAnalytic in
theorem classInv_etaC (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
    etaPolyC (RNotes.eulerFunction r / (r * RNotes.eulerFunction (r ^ 25)))
      (RNotes.eulerFunction (r ^ 2) / (r ^ 2 * RNotes.eulerFunction (r ^ 50))) = 0 := by
  have hr2 := norm_power_lt_one r hr 2 (by norm_num)
  have hq := norm_power_lt_one r hr 5 (by norm_num)
  have h25 := norm_power_lt_one r hr 25 (by norm_num)
  have h50 := norm_power_lt_one r hr 50 (by norm_num)
  have hE : RNotes.eulerFunction (r ^ 25) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h25 h25
  have hE' : RNotes.eulerFunction (r ^ 50) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h50 h50
  have hU : U (r ^ 5) ≠ 0 := U_ne_zero _ hq
  have hU' : U ((r ^ 5) ^ 2) ≠ 0 :=
    U_ne_zero _ (norm_power_lt_one (r ^ 5) hq 2 (by norm_num))
  have h1 := reciprocal_identity r hr
  have h2 := reciprocal_identity (r ^ 2) hr2
  rw [show (r ^ 2) ^ 25 = r ^ 50 by ring,
    show (r ^ 2) ^ 5 = (r ^ 5) ^ 2 by ring] at h2
  have hc : crossC (r * U (r ^ 5)) (r ^ 2 * U ((r ^ 5) ^ 2)) = 0 := by
    have h := crossC_rr (r ^ 5) r rfl (pow_ne_zero 5 hr0) hq
    rw [(classInv_U_pair (r ^ 5)).1, (classInv_U_pair (r ^ 5)).2,
      ← mul_div_assoc, ← mul_div_assoc]
    exact h
  refine etaPoly_of_crossC _ _ _ _ (mul_ne_zero hr0 hU)
    (mul_ne_zero (pow_ne_zero 2 hr0) hU') ?_ ?_ hc
  · rw [h1]; exact classInv_recip_alg r _ _ hr0 hE hU
  · rw [h2]; exact classInv_recip_alg (r ^ 2) _ _ (pow_ne_zero 2 hr0) hE' hU'

/-- The missing degree-25 relation, at `r = -p`. -/
theorem classInv_eta_real (p a b : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (ha : a = ch02FReal (p ^ 2) / (p ^ 2 * ch02FReal (p ^ 50)))
    (hb : b = ch02FReal (-p) / (p * ch02FReal (-(p ^ 25)))) :
    a^4*b^4 + 25*a^2*b^2 - a^6 - 4*a^5*b - 4*a*b^5 - b^6 = 0 := by
  have hpk (k : ℕ) (hk : k ≠ 0) : |p ^ k| < 1 := by
    rw [abs_of_pos (pow_pos hp k)]; exact pow_lt_one₀ hp.le hp1 hk
  have hn : |-p| < 1 := by rwa [abs_neg, abs_of_pos hp]
  have h := classInv_etaC ((-p : ℝ) : ℂ)
    (by rwa [Complex.norm_real, Real.norm_eq_abs])
    (by exact_mod_cast (neg_ne_zero.mpr hp.ne'))
  have e1 := classInv_euler_cast (-p) hn
  have e25 : RNotes.eulerFunction (((-p : ℝ) : ℂ) ^ 25) =
      ((ch02FReal (-(p ^ 25)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, show (-p) ^ 25 = -(p ^ 25) by ring]
    exact classInv_euler_cast _ (by rw [abs_neg]; exact hpk 25 (by norm_num))
  have e2 : RNotes.eulerFunction (((-p : ℝ) : ℂ) ^ 2) =
      ((ch02FReal (p ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, show (-p) ^ 2 = p ^ 2 by ring]
    exact classInv_euler_cast _ (hpk 2 (by norm_num))
  have e50 : RNotes.eulerFunction (((-p : ℝ) : ℂ) ^ 50) =
      ((ch02FReal (p ^ 50) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, show (-p) ^ 50 = p ^ 50 by ring]
    exact classInv_euler_cast _ (hpk 50 (by norm_num))
  rw [e1, e25, e2, e50] at h
  have hP : ch02FReal (-p) / (-p * ch02FReal (-(p ^ 25))) = -b := by
    rw [hb, neg_mul, div_neg]
  have hQ : ch02FReal (p ^ 2) / ((-p) ^ 2 * ch02FReal (p ^ 50)) = a := by
    rw [ha, neg_sq]
  have hPc := congrArg Complex.ofReal hP
  have hQc := congrArg Complex.ofReal hQ
  push_cast at h hPc hQc
  rw [hPc, hQc] at h
  unfold RNotes.P2M.PartI.etaPolyC at h
  have h' : (-b)^4*a^4 + 25*(-b)^2*a^2 - a^6 + 4*(-b)*a^5
      + 4*(-b)^5*a - (-b)^6 = 0 := by exact_mod_cast h
  linear_combination h'

theorem classInv_sqrt25 (m : ℝ) : Real.sqrt m = 5 * Real.sqrt (m / 25) := by
  rw [← classInv_sqrt_mul 5 _ (by norm_num)]; congr 1; ring

theorem classInv_link (m : ℝ) (hm : 0 < m) :
    (ch02A m)^4*(ch02A1 m)^4 + 25*(ch02A m)^2*(ch02A1 m)^2 - (ch02A m)^6
      - 4*(ch02A m)^5*(ch02A1 m) - 4*(ch02A m)*(ch02A1 m)^5 - (ch02A1 m)^6 = 0 := by
  have ht : 0 < Real.sqrt (m / 25) := Real.sqrt_pos.2 (by positivity)
  have hs := classInv_sqrt25 m
  generalize Real.sqrt (m / 25) = t at ht hs
  have hpt := mul_pos Real.pi_pos ht
  have key : ∀ x y z : ℝ, 1 / x * y / z = y / (x * z) := by
    intro x y z; rw [div_mul_eq_div_div, one_div_mul_eq_div]
  have e2 : Real.exp (-2*Real.pi*(5*t)/5) = Real.exp (-Real.pi*t)^2 :=
    classInv_exp_pow _ _ 2 (by push_cast; ring)
  have e50 : Real.exp (-10*Real.pi*(5*t)) = Real.exp (-Real.pi*t)^50 :=
    classInv_exp_pow _ _ 50 (by push_cast; ring)
  have e25 : Real.exp (-5*Real.pi*(5*t)) = Real.exp (-Real.pi*t)^25 :=
    classInv_exp_pow _ _ 25 (by push_cast; ring)
  have e1 : Real.exp (-Real.pi*(5*t)/5) = Real.exp (-Real.pi*t) := by
    congr 1; ring
  have i2 : Real.exp (2*Real.pi*(5*t)/5) = 1 / Real.exp (-Real.pi*t)^2 := by
    rw [eq_div_iff (by positivity), ← e2, ← Real.exp_add, ← Real.exp_zero]
    congr 1; ring
  have i1 : Real.exp (Real.pi*(5*t)/5) = 1 / Real.exp (-Real.pi*t) := by
    rw [eq_div_iff (Real.exp_pos _).ne', ← e1, ← Real.exp_add, ← Real.exp_zero]
    congr 1; ring
  apply classInv_eta_real (Real.exp (-Real.pi*t)) _ _ (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by nlinarith))
  · unfold ch02A; rw [hs, i2, e2, e50]; exact key _ _ _
  · unfold ch02A1; rw [hs, i1, e1, e25]; exact key _ _ _

theorem classInv_splits (m : ℝ) (hm : 0 < m) :
    ch02A m = ch02Aprime m * ch02Aprime (m / 25) ∧
    ch02A1 m = ch02A1prime m * ch02A1prime (m / 25) := by
  have ht : 0 < Real.sqrt (m / 25) := Real.sqrt_pos.2 (by positivity)
  have hs := classInv_sqrt25 m
  have key : ∀ a b c d e : ℝ, c ≠ 0 → e ≠ 0 →
      a * b * d / e = a * c / e * (b * d / c) := by
    intro a b c d e hc he; field_simp
  unfold ch02A ch02Aprime ch02A1 ch02A1prime
  rw [hs]
  generalize Real.sqrt (m / 25) = t at ht
  have hpt := mul_pos Real.pi_pos ht
  constructor
  · rw [show -2*Real.pi*(5*t)/5 = -2*Real.pi*t by ring,
      show -2*Real.pi*(5*t) = -10*Real.pi*t by ring,
      show 2*Real.pi*(5*t)/5 = Real.pi*(5*t)/3 + Real.pi*t/3 by ring, Real.exp_add]
    exact key _ _ _ _ _
      (classInv_FReal_pos _ (classInv_abs_exp _ (by nlinarith))).ne'
      (classInv_FReal_pos _ (classInv_abs_exp _ (by nlinarith))).ne'
  · rw [show -Real.pi*(5*t)/5 = -Real.pi*t by ring,
      show -Real.pi*(5*t) = -5*Real.pi*t by ring,
      show Real.pi*(5*t)/5 = Real.pi*(5*t)/6 + Real.pi*t/6 by ring, Real.exp_add]
    exact key _ _ _ _ _
      (classInv_FReal_pos _ (by
        rw [abs_neg]; exact classInv_abs_exp _ (by nlinarith))).ne'
      (classInv_FReal_pos _ (by
        rw [abs_neg]; exact classInv_abs_exp _ (by nlinarith))).ne'

theorem classInv_level (m : ℝ) (hm : 0 < m) :
    0 < ch02ClassG m ∧
    0 < ch02FReal (Real.exp (-10 * (Real.sqrt m * Real.pi))) ∧
    0 < ch02ClassG (25*m) / ch02ClassG m ∧ 0 < ch02A1prime m ∧
    ch02Aprime m = ch02A1prime m * (ch02ClassG (25*m) / ch02ClassG m) ∧
    ((ch02A1prime m^2 * (ch02ClassG (25*m) / ch02ClassG m))^2 - 5) *
        (ch02ClassG (25*m) / ch02ClassG m)^3 =
      (ch02A1prime m^2 * (ch02ClassG (25*m) / ch02ClassG m)) *
        ((ch02ClassG (25*m) / ch02ClassG m)^6 - 1) := by
  obtain ⟨y, q, u, v, w, hy, hq, hq1, hyq, hu, hv, hw, hA, hA1, hV, hU, hG, hg,
    hF10, hF5, hm5, hm5n⟩ := classInv_degree_five_data m hm
  refine ⟨hG, hF10, ?_⟩
  rw [hV, hA, hA1]
  refine ⟨by positivity, by positivity, by field_simp <;> ring, ?_⟩
  have hk : y^24*u^4*v^4 - 5*v^2 - y^24*u^2 + u^2*v^6 = 0 := by
    linear_combination y^24*hm5 - (u^2*v^6 - 5*v^2)*hyq
  have e : (((y^4*(u*v))^2*(y^4/v))^2 - 5)*(y^4/v)^3 -
      ((y^4*(u*v))^2*(y^4/v))*((y^4/v)^6 - 1) =
      y^12/v^5*(y^24*u^4*v^4 - 5*v^2 - y^24*u^2 + u^2*v^6) := by
    field_simp <;> ring
  rw [hk, mul_zero] at e
  exact sub_eq_zero.mp e

/-- Excludes the spurious factor. -/
theorem classInv_branch (b W x₁ x₂ V₁ V₂ : ℝ) (hb : 0 < b)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hV₁ : 0 < V₁) (hV₂ : 0 < V₂)
    (hW : W = V₁ * V₂) (hab : b^2 * W = x₁ * x₂)
    (h₁ : (x₁^2 - 5)*V₁^3 = x₁*(V₁^6 - 1))
    (h₂ : (x₂^2 - 5)*V₂^3 = x₂*(V₂^6 - 1))
    (heta : (b*W)^4*b^4 + 25*(b*W)^2*b^2 - (b*W)^6 - 4*(b*W)^5*b
      - 4*(b*W)*b^5 - b^6 = 0) :
    (b*W)^2*W - 5*W^2 = (b*W)*(W^3 + 2*W^2 - 2*W - 1) := by
  have hW0 : 0 < W := by rw [hW]; exact mul_pos hV₁ hV₂
  have hf : b^4*((b^2*W^2 - 5*W - b*(W^3+2*W^2-2*W-1)) *
      (b^2*W^2 - 5*W + b*(W^3+2*W^2-2*W-1))) = 0 := by linear_combination heta
  rcases mul_eq_zero.mp
    ((mul_eq_zero.mp hf).resolve_left (pow_pos hb 4).ne') with h | h
  · linear_combination W*h
  · have hs : (x₁+x₂)*(b^2*W - 5)*W^3 = x₁*x₂*(V₁^3+V₂^3)*(W^3-1) := by
      rw [hab, hW]; linear_combination x₂*V₂^3*h₁ + x₁*V₁^3*h₂
    have hpos : 0 < x₁*x₂*(V₁^3+V₂^3)*(W^2+W+1) +
        (x₁+x₂)*W^2*b*(W^2+3*W+1) := by positivity
    have hz : (x₁*x₂*(V₁^3+V₂^3)*(W^2+W+1) +
        (x₁+x₂)*W^2*b*(W^2+3*W+1))*(W-1) = 0 := by
      linear_combination (x₁+x₂)*W^2*h - hs
    have hW1 : W = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne')
    rw [hW1] at h ⊢
    linear_combination h

theorem classInv_D_form (A V : ℝ) (hA : A ≠ 0) (hV : V ≠ 0)
    (hkey : A^2*V^2 - 5*V^4 = A*(V^6 + 2*V^4 - 2*V^2 - 1)) :
    A/(Real.sqrt 5*V) - Real.sqrt 5*V/A =
      (V - 1/V)^3/Real.sqrt 5 + Real.sqrt 5*(V - 1/V) := by
  have h5 : Real.sqrt 5^2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : Real.sqrt 5 ≠ 0 := by positivity
  generalize Real.sqrt 5 = s at h5 h50 ⊢
  have e : A/(s*V) - s*V/A - ((V - 1/V)^3/s + s*(V - 1/V)) =
      (A^2*V^2 - s^2*V^4 - A*((V^2-1)^3 + s^2*V^2*(V^2-1)))/(s*V^3*A) := by
    field_simp <;> ring
  have hn : A^2*V^2 - s^2*V^4 - A*((V^2-1)^3 + s^2*V^2*(V^2-1)) = 0 := by
    rw [h5]; linear_combination hkey
  rw [hn, zero_div] at e
  exact sub_eq_zero.mp e

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter01.Entry_1_3_1_Products
  RNotes.PartI.Chapter03.RRDegreeTwoAnalytic in
open RNotes RNotes.P2M.PartI RNotes.PartI.Chapter01.Entry_1_3_1_Products
  RNotes.PartI.Chapter03.RRDegreeTwoAnalytic in
theorem RamanujanLostNotebook.PartI.theorem_2_3_1_a (n : ℚ) (hn : 0 < n) :
    let A : ℝ := ch02A ((n : ℝ));
    let V : ℝ := Real.sqrt ((ch02ClassG ((25 * (n : ℝ))) / ch02ClassG (((n : ℝ) / 25))));
    let D : ℝ := (V - (1 / V));
    (ch02FReal (Real.exp ((-10 * (Real.sqrt ((n : ℝ)) * Real.pi))))) ≠ 0 ∧
    (ch02ClassG (((n : ℝ) / 25))) ≠ 0 ∧
    ((Real.sqrt (5) * V)) ≠ 0 ∧
    (A) ≠ 0 ∧
    (V) ≠ 0 ∧
    (Real.sqrt (5)) ≠ 0 ∧
    0 ≤ ((ch02ClassG ((25 * (n : ℝ))) / ch02ClassG (((n : ℝ) / 25)))) ∧
    ((A / (Real.sqrt (5) * V)) - ((Real.sqrt (5) * V) / A)) =
      (((D ^ 3) / Real.sqrt (5)) + (Real.sqrt (5) * D)) := by
  intro A V D
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hG1, hF1, hV1, hQ1, hP1, hx1⟩ := classInv_level (n : ℝ) hn'
  obtain ⟨hG2, -, hV2, hQ2, hP2, hx2⟩ :=
    classInv_level ((n : ℝ)/25) (by positivity)
  rw [show (25:ℝ)*((n:ℝ)/25) = (n:ℝ) by ring] at hV2 hP2 hx2
  have hW : ch02ClassG (25*(n:ℝ)) / ch02ClassG ((n:ℝ)/25) =
      (ch02ClassG (25*(n:ℝ)) / ch02ClassG (n:ℝ)) *
      (ch02ClassG (n:ℝ) / ch02ClassG ((n:ℝ)/25)) := by
    have h1 := hG1.ne'
    have h2 := hG2.ne'
    field_simp
  have hW0 : 0 < ch02ClassG (25*(n:ℝ)) / ch02ClassG ((n:ℝ)/25) := by
    rw [hW]; exact mul_pos hV1 hV2
  obtain ⟨hsA, hsA1⟩ := classInv_splits (n:ℝ) hn'
  have hA : ch02A (n:ℝ) = (ch02A1prime (n:ℝ) * ch02A1prime ((n:ℝ)/25)) *
      (ch02ClassG (25*(n:ℝ)) / ch02ClassG ((n:ℝ)/25)) := by
    rw [hsA, hP1, hP2, hW]; ring
  have heta := classInv_link (n:ℝ) hn'
  rw [hsA1, hA] at heta
  have hkey := classInv_branch _ _ _ _ _ _ (mul_pos hQ1 hQ2)
    (mul_pos (pow_pos hQ1 2) hV1) (mul_pos (pow_pos hQ2 2) hV2) hV1 hV2 hW
    (by rw [hW]; ring) hx1 hx2 heta
  have hA0 : 0 < ch02A (n:ℝ) := by
    rw [hA]; exact mul_pos (mul_pos hQ1 hQ2) hW0
  have hVsq : V^2 = ch02ClassG (25*(n:ℝ)) / ch02ClassG ((n:ℝ)/25) :=
    Real.sq_sqrt hW0.le
  have hV0 : 0 < V := Real.sqrt_pos.2 hW0
  have hkey' : ch02A (n:ℝ)^2*V^2 - 5*V^4 =
      ch02A (n:ℝ)*(V^6 + 2*V^4 - 2*V^2 - 1) := by
    rw [show V^4 = (V^2)^2 by ring, show V^6 = (V^2)^3 by ring, hVsq, hA]
    linear_combination hkey
  exact ⟨hF1.ne', hG2.ne',
    (mul_pos (Real.sqrt_pos.2 (by norm_num)) hV0).ne', hA0.ne', hV0.ne',
    (Real.sqrt_pos.2 (by norm_num)).ne', hW0.le,
    classInv_D_form _ _ hA0.ne' hV0.ne' hkey'⟩

end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_2_3_1_c`

Title: Class-invariant evaluation relation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.3.1, p. 67, eq. (2.3.13).
Follows from: `theorem_2_3_1_a` (same key identity, since `ch02A = ch02A1 * V^2`).
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (n : ℚ) (hn : 0 < n) :
    let A1 : ℝ := ch02A1 ((n : ℝ));
    let V : ℝ := Real.sqrt ((ch02ClassG ((25 * (n : ℝ))) / ch02ClassG (((n : ℝ) / 25))));
    let D : ℝ := (V - (1 / V));
    (ch02FReal ((-Real.exp ((-5 * (Real.sqrt ((n : ℝ)) * Real.pi)))))) ≠ 0 ∧
    (ch02ClassG (((n : ℝ) / 25))) ≠ 0 ∧
    (Real.sqrt (5)) ≠ 0 ∧
    ((A1 * V)) ≠ 0 ∧
    (V) ≠ 0 ∧
    0 ≤ ((ch02ClassG ((25 * (n : ℝ))) / ch02ClassG (((n : ℝ) / 25)))) ∧
    (((A1 * V) / Real.sqrt (5)) - (Real.sqrt (5) / (A1 * V))) =
      (((D ^ 3) / Real.sqrt (5)) + (Real.sqrt (5) * D)) := by
  intro A1 V D
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hG1, hF1, hV1, hQ1, hP1, hx1⟩ := classInv_level (n : ℝ) hn'
  obtain ⟨hG2, -, hV2, hQ2, hP2, hx2⟩ :=
    classInv_level ((n : ℝ)/25) (by positivity)
  rw [show (25:ℝ)*((n:ℝ)/25) = (n:ℝ) by ring] at hV2 hP2 hx2
  have hW : ch02ClassG (25*(n:ℝ)) / ch02ClassG ((n:ℝ)/25) =
      (ch02ClassG (25*(n:ℝ)) / ch02ClassG (n:ℝ)) *
      (ch02ClassG (n:ℝ) / ch02ClassG ((n:ℝ)/25)) := by
    have h1 := hG1.ne'
    have h2 := hG2.ne'
    field_simp
  have hW0 : 0 < ch02ClassG (25*(n:ℝ)) / ch02ClassG ((n:ℝ)/25) := by
    rw [hW]; exact mul_pos hV1 hV2
  obtain ⟨hsA, hsA1⟩ := classInv_splits (n:ℝ) hn'
  have hA : ch02A (n:ℝ) = (ch02A1prime (n:ℝ) * ch02A1prime ((n:ℝ)/25)) *
      (ch02ClassG (25*(n:ℝ)) / ch02ClassG ((n:ℝ)/25)) := by
    rw [hsA, hP1, hP2, hW]; ring
  have heta := classInv_link (n:ℝ) hn'
  rw [hsA1, hA] at heta
  have hkey := classInv_branch _ _ _ _ _ _ (mul_pos hQ1 hQ2)
    (mul_pos (pow_pos hQ1 2) hV1) (mul_pos (pow_pos hQ2 2) hV2) hV1 hV2 hW
    (by rw [hW]; ring) hx1 hx2 heta
  have hA0 : 0 < ch02A (n:ℝ) := by
    rw [hA]; exact mul_pos (mul_pos hQ1 hQ2) hW0
  have hVsq : V^2 = ch02ClassG (25*(n:ℝ)) / ch02ClassG ((n:ℝ)/25) :=
    Real.sq_sqrt hW0.le
  have hV0 : 0 < V := Real.sqrt_pos.2 hW0
  have hkey' : ch02A (n:ℝ)^2*V^2 - 5*V^4 =
      ch02A (n:ℝ)*(V^6 + 2*V^4 - 2*V^2 - 1) := by
    rw [show V^4 = (V^2)^2 by ring, show V^6 = (V^2)^3 by ring, hVsq, hA]
    linear_combination hkey
  have hD := classInv_D_form _ _ hA0.ne' hV0.ne' hkey'
  have hA1pos : 0 < A1 := by
    change 0 < ch02A1 (n:ℝ)
    rw [hsA1]; exact mul_pos hQ1 hQ2
  have hA1V : A1 * V = ch02A (n:ℝ) / V := by
    change ch02A1 (n:ℝ) * V = ch02A (n:ℝ) / V
    rw [hA, ← hsA1, ← hVsq]
    field_simp [hV0.ne']
  have hconv : (ch02A (n:ℝ) / V) / Real.sqrt 5 - Real.sqrt 5 / (ch02A (n:ℝ) / V) =
      ch02A (n:ℝ) / (Real.sqrt 5 * V) - Real.sqrt 5 * V / ch02A (n:ℝ) := by
    field_simp [hA0.ne', hV0.ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5)).ne']
  have hF5 : ch02FReal (-Real.exp (-5 * (Real.sqrt (n:ℝ) * Real.pi))) ≠ 0 := by
    apply (classInv_FReal_pos _ ?_).ne'
    rw [abs_neg]
    apply classInv_abs_exp
    have : 0 < Real.sqrt (n:ℝ) * Real.pi :=
      mul_pos (Real.sqrt_pos.2 hn') Real.pi_pos
    nlinarith
  refine ⟨hF5, hG2.ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5)).ne',
    (mul_pos hA1pos hV0).ne', hV0.ne', hW0.le, ?_⟩
  rw [hA1V, hconv]
  exact hD
