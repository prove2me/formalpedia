-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_6_3_approximation
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:34:40.220001+00:00
-- url     : https://prove2.me/submissions/b6cd6d8b-cc60-47bd-a5e5-0d3f824e1674

import Definitions.hex_05.hex_96.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxF
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_0e.hex_6b.Def_RamanujanLostNotebook_PartI_ch06_ch6Zero
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_99.hex_ac.Def_RNotes_P2M_PartI_ch6_rr_real_zero
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_6_3_approximation`

Title: Algebraic approximation to q₀.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.3, p. 167, eq. (6.6.8).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter Topology
open scoped BigOperators Topology

noncomputable section

/-- `E_a(q) = 1 - (a-1)q - (2a+1)q²`. -/
def Ea (a q : ℝ) : ℝ := 1 - (a-1)*q - (2*a+1)*q^2

/-- The degree-8 Hermite–Padé factor `M_a(q)`. -/
def Ma (a q : ℝ) : ℝ :=
  1 - 2*q + 2*q^2 - a*q^3 - 4*q^3 + 2*a*q^4 + 7*q^4 - 4*a*q^5 - 10*q^5
    + 9*a*q^6 + 16*q^6 - 17*a*q^7 + a^2*q^8

/-- The remainder `R_a(q)` of the Hermite–Padé division. -/
def Ra (a q : ℝ) : ℝ :=
  2*a^3*q^10 + a^2*q^10 - 35*a^2*q^9 - 17*a*q^9 + 58*a*q^8 + 16*q^8 - 26*q^7

/-- `Π_a(q) = D_a(q) - a q (1-q²)(1-q³) + a² q⁴ (1-q³) - a³ q⁹`. -/
def Pi_a (a q : ℝ) : ℝ :=
  (1-q)*(1-q^2)*(1-q^3) - a*q*(1-q^2)*(1-q^3) + a^2*q^4*(1-q^3) - a^3*q^9

/-- `D_a(q) = (1-q)(1-q²)(1-q³)`. -/
def Da (a q : ℝ) : ℝ := (1-q)*(1-q^2)*(1-q^3)

/-- H1: the square root is between `a+2` and `a+3`. -/
theorem sqrt_lo (a : ℝ) (ha : 100 ≤ a) : a + 2 ≤ Real.sqrt ((a+1)*(a+5)) := by
  rw [Real.le_sqrt (by linarith) (by nlinarith)]
  nlinarith

/-- H1: the square root is at most `a+3`. -/
theorem sqrt_hi (a : ℝ) (ha : 100 ≤ a) : Real.sqrt ((a+1)*(a+5)) ≤ a + 3 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

/-- H1: `s² = (a+1)(a+5)`. -/
theorem sqrt_sq (a : ℝ) (ha : 0 ≤ a) : (Real.sqrt ((a+1)*(a+5)))^2 = (a+1)*(a+5) :=
  Real.sq_sqrt (by nlinarith)

/-- H1: `1/(a+1) ≤ f ≤ 1/a`. -/
theorem f_bounds (a : ℝ) (ha : 100 ≤ a) :
    1/(a+1) ≤ ch6ApproxF a ∧ ch6ApproxF a ≤ 1/a := by
  have hden : 0 < a - 1 + Real.sqrt ((a+1)*(a+5)) := by
    have h := sqrt_lo a ha
    linarith
  constructor
  · unfold ch6ApproxF
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < a+1) hden]
    have h := sqrt_hi a ha
    nlinarith
  · unfold ch6ApproxF
    rw [div_le_div_iff₀ hden (by linarith : (0:ℝ) < a)]
    have h := sqrt_lo a ha
    nlinarith

/-- H2: `E_a(f) = 0`. -/
theorem Ea_f (a : ℝ) (ha : 100 ≤ a) : Ea a (ch6ApproxF a) = 0 := by
  have hs := sqrt_sq a (by linarith)
  have hden : a - 1 + Real.sqrt ((a+1)*(a+5)) ≠ 0 := by
    have h := sqrt_lo a ha
    linarith
  unfold Ea ch6ApproxF
  field_simp [hden]
  nlinarith [hs]

/-- H3a: the Hermite–Padé division. -/
theorem Pi_eq (a q : ℝ) : Pi_a a q = Ea a q * Ma a q + Ra a q := by
  unfold Pi_a Ea Ma Ra
  ring

/-- H3b: `E_a(q) - E_a(f) = (f-q)*((a-1)+(2a+1)(q+f))`. -/
theorem Ea_sub (a q : ℝ) :
    Ea a q - Ea a (ch6ApproxF a) =
      (ch6ApproxF a - q) * ((a-1) + (2*a+1)*(q + ch6ApproxF a)) := by
  unfold Ea ch6ApproxF
  ring

/-- H3c: `(1 - t1 + t2 - t3) * D = Π`. -/
theorem N3_mul_D (a q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1 - tR a q 1 + tR a q 2 - tR a q 3) * Da a q = Pi_a a q := by
  have h1 : 1 - q ≠ 0 := by linarith
  have h2 : 1 - q^2 ≠ 0 := by
    have := pow_lt_one₀ hq0 hq1 (by norm_num : (2:ℕ) ≠ 0)
    linarith
  have h3 : 1 - q^3 ≠ 0 := by
    have := pow_lt_one₀ hq0 hq1 (by norm_num : (3:ℕ) ≠ 0)
    linarith
  have hp1 : (∏ k ∈ Finset.range 1, (1 - q * q^k)) = 1 - q := by
    simp [Finset.prod_range_one]
  have hp2 : (∏ k ∈ Finset.range 2, (1 - q * q^k)) = (1-q)*(1-q^2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; ring
  have hp3 : (∏ k ∈ Finset.range 3, (1 - q * q^k)) = (1-q)*(1-q^2)*(1-q^3) := by
    rw [Finset.prod_range_succ, hp2]; ring
  simp only [tR, Da, Pi_a]
  rw [hp1, hp2, hp3]
  field_simp [h1, h2, h3]
  ring

/-- Monomial bound used for the remainder and the denominator factor. -/
theorem monom_bound (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a))
    (i j : ℕ) (hij : i ≤ j) :
    a^i * q^j ≤ (3/2)^j / a^(j-i) := by
  have ha0 : 0 < a := by linarith
  have haq : a*q ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
    have h' : a * (3/(2*a)) = 3/2 := by field_simp
    linarith
  have hji : j = i + (j-i) := by omega
  calc a^i * q^j = a^i * q^(i + (j-i)) := by conv_lhs => rw [hji]
    _ = a^i * (q^i * q^(j-i)) := by rw [pow_add]
    _ = (a*q)^i * q^(j-i) := by rw [mul_pow]; ring
    _ ≤ (3/2)^i * (3/(2*a))^(j-i) := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (mul_nonneg (le_of_lt ha0) hq0) haq i
        · exact pow_le_pow_left₀ hq0 hq (j-i)
        · positivity
        · positivity
    _ = (3/2)^j / a^(j-i) := by
        have h2a : (3:ℝ)/(2*a) = (3/2) * a⁻¹ := by field_simp
        rw [h2a, mul_pow, inv_pow]
        rw [show (3/2:ℝ)^i * ((3/2)^(j-i) * (a^(j-i))⁻¹)
              = ((3/2)^i * (3/2)^(j-i)) * (a^(j-i))⁻¹ by ring]
        rw [show (3/2:ℝ)^i * (3/2)^(j-i) = (3/2)^j by rw [← pow_add, show i + (j-i) = j by omega]]
        ring

/-- Monomial bound with `a⁻⁷`. -/
theorem monom_bound7 (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a))
    (i j : ℕ) (hij : i + 7 ≤ j) :
    a^i * q^j ≤ (3/2)^j / a^7 := by
  have h := monom_bound a q ha hq0 hq i j (by omega)
  have haj : a^7 ≤ a^(j-i) := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ a) (by omega)
  calc a^i * q^j ≤ (3/2)^j / a^(j-i) := h
    _ ≤ (3/2)^j / a^7 := by
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _) haj

/-- Monomial bound with `100⁻⁽ʲ⁻ⁱ⁾`. -/
theorem monom_bound100 (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a))
    (i j : ℕ) (hij : i ≤ j) :
    a^i * q^j ≤ (3/2)^j / 100^(j-i) := by
  have h := monom_bound a q ha hq0 hq i j hij
  have h100 : (100:ℝ)^(j-i) ≤ a^(j-i) := pow_le_pow_left₀ (by norm_num) ha _
  calc a^i * q^j ≤ (3/2)^j / a^(j-i) := h
    _ ≤ (3/2)^j / 100^(j-i) := by
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _) h100

/-- H4: `|R_a(q)| ≤ 4600/a⁷` on `0 ≤ q ≤ 3/(2a)`. -/
theorem Ra_bound (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    |Ra a q| ≤ 4600/a^7 := by
  have ha0 : 0 < a := by linarith
  have e1 : a^3 * q^10 ≤ (3/2)^10 / a^7 := monom_bound7 a q ha hq0 hq 3 10 (by norm_num)
  have e2 : a^2 * q^10 ≤ (3/2)^10 / a^7 := monom_bound7 a q ha hq0 hq 2 10 (by norm_num)
  have e3 : a^2 * q^9 ≤ (3/2)^9 / a^7 := monom_bound7 a q ha hq0 hq 2 9 (by norm_num)
  have e4 : a * q^9 ≤ (3/2)^9 / a^7 := by
    have h := monom_bound7 a q ha hq0 hq 1 9 (by norm_num); simpa using h
  have e5 : a * q^8 ≤ (3/2)^8 / a^7 := by
    have h := monom_bound7 a q ha hq0 hq 1 8 (by norm_num); simpa using h
  have e6 : q^8 ≤ (3/2)^8 / a^7 := by
    have h := monom_bound7 a q ha hq0 hq 0 8 (by norm_num); simpa using h
  have e7 : q^7 ≤ (3/2)^7 / a^7 := by
    have h := monom_bound7 a q ha hq0 hq 0 7 (by norm_num); simpa using h
  have n1 : 0 ≤ a^3 * q^10 := by positivity
  have n2 : 0 ≤ a^2 * q^10 := by positivity
  have n3 : 0 ≤ a^2 * q^9 := by positivity
  have n4 : 0 ≤ a * q^9 := by positivity
  have n5 : 0 ≤ a * q^8 := by positivity
  have n6 : 0 ≤ q^8 := by positivity
  have n7 : 0 ≤ q^7 := by positivity
  have e1' : a^3*q^10 * a^7 ≤ (3/2)^10 := by
    have h := e1; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e2' : a^2*q^10 * a^7 ≤ (3/2)^10 := by
    have h := e2; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e3' : a^2*q^9 * a^7 ≤ (3/2)^9 := by
    have h := e3; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e4' : a*q^9 * a^7 ≤ (3/2)^9 := by
    have h := e4; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e5' : a*q^8 * a^7 ≤ (3/2)^8 := by
    have h := e5; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e6' : q^8 * a^7 ≤ (3/2)^8 := by
    have h := e6; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e7' : q^7 * a^7 ≤ (3/2)^7 := by
    have h := e7; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have hS : (2*(3/2)^10 + (3/2)^10 + 35*(3/2)^9 + 17*(3/2)^9 + 58*(3/2)^8
      + 16*(3/2)^8 + 26*(3/2)^7 : ℝ) ≤ 4600 := by norm_num
  have p7 : 0 < a^7 := pow_pos ha0 7
  have m1 : 0 ≤ a^3*q^10*a^7 := by positivity
  have m2 : 0 ≤ a^2*q^10*a^7 := by positivity
  have m3 : 0 ≤ a^2*q^9*a^7 := by positivity
  have m4 : 0 ≤ a*q^9*a^7 := by positivity
  have m5 : 0 ≤ a*q^8*a^7 := by positivity
  have m6 : 0 ≤ q^8*a^7 := by positivity
  have m7 : 0 ≤ q^7*a^7 := by positivity
  have hR : Ra a q * a^7 = 2*(a^3*q^10*a^7) + a^2*q^10*a^7 - 35*(a^2*q^9*a^7)
      - 17*(a*q^9*a^7) + 58*(a*q^8*a^7) + 16*(q^8*a^7) - 26*(q^7*a^7) := by
    unfold Ra; ring
  have hmain : |Ra a q * a^7| ≤ 4600 := by
    rw [abs_le, hR]
    constructor <;> linarith [e1', e2', e3', e4', e5', e6', e7', m1, m2, m3, m4, m5, m6, m7, hS]
  rw [le_div_iff₀ p7]
  calc |Ra a q| * a^7 = |Ra a q * a^7| := by rw [abs_mul, abs_of_pos p7]
    _ ≤ 4600 := hmain

/-- H4: `M_a(q) ≥ 1/2` on `0 ≤ q ≤ 3/(2a)`. -/
theorem Ma_bound (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    1/2 ≤ Ma a q := by
  have e0 : q ≤ (3/2)^1 / 100^1 := by
    have h := monom_bound100 a q ha hq0 hq 0 1 (by norm_num); simpa using h
  have e1 : q^2 ≤ (3/2)^2 / 100^2 := by
    have h := monom_bound100 a q ha hq0 hq 0 2 (by norm_num); simpa using h
  have e2 : a*q^3 ≤ (3/2)^3 / 100^2 := by
    have h := monom_bound100 a q ha hq0 hq 1 3 (by norm_num); simpa using h
  have e3 : q^3 ≤ (3/2)^3 / 100^3 := by
    have h := monom_bound100 a q ha hq0 hq 0 3 (by norm_num); simpa using h
  have e4 : a*q^4 ≤ (3/2)^4 / 100^3 := by
    have h := monom_bound100 a q ha hq0 hq 1 4 (by norm_num); simpa using h
  have e5 : q^4 ≤ (3/2)^4 / 100^4 := by
    have h := monom_bound100 a q ha hq0 hq 0 4 (by norm_num); simpa using h
  have e6 : a*q^5 ≤ (3/2)^5 / 100^4 := by
    have h := monom_bound100 a q ha hq0 hq 1 5 (by norm_num); simpa using h
  have e7 : q^5 ≤ (3/2)^5 / 100^5 := by
    have h := monom_bound100 a q ha hq0 hq 0 5 (by norm_num); simpa using h
  have e8 : a*q^6 ≤ (3/2)^6 / 100^5 := by
    have h := monom_bound100 a q ha hq0 hq 1 6 (by norm_num); simpa using h
  have e9 : q^6 ≤ (3/2)^6 / 100^6 := by
    have h := monom_bound100 a q ha hq0 hq 0 6 (by norm_num); simpa using h
  have e10 : a*q^7 ≤ (3/2)^7 / 100^6 := by
    have h := monom_bound100 a q ha hq0 hq 1 7 (by norm_num); simpa using h
  have e11 : a^2*q^8 ≤ (3/2)^8 / 100^6 := by
    have h := monom_bound100 a q ha hq0 hq 2 8 (by norm_num); simpa using h
  have n0 : 0 ≤ q := hq0
  have n1 : 0 ≤ q^2 := by positivity
  have n2 : 0 ≤ a*q^3 := by positivity
  have n3 : 0 ≤ q^3 := by positivity
  have n4 : 0 ≤ a*q^4 := by positivity
  have n5 : 0 ≤ q^4 := by positivity
  have n6 : 0 ≤ a*q^5 := by positivity
  have n7 : 0 ≤ q^5 := by positivity
  have n8 : 0 ≤ a*q^6 := by positivity
  have n9 : 0 ≤ q^6 := by positivity
  have n10 : 0 ≤ a*q^7 := by positivity
  have n11 : 0 ≤ a^2*q^8 := by positivity
  have hS : (2*((3/2)^1/100^1) + 2*((3/2)^2/100^2) + ((3/2)^3/100^2) + 4*((3/2)^3/100^3)
      + 2*((3/2)^4/100^3) + 7*((3/2)^4/100^4) + 4*((3/2)^5/100^4) + 10*((3/2)^5/100^5)
      + 9*((3/2)^6/100^5) + 16*((3/2)^6/100^6) + 17*((3/2)^7/100^6) + ((3/2)^8/100^6) : ℝ) ≤ 1/2 := by
    norm_num
  have habs : |Ma a q - 1| ≤
      (2*((3/2)^1/100^1) + 2*((3/2)^2/100^2) + ((3/2)^3/100^2) + 4*((3/2)^3/100^3)
      + 2*((3/2)^4/100^3) + 7*((3/2)^4/100^4) + 4*((3/2)^5/100^4) + 10*((3/2)^5/100^5)
      + 9*((3/2)^6/100^5) + 16*((3/2)^6/100^6) + 17*((3/2)^7/100^6) + ((3/2)^8/100^6)) := by
    rw [abs_le]
    constructor
    · unfold Ma
      nlinarith [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]
    · unfold Ma
      nlinarith [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]
  have habs' := abs_le.mp habs
  linarith [habs'.1, habs'.2, hS]

/-- H4: `1/2 ≤ D_a(q) ≤ 1` on `0 ≤ q ≤ 3/(2a)`. -/
theorem Da_bounds (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    1/2 ≤ Da a q ∧ Da a q ≤ 1 := by
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have h1 : 0 ≤ 1 - q := by linarith
  have h2 : 0 ≤ 1 - q^2 := by nlinarith [hq0, hqle]
  have h3 : 0 ≤ 1 - q^3 := by nlinarith [hq0, hqle]
  constructor
  · have e1 : 1 - 3/200 ≤ 1 - q := by linarith
    have e2 : 1 - 3/200 ≤ 1 - q^2 := by nlinarith [hq0, hqle]
    have e3 : 1 - 3/200 ≤ 1 - q^3 := by nlinarith [hq0, hqle]
    have h01 : (0:ℝ) ≤ 1 - 3/200 := by norm_num
    have hm1 : (1-3/200)*(1-3/200) ≤ (1-q)*(1-q^2) := mul_le_mul e1 e2 h01 h1
    have hm2 : (1-3/200)*(1-3/200)*(1-3/200) ≤ (1-q)*(1-q^2)*(1-q^3) :=
      mul_le_mul hm1 e3 h01 (by positivity)
    have hnum : (1/2:ℝ) ≤ (1-3/200)^3 := by norm_num
    unfold Da
    calc (1/2:ℝ) ≤ (1-3/200)^3 := hnum
      _ = (1-3/200)*(1-3/200)*(1-3/200) := by ring
      _ ≤ _ := hm2
  · have e1 : 1 - q ≤ 1 := by linarith
    have e2 : 1 - q^2 ≤ 1 := by nlinarith [sq_nonneg q]
    have e3 : 1 - q^3 ≤ 1 := by nlinarith [pow_nonneg hq0 3]
    have hm1 : (1-q)*(1-q^2) ≤ 1*1 := mul_le_mul e1 e2 (by positivity) (by linarith)
    have hm2 : (1-q)*(1-q^2)*(1-q^3) ≤ 1*1*1 :=
      mul_le_mul hm1 e3 (by positivity) (by norm_num)
    unfold Da
    calc (1-q)*(1-q^2)*(1-q^3) ≤ 1*1*1 := hm2
      _ = 1 := by ring

/-- H4: `tR a q 4 ≤ 1314/a¹²` on `0 ≤ q ≤ 3/(2a)`. -/
theorem t4_bound (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    tR a q 4 ≤ 1314/a^12 := by
  have ha0 : 0 < a := by linarith
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have hp1 : (∏ k ∈ Finset.range 1, (1 - q * q^k)) = 1 - q := by
    simp [Finset.prod_range_one]
  have hp2 : (∏ k ∈ Finset.range 2, (1 - q * q^k)) = (1-q)*(1-q^2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; ring
  have hp3 : (∏ k ∈ Finset.range 3, (1 - q * q^k)) = (1-q)*(1-q^2)*(1-q^3) := by
    rw [Finset.prod_range_succ, hp2]; ring
  have hp4 : (∏ k ∈ Finset.range 4, (1 - q * q^k)) = (1-q)*(1-q^2)*(1-q^3)*(1-q^4) := by
    rw [Finset.prod_range_succ, hp3]; ring
  have hprod : (1/2:ℝ) ≤ ∏ k ∈ Finset.range 4, (1 - q * q^k) := by
    rw [hp4]
    have e1 : 1 - 3/200 ≤ 1 - q := by linarith
    have e2 : 1 - 3/200 ≤ 1 - q^2 := by nlinarith [hq0, hqle]
    have e3 : 1 - 3/200 ≤ 1 - q^3 := by nlinarith [hq0, hqle]
    have e4 : 1 - 3/200 ≤ 1 - q^4 := by nlinarith [hq0, hqle]
    have h01 : (0:ℝ) ≤ 1 - 3/200 := by norm_num
    have hm1 : (1-3/200)*(1-3/200) ≤ (1-q)*(1-q^2) := mul_le_mul e1 e2 h01 (by linarith)
    have hm2 : (1-3/200)*(1-3/200)*(1-3/200) ≤ (1-q)*(1-q^2)*(1-q^3) :=
      mul_le_mul hm1 e3 h01 (by positivity)
    have hm3 : (1-3/200)*(1-3/200)*(1-3/200)*(1-3/200)
        ≤ (1-q)*(1-q^2)*(1-q^3)*(1-q^4) := mul_le_mul hm2 e4 h01 (by positivity)
    have hnum : (1/2:ℝ) ≤ (1-3/200)^4 := by norm_num
    calc (1/2:ℝ) ≤ (1-3/200)^4 := hnum
      _ = (1-3/200)*(1-3/200)*(1-3/200)*(1-3/200) := by ring
      _ ≤ _ := hm3
  have hnum : a^4 * q^16 ≤ (3/2)^16 / a^12 := by
    have h1 : a^4 * q^16 = (a*q)^4 * q^12 := by
      rw [show 16 = 4 + 12 by norm_num, pow_add]; ring
    rw [h1]
    have haq : a*q ≤ 3/2 := by
      have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
      have h' : a * (3/(2*a)) = 3/2 := by field_simp
      linarith
    have h2 : (a*q)^4 * q^12 ≤ (3/2)^4 * (3/(2*a))^12 := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (mul_nonneg (le_of_lt ha0) hq0) haq 4
      · exact pow_le_pow_left₀ hq0 hq 12
      · positivity
      · positivity
    have h3 : (3/2:ℝ)^4 * (3/(2*a))^12 = (3/2)^16 / a^12 := by ring
    linarith
  calc tR a q 4 = a^4 * q^16 / ∏ k ∈ Finset.range 4, (1 - q * q^k) := by simp [tR]
    _ ≤ a^4 * q^16 / (1/2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 1/2) hprod
    _ = 2 * (a^4 * q^16) := by ring
    _ ≤ 2 * ((3/2)^16 / a^12) := by gcongr
    _ ≤ 1314/a^12 := by
        rw [show 2 * ((3/2)^16 / a^12) = (2*(3/2)^16) / a^12 by ring]
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Summability of the positive numerator terms. -/
theorem tR_summable (a q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => tR a q n) := by
  have hqC : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hsumC : Summable (fun n : ℕ => ((tR a q n : ℝ) : ℂ)) := by
    have h := Entry_1_6_1.squareTerm_summable (a:ℂ) (q:ℂ) hqC
    refine h.congr (fun n => ?_)
    rw [Entry_1_6_1.squareTerm, RNotes.finiteQPoch_eq_prod_range, tR]
    push_cast <;> ring
  exact Complex.summable_ofReal.mp hsumC

/-- Antitonicity of the positive numerator terms. -/
theorem tR_anti (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    ∀ i : ℕ, tR a q (i+2) ≤ tR a q (i+1) := by
  have ha0 : 0 < a := by linarith
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have hxk_lt : ∀ k : ℕ, q * q^k < 1 := by
    intro k
    rw [← pow_succ']
    exact pow_lt_one₀ hq0 hq1 (by omega)
  intro i
  have hP : 0 < ∏ k ∈ Finset.range (i+1), (1 - q * q^k) := by
    apply Finset.prod_pos
    intro k hk
    linarith [hxk_lt k]
  have hfac : 0 < 1 - q * q^(i+1) := by linarith [hxk_lt (i+1)]
  have haq : a*q ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
    have h' : a * (3/(2*a)) = 3/2 := by field_simp
    linarith
  have hkey : a * q^(2*i+3) + q^(i+2) ≤ 1 := by
    have h1 : a * q^(2*i+3) ≤ a * q^3 := by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_of_le_one hq0 hq1.le (by omega : 3 ≤ 2*i+3)
      · linarith
    have h2 : q^(i+2) ≤ q^2 := pow_le_pow_of_le_one hq0 hq1.le (by omega : 2 ≤ i+2)
    have h3 : a * q^3 ≤ (3/2) * (3/200)^2 := by
      rw [show a * q^3 = (a*q)*q^2 by ring]
      exact mul_le_mul haq (pow_le_pow_left₀ hq0 hqle 2) (by positivity) (by norm_num)
    have h4 : q^2 ≤ (3/200)^2 := pow_le_pow_left₀ hq0 hqle 2
    nlinarith [h1, h2, h3, h4]
  have hstep : a^(i+1+1) * q^((i+1+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k))
      = a^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k)) * (a * q^(2*i+3)) := by
    have e1 : (i+1+1)^2 = (i+1)^2 + (2*i+3) := by ring
    rw [e1, pow_add q ((i+1)^2) (2*i+3), pow_succ a (i+1)]
    ring
  have hbase : 0 ≤ a^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k)) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg hq0 _)) hP.le
  have hle : a * q^(2*i+3) ≤ 1 - q * q^(i+1) := by
    have hqq : q * q^(i+1) = q^(i+2) := by ring
    rw [hqq]; linarith [hkey]
  show tR a q (i+1+1) ≤ tR a q (i+1)
  unfold tR
  rw [Finset.prod_range_succ, div_le_div_iff₀ (mul_pos hP hfac) hP, hstep]
  calc a^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k)) * (a * q^(2*i+3))
      ≤ a^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k))
          * (1 - q * q^(i+1)) := mul_le_mul_of_nonneg_left hle hbase
    _ = _ := by ring

/-- Summability of the positive denominator terms. -/
theorem sR_summable (a q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => sR a q n) := by
  have hqC : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hsumC : Summable (fun n : ℕ => ((sR a q n : ℝ) : ℂ)) := by
    have h := Entry_1_6_1.squareTerm_summable ((a:ℂ)*(q:ℂ)) (q:ℂ) hqC
    refine h.congr (fun n => ?_)
    have he : n * (n+1) = n + n^2 := by ring
    rw [Entry_1_6_1.squareTerm, RNotes.finiteQPoch_eq_prod_range, sR, he, pow_add]
    push_cast <;> ring
  exact Complex.summable_ofReal.mp hsumC

/-- Antitonicity of the positive denominator terms. -/
theorem sR_anti (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    ∀ n : ℕ, sR a q (n+1) ≤ sR a q n := by
  have ha0 : 0 < a := by linarith
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have hxk_lt : ∀ k : ℕ, q * q^k < 1 := by
    intro k
    rw [← pow_succ']
    exact pow_lt_one₀ hq0 hq1 (by omega)
  intro n
  have hP : 0 < ∏ k ∈ Finset.range n, (1 - q * q^k) := by
    apply Finset.prod_pos
    intro k hk
    linarith [hxk_lt k]
  have hfac : 0 < 1 - q * q^n := by linarith [hxk_lt n]
  have haq : a*q ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
    have h' : a * (3/(2*a)) = 3/2 := by field_simp
    linarith
  have hkey : a * q^(2*n+2) + q^(n+1) ≤ 1 := by
    have h1 : a * q^(2*n+2) ≤ a * q^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (by omega : 2 ≤ 2*n+2)) ha0.le
    have h2 : q^(n+1) ≤ q :=
      (pow_le_pow_of_le_one hq0 hq1.le (by omega : 1 ≤ n+1)).trans_eq (pow_one q)
    have h3 : a * q^2 ≤ (3/2) * (3/200) := by
      rw [show a * q^2 = (a*q)*q by ring]
      exact mul_le_mul haq hqle hq0 (by norm_num)
    nlinarith [h1, h2, h3, hqle]
  have hstep : a^(n+1) * q^((n+1)*(n+1+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k))
      = a^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) * (a * q^(2*n+2)) := by
    have e1 : (n+1)*(n+1+1) = n*(n+1) + (2*n+2) := by ring
    rw [e1, pow_add q (n*(n+1)) (2*n+2), pow_succ a n]
    ring
  have hbase : 0 ≤ a^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg hq0 _)) hP.le
  have hle : a * q^(2*n+2) ≤ 1 - q * q^n := by
    have hqq : q * q^n = q^(n+1) := by ring
    rw [hqq]; linarith [hkey]
  unfold sR
  rw [Finset.prod_range_succ, div_le_div_iff₀ (mul_pos hP hfac) hP, hstep]
  calc a^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) * (a * q^(2*n+2))
      ≤ a^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) * (1 - q * q^n) :=
        mul_le_mul_of_nonneg_left hle hbase
    _ = _ := by ring

/-- `40000/a⁸ ≤ 1/(2a)` for `a ≥ 100`. -/
theorem C_bound (a : ℝ) (ha : 100 ≤ a) : 40000/a^8 ≤ 1/(2*a) := by
  have ha0 : 0 < a := by linarith
  have h7 : (80000:ℝ) ≤ a^7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) ha 7
    norm_num at h ⊢
    linarith
  rw [div_le_div_iff₀ (pow_pos ha0 8) (by positivity : (0:ℝ) < 2*a)]
  nlinarith [mul_le_mul_of_nonneg_right h7 (le_of_lt ha0)]

/-- The lower bracket endpoint is positive. -/
theorem lo_pos (a : ℝ) (ha : 100 ≤ a) : 0 < ch6ApproxF a - 40000/a^8 := by
  have ha0 : 0 < a := by linarith
  have hf := (f_bounds a ha).1
  have hC := C_bound a ha
  have h2 : 1/(2*a) < 1/(a+1) := by
    rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by linarith : (0:ℝ) < a+1)]
    linarith
  linarith

/-- The upper bracket endpoint is below one. -/
theorem hi_lt_one (a : ℝ) (ha : 100 ≤ a) : ch6ApproxF a + 40000/a^8 < 1 := by
  have ha0 : 0 < a := by linarith
  have hf := (f_bounds a ha).2
  have hC := C_bound a ha
  have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
  have h2 : 3/(2*a) < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
    linarith
  linarith

/-- H5: `rrNumR a` is positive on `(0, f - C/a⁸]`. -/
theorem rrNumR_pos (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 < q)
    (hql : q ≤ ch6ApproxF a - 40000/a^8) : 0 < rrNumR a q := by
  have ha0 : 0 < a := by linarith
  have hf := f_bounds a ha
  have hC : 0 < 40000/a^8 := by positivity
  have hqle : q ≤ 3/(2*a) := by
    have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
    have hCb := C_bound a ha
    linarith [hf.2, hCb, hsum, hql]
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith
  have hq0le : 0 ≤ q := le_of_lt hq0
  have hD := Da_bounds a q ha hq0le hqle
  have hM := Ma_bound a q ha hq0le hqle
  have hR := Ra_bound a q ha hq0le hqle
  have hEeq : Ea a q = (ch6ApproxF a - q) * ((a-1) + (2*a+1)*(q + ch6ApproxF a)) := by
    have h := Ea_sub a q
    rw [Ea_f a ha, sub_zero] at h
    exact h
  have hEpos : 0 < Ea a q := by
    rw [hEeq]
    apply mul_pos
    · linarith
    · have hf1 := hf.1
      nlinarith [hq0le, hf1, ha]
  have hEge : 20000/a^7 ≤ Ea a q := by
    rw [hEeq]
    have hB : a/2 ≤ (a-1) + (2*a+1)*(q + ch6ApproxF a) := by
      have hf1 := hf.1
      nlinarith [hq0le, hf1, ha]
    have hqf : 40000/a^8 ≤ ch6ApproxF a - q := by linarith
    have hmul := mul_le_mul hqf hB (by positivity : (0:ℝ) ≤ a/2) (by linarith)
    have heq : (40000/a^8) * (a/2) = 20000/a^7 := by
      rw [show (40000/a^8) * (a/2) = (40000*a)/(2*a^8) by ring]
      rw [div_eq_div_iff (by positivity : (2:ℝ)*a^8 ≠ 0) (by positivity : a^7 ≠ 0)]
      ring
    linarith
  have hPi : 0 < Pi_a a q := by
    rw [Pi_eq]
    have hE2 : 10000/a^7 ≤ Ea a q * Ma a q := by
      have hmul := mul_le_mul hEge hM (by positivity : (0:ℝ) ≤ 1/2) (le_of_lt hEpos)
      have heq : (20000/a^7) * (1/2) = 10000/a^7 := by ring
      linarith
    have hRge : -(4600/a^7) ≤ Ra a q :=
      le_trans (neg_le_neg hR) (neg_abs_le _)
    have h5400 : (0:ℝ) < 5400/a^7 := by positivity
    have h10000 : (10000:ℝ)/a^7 = 5400/a^7 + 4600/a^7 := by ring
    rw [h10000] at hE2
    linarith
  have hN3pos : 0 < 1 - tR a q 1 + tR a q 2 - tR a q 3 := by
    have hDpos : 0 < Da a q := lt_of_lt_of_le (by norm_num) hD.1
    have hND := N3_mul_D a q hq0le hq1
    have hN3eq : 1 - tR a q 1 + tR a q 2 - tR a q 3 = Pi_a a q / Da a q := by
      rw [eq_div_iff hDpos.ne']
      exact hND
    rw [hN3eq]
    exact div_pos hPi hDpos
  have hanti := tR_anti a q ha hq0le hqle
  have hsum := tR_summable a q hq0le hq1
  have hb := (ch6_rr_alternating_num a q hanti hsum 1).1
  have hN3le : 1 - tR a q 1 + tR a q 2 - tR a q 3 ≤ rrNumR a q := by
    have hsum3 : (∑ i ∈ Finset.range 3, (-1:ℝ)^i * tR a q (i+1))
        = tR a q 1 - tR a q 2 + tR a q 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      ring_nf
    rw [hsum3] at hb
    linarith
  linarith

/-- H6: `rrNumR a` is negative at `f + C/a⁸`. -/
theorem rrNumR_neg (a : ℝ) (ha : 100 ≤ a) :
    rrNumR a (ch6ApproxF a + 40000/a^8) < 0 := by
  set q : ℝ := ch6ApproxF a + 40000/a^8 with hqdef
  have ha0 : 0 < a := by linarith
  have hf := f_bounds a ha
  have hC := C_bound a ha
  have hqle : q ≤ 3/(2*a) := by
    have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
    rw [hqdef]
    linarith [hf.2, hC, hsum]
  have hq0le : 0 ≤ q := by
    rw [hqdef]
    have hf1 := hf.1
    have hCpos : 0 < 40000/a^8 := by positivity
    have hf1pos : (0:ℝ) < 1/(a+1) := by positivity
    linarith
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith [hqle, h]
  have hD := Da_bounds a q ha hq0le hqle
  have hM := Ma_bound a q ha hq0le hqle
  have hR := Ra_bound a q ha hq0le hqle
  have ht4 := t4_bound a q ha hq0le hqle
  have hEeq : Ea a q = (ch6ApproxF a - q) * ((a-1) + (2*a+1)*(q + ch6ApproxF a)) := by
    have h := Ea_sub a q
    rw [Ea_f a ha, sub_zero] at h
    exact h
  have hqf : ch6ApproxF a - q = -40000/a^8 := by rw [hqdef]; ring
  have hE : Ea a q ≤ -20000/a^7 := by
    rw [hEeq, hqf]
    have hB : a/2 ≤ (a-1) + (2*a+1)*(q + ch6ApproxF a) := by
      have hf1 : (a+1)⁻¹ ≤ ch6ApproxF a := by simpa [one_div] using hf.1
      have h2a1 : (0:ℝ) ≤ 2*a+1 := by linarith
      have h1 : (2*a+1)/(a+1) ≤ (2*a+1)*ch6ApproxF a := mul_le_mul_of_nonneg_left hf1 h2a1
      have h2 : (1:ℝ) ≤ (2*a+1)/(a+1) := by
        rw [le_div_iff₀ (by linarith : (0:ℝ) < a+1)]
        linarith
      have h3 : 0 ≤ (2*a+1)*q := mul_nonneg h2a1 hq0le
      nlinarith [h1, h2, h3, ha]
    have hnonpos : (-40000:ℝ)/a^8 ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (by positivity : (0:ℝ) ≤ 40000/a^8)
    have hmul : (-40000/a^8) * ((a-1) + (2*a+1)*(q + ch6ApproxF a))
        ≤ (-40000/a^8) * (a/2) := mul_le_mul_of_nonpos_left hB hnonpos
    have heq : (-40000/a^8) * (a/2) = -20000/a^7 := by
      rw [show (-40000/a^8) * (a/2) = (-40000*a)/(2*a^8) by ring]
      rw [div_eq_div_iff (by positivity : (2:ℝ)*a^8 ≠ 0) (by positivity : a^7 ≠ 0)]
      ring
    calc (-40000/a^8) * ((a-1) + (2*a+1)*(q + ch6ApproxF a))
        ≤ (-40000/a^8) * (a/2) := hmul
      _ = -20000/a^7 := heq
  have hPi : Pi_a a q ≤ -5400/a^7 := by
    rw [Pi_eq]
    have hE2 : Ea a q * Ma a q ≤ -10000/a^7 := by
      have h1 : Ea a q * Ma a q ≤ (-20000/a^7) * Ma a q :=
        mul_le_mul_of_nonneg_right hE (by linarith [hM])
      have hnonpos : (-20000:ℝ)/a^7 ≤ 0 := by
        rw [neg_div]
        exact neg_nonpos.mpr (by positivity : (0:ℝ) ≤ 20000/a^7)
      have h2 : (-20000/a^7) * Ma a q ≤ (-20000/a^7) * (1/2) :=
        mul_le_mul_of_nonpos_left hM hnonpos
      have heq : (-20000/a^7) * (1/2) = -10000/a^7 := by ring
      linarith
    have hRle : Ra a q ≤ 4600/a^7 := le_trans (le_abs_self _) hR
    have : (-10000:ℝ)/a^7 + 4600/a^7 = -5400/a^7 := by ring
    linarith
  have hDpos : 0 < Da a q := lt_of_lt_of_le (by norm_num) hD.1
  have hND := N3_mul_D a q hq0le hq1
  have hN3eq : 1 - tR a q 1 + tR a q 2 - tR a q 3 = Pi_a a q / Da a q := by
    rw [eq_div_iff hDpos.ne']
    exact hND
  have hPineg : Pi_a a q < 0 := by
    have h5400 : (0:ℝ) < 5400/a^7 := by positivity
    have hneg : (-5400:ℝ)/a^7 < 0 := by
      rw [show (-5400:ℝ)/a^7 = -(5400/a^7) by ring]
      linarith
    linarith
  have hdivle : Pi_a a q / Da a q ≤ Pi_a a q := by
    have hprod : 0 ≤ Pi_a a q * (Da a q - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (le_of_lt hPineg) (sub_nonpos.mpr hD.2)
    rw [div_le_iff₀ hDpos]
    nlinarith
  have hN3le : 1 - tR a q 1 + tR a q 2 - tR a q 3 ≤ -5400/a^7 := by
    rw [hN3eq]
    exact le_trans hdivle hPi
  have hanti := tR_anti a q ha hq0le hqle
  have hsum := tR_summable a q hq0le hq1
  have hb := (ch6_rr_alternating_num a q hanti hsum 2).2
  have hupper : rrNumR a q ≤ (1 - tR a q 1 + tR a q 2 - tR a q 3) + tR a q 4 := by
    have hsum4 : (∑ i ∈ Finset.range 4, (-1:ℝ)^i * tR a q (i+1))
        = tR a q 1 - tR a q 2 + tR a q 3 - tR a q 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      ring_nf
    rw [hsum4] at hb
    linarith
  have hfin : -5400/a^7 + 1314/a^12 < 0 := by
    have h5 : (100:ℝ)^5 ≤ a^5 := pow_le_pow_left₀ (by norm_num) ha 5
    have hkey : (1314:ℝ) < 5400 * a^5 := by nlinarith
    have hlt : 1314/a^12 < 5400/a^7 := by
      rw [div_lt_div_iff₀ (pow_pos ha0 12) (pow_pos ha0 7)]
      have hkey' := mul_lt_mul_of_pos_right hkey (pow_pos ha0 7)
      nlinarith [hkey']
    have hneg : (-5400:ℝ)/a^7 = -(5400/a^7) := by ring
    rw [hneg]
    linarith
  linarith [hupper, hN3le, ht4, hfin]

/-- H7: `rrDenR a` is nonzero on `[0, 3/(2a)]`. -/
theorem rrDenR_ne (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    rrDenR a q ≠ 0 := by
  have ha0 : 0 < a := by linarith
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith
  have hanti := sR_anti a q ha hq0 hq
  have hsum := sR_summable a q hq0 hq1
  have hb := ch6_rr_alternating_den a q hanti hsum
  have hs1 : sR a q 1 = a*q^2/(1-q) := by
    simp only [sR]
    rw [Finset.prod_range_one]
    field_simp
  have hb' : 1 - a*q^2/(1-q) ≤ rrDenR a q := by simpa [hs1] using hb
  have haq : a*q ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
    have h' : a * (3/(2*a)) = 3/2 := by field_simp
    linarith
  have hbound : a*q^2/(1-q) ≤ 450/19700 := by
    have h1 : a*q^2 ≤ (3/2)*(3/200) := by
      rw [show a*q^2 = (a*q)*q by ring]
      exact mul_le_mul haq hqle hq0 (by norm_num)
    have h2 : 1/(1-q) ≤ 200/197 := by
      rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 1-q) (by norm_num : (0:ℝ) < 197)]
      linarith
    have h3 : a*q^2/(1-q) = (a*q^2) * (1/(1-q)) := by ring
    rw [h3]
    have hm := mul_le_mul h1 h2 (by positivity : (0:ℝ) ≤ 1/(1-q)) (by norm_num : (0:ℝ) ≤ (3/2)*(3/200))
    have heq : (3/2)*(3/200)*(200/197) = 450/19700 := by norm_num
    linarith
  have hgt : (1/2:ℝ) ≤ rrDenR a q := by linarith
  linarith

/-- H8: continuity on the bracket. -/
theorem continuousOn_bracket (a : ℝ) (ha : 100 ≤ a) :
    ContinuousOn (rrNumR a)
      (Set.Icc (ch6ApproxF a - 40000/a^8) (ch6ApproxF a + 40000/a^8)) := by
  have ha0 : 0 < a := by linarith
  have hf := f_bounds a ha
  have hC := C_bound a ha
  have hρ0 : 0 < 3/(2*a) := by positivity
  have hρ1 : 3/(2*a) < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
    linarith
  have hratio : a * (3/(2*a))^2 < 1 - 3/(2*a) := by
    set ρ : ℝ := 3/(2*a) with hρdef
    have hx : a * ρ = 3/2 := by rw [hρdef]; field_simp
    have hstep : a * ρ^2 = (3/2) * ρ := by
      rw [show a * ρ^2 = (a*ρ)*ρ by ring, hx]
    rw [hstep]
    have hρlt : ρ < 2/5 := by
      rw [hρdef, div_lt_iff₀ (by positivity : (0:ℝ) < 2*a)]
      linarith
    have hsum : (3/2:ℝ) * ρ + ρ = (5/2) * ρ := by ring
    nlinarith [hρlt, hsum]
  have hcont := continuousOn_rrNumR a (3/(2*a)) (le_of_lt ha0) hρ0 hρ1 hratio
  refine hcont.mono ?_
  intro x hx
  constructor
  · have h0 : 0 < ch6ApproxF a - 40000/a^8 := lo_pos a ha
    linarith [hx.1]
  · have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
    linarith [hx.2, hf.2, hC, hsum]

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter Topology
open scoped BigOperators Topology
/-- Entry 6.6.3 (algebraic approximation to q₀). -/
theorem solution  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      ch6LeastZero a (ch6Zero a) ∧ |ch6Zero a - ch6ApproxF a| ≤ C / a ^ 8 := by
  refine ⟨100, 40000, by norm_num, by norm_num, ?_⟩
  intro a ha
  have h0 : 0 < ch6ApproxF a - 40000/a^8 := lo_pos a ha
  have hlt : ch6ApproxF a - 40000/a^8 < ch6ApproxF a + 40000/a^8 := by
    have hC : 0 < 40000/a^8 := by positivity
    linarith
  have h1 : ch6ApproxF a + 40000/a^8 < 1 := hi_lt_one a ha
  have hpos : ∀ x, 0 < x → x ≤ ch6ApproxF a - 40000/a^8 → 0 < rrNumR a x :=
    fun x hx hx' => rrNumR_pos a x ha hx hx'
  have hneg : rrNumR a (ch6ApproxF a + 40000/a^8) < 0 := rrNumR_neg a ha
  have hden : ∀ x ∈ Set.Icc (ch6ApproxF a - 40000/a^8) (ch6ApproxF a + 40000/a^8),
      rrDenR a x ≠ 0 := by
    intro x hx
    apply rrDenR_ne a x ha
    · linarith [hx.1, h0]
    · have hf := (f_bounds a ha).2
      have hC := C_bound a ha
      have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
      linarith [hx.2, hf, hC, hsum]
  have hcont : ContinuousOn (rrNumR a)
      (Set.Icc (ch6ApproxF a - 40000/a^8) (ch6ApproxF a + 40000/a^8)) :=
    continuousOn_bracket a ha
  obtain ⟨r, hlor, hrhi, hleast, hzero⟩ :=
    ch6_leastZero_of_bracket a (ch6ApproxF a - 40000/a^8) (ch6ApproxF a + 40000/a^8)
      h0 hlt h1 hpos hneg hden hcont
  refine ⟨?_, ?_⟩
  · rwa [hzero]
  · rw [hzero]
    rw [abs_le]
    constructor <;> linarith
