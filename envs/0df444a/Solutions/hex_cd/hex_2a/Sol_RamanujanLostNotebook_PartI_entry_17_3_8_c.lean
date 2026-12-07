-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_8_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:01:06.145945+00:00
-- url     : https://prove2.me/submissions/047bfaa3-cd4d-42eb-b06a-e7fe6f95b9cb

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_8_c`

Title: Degree-4 elliptic modular identity, component c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.8, p. 386.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter17 (K nome rp)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

private theorem entry1738c_equal_squares {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 = y^2) : x = y := by
  calc
    x = Real.sqrt (x^2) := (Real.sqrt_sq hx).symm
    _ = Real.sqrt (y^2) := congrArg Real.sqrt h
    _ = y := Real.sqrt_sq hy

private theorem entry1738c_K_bridge (a : ℝ) (ha : 0 ≤ a) :
    K a = completeEllipticK (Real.sqrt a) := by
  unfold K completeEllipticK
  rw [Real.sq_sqrt ha]

/-- Uniformization using the chapter's parameter a, rather than the modulus
sqrt a used by the Chapter 5 bridge. -/
private theorem entry1738c_uniformization (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      Real.sqrt a = thetaModulus (nome a) ∧
      Real.sqrt (1-a) = thetaComplement (nome a) ∧
      K a = Real.pi/2 * thetaThree (nome a)^2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) = Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hnome : ellipticNome (Real.sqrt a) = nome a := by
    unfold ellipticNome ratioNome nome
    rw [hc, ← entry1738c_K_bridge (1-a) (sub_nonneg.mpr ha1.le),
      ← entry1738c_K_bridge a ha0.le] <;> congr 1 <;> ring
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hnome] at h
  obtain ⟨hq0,hq1,hk,hkc,hK⟩ := h
  exact ⟨hq0,hq1,hk,hc.symm.trans hkc,
    (entry1738c_K_bridge a ha0.le).trans hK⟩

private theorem entry1738c_fourth_root (x : ℝ) (hx : 0 ≤ x) :
    rp x (1/4) = Real.sqrt (Real.sqrt x) := by
  unfold rp
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter17 (K nome rp)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 4 a b) :
    let m : ℝ := ch17K a / ch17K b;
    ((m * (Real.rpow (1 - a) (1 / 4 : ℝ))) + (Real.sqrt b)) = 1 := by
  have hratio : (4 : ℝ) * (K (1-a)/K a) = K (1-b)/K b := by
    change ((4 : ℕ) : ℝ)*K (1-a)/K a = K (1-b)/K b at hdegree
    simpa only [Nat.cast_ofNat,mul_div_assoc] using hdegree
  have hnome : nome b = nome a ^ (4 : ℕ) := by
    unfold nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat,mul_div_assoc]
    rw [← hratio]
    ring
  obtain ⟨hqa0,hqa1,_,hca,hKa⟩ := entry1738c_uniformization a ha0 ha1
  obtain ⟨hqb0,hqb1,hkb,_,hKb⟩ := entry1738c_uniformization b hb0 hb1
  obtain ⟨_,h3a,h4a⟩ := theta_constants_pos (nome a) hqa0 hqa1
  have h3b := (theta_constants_pos (nome b) hqb0 hqb1).2.1
  have hroot : Real.rpow (1-a) (1/4 : ℝ) =
      thetaFour (nome a)/thetaThree (nome a) := by
    change rp (1-a) (1/4) = _
    rw [entry1738c_fourth_root _ (sub_nonneg.mpr ha1.le),hca]
    unfold thetaComplement
    rw [← div_pow,Real.sqrt_sq (div_nonneg h4a.le h3a.le)]
  have hprod : thetaThree (nome a) * thetaFour (nome a) =
      thetaFour (nome a^2)^2 := by
    obtain ⟨h3,h4,_⟩ := theta_duplication (nome a) hqa0 hqa1
    have hquart := theta_quartic (nome a^2) (pow_pos hqa0 2)
      (pow_lt_one₀ hqa0.le hqa1 (by decide))
    apply entry1738c_equal_squares (mul_nonneg h3a.le h4a.le) (sq_nonneg _)
    calc
      (thetaThree (nome a) * thetaFour (nome a))^2 =
          (thetaThree (nome a^2)^2 + thetaTwo (nome a^2)^2) *
          (thetaThree (nome a^2)^2 - thetaTwo (nome a^2)^2) := by
        rw [mul_pow,h3,h4]
      _ = thetaThree (nome a^2)^4 - thetaTwo (nome a^2)^4 := by ring
      _ = (thetaFour (nome a^2)^2)^2 := by rw [hquart]; ring
  have hdup := (theta_duplication (nome a^2) (pow_pos hqa0 2)
    (pow_lt_one₀ hqa0.le hqa1 (by decide))).2.1
  rw [show (nome a^2)^2 = nome a^4 by ring, ← hnome] at hdup
  have hsum : thetaThree (nome a)*thetaFour (nome a) +
      thetaTwo (nome b)^2 = thetaThree (nome b)^2 := by
    rw [hprod]
    linarith only [hdup]
  have hm : K a / K b = thetaThree (nome a)^2 / thetaThree (nome b)^2 := by
    rw [hKa,hKb]
    field_simp [Real.pi_ne_zero,h3b.ne'] <;> ring
  change (K a / K b) * Real.rpow (1-a) (1/4 : ℝ) + Real.sqrt b = 1
  rw [hm,hroot,hkb]
  unfold thetaModulus
  calc
    _ = (thetaThree (nome a)*thetaFour (nome a) + thetaTwo (nome b)^2) /
        thetaThree (nome b)^2 := by
      field_simp [h3a.ne',h3b.ne'] <;> ring
    _ = 1 := by
      rw [hsum]
      exact div_self (pow_ne_zero 2 h3b.ne')
