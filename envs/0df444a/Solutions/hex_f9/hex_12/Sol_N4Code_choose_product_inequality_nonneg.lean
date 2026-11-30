-- Prove2me | solution 1 for N4Code.choose_product_inequality_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:01.027803+00:00
-- url     : https://prove2.me/submissions/6e12ea07-367d-4264-af85-276efc4ff4e8

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_75.hex_da.Thm_N4Code_cast_half_sub
import Theorems.hex_e0.hex_6a.Thm_N4Code_choose_product_inequality_core

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n1 n2 : ℕ) (v1 v2 : ℚ) (a b c d : ℕ)
    (hlt : n1 > n2) (_hpos : 0 < n2) (hpar : Even n1 ↔ Even n2)
    (hbound : (n2 : ℚ) / 2 ≥ |v1|) (hord : |v1| > |v2|)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (ha : (n1 : ℚ) / 2 + v1 = a) (hb : (n2 : ℚ) / 2 + v2 = b)
    (hc : (n1 : ℚ) / 2 + v2 = c) (hd : (n2 : ℚ) / 2 + v1 = d) :
    Nat.choose n1 a * Nat.choose n2 b > Nat.choose n1 c * Nat.choose n2 d := by
  have hv1' : v1 = |v1| := (abs_of_nonneg hv1).symm
  have hv2' : v2 = |v2| := (abs_of_nonneg hv2).symm
  have hac : a > c := by
    have hpos' : 0 < (a : ℚ) - c := by
      rw [show (a : ℚ) - c = v1 - v2 by nlinarith [ha, hc]]
      nlinarith [hord, hv1', hv2']
    have hltq : (c : ℚ) < a := by nlinarith [hpos']
    exact_mod_cast hltq
  have hbd : d = b + (a - c) := by
    have hdiff : (d : ℚ) - b = (a : ℚ) - c := by
      rw [show (d : ℚ) - b = v1 - v2 by nlinarith [hb, hd]]
      rw [show (a : ℚ) - c = v1 - v2 by nlinarith [ha, hc]]
    have hge : b ≤ d := by
      have : (b : ℚ) ≤ d := by nlinarith [hdiff, hac]
      exact_mod_cast this
    have hdiff' : ((d - b : ℕ) : ℚ) = ((a - c : ℕ) : ℚ) := by
      rw [Nat.cast_sub hge, Nat.cast_sub (le_of_lt hac)]
      exact hdiff
    have hsub : d - b = a - c := by exact_mod_cast hdiff'
    omega
  have hcb : c = b + (n1 - n2) / 2 := by
    have hc1 : (c : ℚ) - b = ((n1 : ℚ) - n2) / 2 := by nlinarith [hb, hc]
    have hc2 : (c : ℚ) - b = (((n1 - n2) / 2 : ℕ) : ℚ) := by
      rw [cast_half_sub n1 n2 (le_of_lt hlt) hpar]
      exact hc1
    have hge : b ≤ c := by
      have : (b : ℚ) ≤ c := by nlinarith [hc1, hlt]
      exact_mod_cast this
    have hc3 : ((c - b : ℕ) : ℚ) = (((n1 - n2) / 2 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hge]
      exact hc2
    have hsub : c - b = (n1 - n2) / 2 := by exact_mod_cast hc3
    omega
  have hv1le : v1 ≤ (n2 : ℚ) / 2 := by
    have h1 := abs_le.mp hbound
    exact h1.2  -- hmm: h1.2 : v1 ≤ n2/2? abs_le.mp : |v1| ≤ b → -b ≤ v1 ∧ v1 ≤ b
  have hv2le : v2 ≤ (n2 : ℚ) / 2 := by
    have h1 := abs_le.mp hbound
    have h1' : |v1| ≤ (n2 : ℚ) / 2 := by
      rw [← hv1']
      exact h1.2
    have h2 : |v2| ≤ (n2 : ℚ) / 2 := le_trans (le_of_lt hord) h1'
    have h3 := abs_le.mp h2
    exact h3.2
  have ha1 : a ≤ n1 := by
    have hle : (a : ℚ) ≤ n1 := by
      have hn : (n2 : ℚ) < n1 := by exact_mod_cast hlt
      have hmid : (n1 : ℚ) / 2 + (n2 : ℚ) / 2 < n1 := by nlinarith
      nlinarith [ha, hv1le, hmid]
    exact_mod_cast hle
  have hc1 : c ≤ n1 := by
    have hle : (c : ℚ) ≤ n1 := by
      have hn : (n2 : ℚ) < n1 := by exact_mod_cast hlt
      have hmid : (n1 : ℚ) / 2 + (n2 : ℚ) / 2 < n1 := by nlinarith
      nlinarith [hc, hv2le, hmid]
    exact_mod_cast hle
  have hb2 : b ≤ n2 := by
    have hle : (b : ℚ) ≤ n2 := by
      have : (n2 : ℚ) / 2 + (n2 : ℚ) / 2 = n2 := by ring
      nlinarith [hb, hv2le, this]
    exact_mod_cast hle
  have hd2 : d ≤ n2 := by
    have hle : (d : ℚ) ≤ n2 := by
      have : (n2 : ℚ) / 2 + (n2 : ℚ) / 2 = n2 := by ring
      nlinarith [hd, hv1le, this]
    exact_mod_cast hle
  have hbq : (n2 : ℚ) / 2 ≤ b := by
    have : 0 ≤ v2 := hv2
    nlinarith [hb]
  exact choose_product_inequality_core n1 n2 a b c d hpar hlt hac hbd hcb ha1 hc1 hb2 hd2 hbq
end N4Code
