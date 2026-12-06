-- Prove2me | solution 1 for ssc_csp_subexponential
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:54.66992+00:00
-- url     : https://prove2.me/submissions/9ea7aa9d-3e59-4e51-ba91-dd71c318d194

import Theorems.hex_46.hex_c1.Thm_ssc_csp_decision_time
import Theorems.hex_f4.hex_d4.Thm_ssc_csp_absorbs_polynomial
import Mathlib.Tactic.Ring


theorem solution (A h : ℕ) (tensor : Ssc.TensorSolver A) :
    ∃ (q : ℕ) (M : Ssc.Machine q) (C P : ℕ), 0 < C ∧
      ∀ (n p e : ℕ) (I : Ssc.IncidenceCsp n p e), 16 ≤ n → e+1 ≤ A*n → n+p ≤ A*n →
        (∀ v, (Ssc.leftEdges (Ssc.incidenceNetwork I) v).length ≤ 4) →
        (∀ j, (Ssc.rightEdges (Ssc.incidenceNetwork I) j).length ≤ ⌈(n:ℝ)^(9/10:ℝ)⌉₊) →
        let input := Ssc.encodeCsp I
        n+input.length+e+6 ≤ (n+2)^h →
        ∃ t : ℕ, Ssc.HaltsUsing M input
          (fun bits => (bits = [true] ∧ Ssc.CspSat I) ∨ (bits = [false] ∧ ¬ Ssc.CspSat I))
          t ((n+2)^P) ∧ (t:ℝ) ≤ (2:ℝ)^((C:ℝ)*Ssc.cspExponent n) := by
  obtain ⟨q, M, c, d, hc, solve⟩ := ssc_csp_decision_time A tensor
  let P := h*(d+1)+1
  refine ⟨q, M, c+32*P, P, by omega, ?_⟩
  intro n p e I hn he hp hl hr
  dsimp only
  intro henc
  obtain ⟨t, run, estimate⟩ := solve n p e I hn he hp hl hr
  let B := n+2
  let L := n+(Ssc.encodeCsp I).length+2
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hL : L ≤ B^h := by dsimp [L, B]; omega
  have heB : e+6 ≤ B^h := by dsimp [B]; omega
  have hL' : L^d ≤ B^(h*(d+1)) := by
    calc
      _ ≤ (B^h)^d := Nat.pow_le_pow_left hL d
      _ = B^(h*d) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_succ d))
  have he' : e+6 ≤ B^(h*(d+1)) :=
    heB.trans (Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_succ]; omega))
  have poly : L^d+(e+6) ≤ B^P := by
    calc
      _ ≤ B^(h*(d+1)) + B^(h*(d+1)) := Nat.add_le_add hL' he'
      _ = B^(h*(d+1))*2 := by omega
      _ ≤ _ := by rw [show B^P = B^(h*(d+1))*B from pow_succ _ _]; exact Nat.mul_le_mul_left _ hB
  have E0 : 0 ≤ Ssc.cspExponent n := by unfold Ssc.cspExponent; positivity
  let scale := (2:ℝ)^((c:ℝ)*Ssc.cspExponent n)
  have sc1 : 1 ≤ scale := Real.one_le_rpow (by norm_num) (mul_nonneg (by positivity) E0)
  have weight : (t:ℝ) ≤ scale*(L:ℝ)^d + (e:ℝ)+6 := estimate
  refine ⟨t, ?_, ?_⟩
  · obtain ⟨last, pos, lo, hi, bits, path, stop, out, ans, low, high, width, visits⟩ := run
    change (hi-lo+1).toNat ≤ L^d+e+2 at width
    exact ⟨last, pos, lo, hi, bits, path, stop, out, ans, low, high, by change _ ≤ B^P; omega, visits⟩
  · have shrunk : (B:ℝ)^P ≤ (2:ℝ)^((32*(P:ℝ))*Ssc.cspExponent n) :=
      ssc_csp_absorbs_polynomial n P (by omega)
    calc
      _ ≤ scale * ((L^d + (e+6) : ℕ) : ℝ) := by
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr sc1) (show 0 ≤ (e:ℝ)+6 by positivity)]
      _ ≤ scale * (B:ℝ)^P := mul_le_mul_of_nonneg_left (by exact_mod_cast poly) (by linarith)
      _ ≤ scale * (2:ℝ)^((32*(P:ℝ))*Ssc.cspExponent n) :=
        mul_le_mul_of_nonneg_left shrunk (by linarith)
      _ = _ := by
        dsimp [scale]
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        push_cast
        ring
