-- Prove2me | Theorems.hex_01.hex_66.Thm_QuantumLTF_Membership_Supplement_qht_amplification_integral_bound
-- name    : QuantumLTF.Membership.Supplement.qht_amplification_integral_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T18:52:25.803291+00:00
-- url     : https://prove2.me/theorems/016643da-25a8-51dd-9d7c-844725e0d6e0
-- title:
--   Geometric accuracy of a bounded real amplification polynomial
-- statement:
--   Normalize the real antiderivative of $(1-t^2)^m$ that vanishes at zero by its value at one. On $[b,1]$ for every positive $b$, its value lies between zero and one and approaches one geometrically in $m$, with ratio $(1-b^2)/(1-b^2/4)$. A real nonnegative amplitude bound preserves relative phases when different Hermite degrees are prepared coherently.
-- source:
--   Phase-sensitive fixed-point amplification for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
open MeasureTheory

theorem QuantumLTF.Membership.Supplement.qht_amplification_integral_bound
    (m : ℕ) {b x : ℝ} (hb : 0 < b) (hbx : b ≤ x) (hx : x ≤ 1) :
    let A : ℝ := ∫ t in (0:ℝ)..1, (1-t^2)^m
    0 < A ∧
      0 ≤ (∫ t in (0:ℝ)..x, (1-t^2)^m) / A ∧
      (∫ t in (0:ℝ)..x, (1-t^2)^m) / A ≤ 1 ∧
      1 - (∫ t in (0:ℝ)..x, (1-t^2)^m) / A ≤
        (2/b)*((1-b^2)/(1-b^2/4))^m := by sorry
