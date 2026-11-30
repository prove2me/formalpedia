-- Prove2me | solution 1 for CityLWE.searchHard_implies_decisionHard
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T23:11:25.536323+00:00
-- url     : https://prove2.me/submissions/edab51d8-c8e3-44b3-916c-9614309a5c5c

import Definitions.hex_aa.hex_3e.Def_CityLWE_DecisionExperiment
import Theorems.hex_59.hex_a5.Thm_CityLWE_recovery_bound
import Theorems.hex_1d.hex_98.Thm_CityLWE_recovery_machine
open QAlgorithms.Complexity PPSLattice CityLWE

theorem solution (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (χ : (n : ℕ) → PMF (ZMod (q n))) :
    SearchHard id q χ → DecisionHard id q χ := by
  intro hS m hm D hD
  refine ⟨fun t => abs_nonneg _, fun c hc => ?_⟩
  by_contra hneg
  push_neg at hneg
  set a : ℕ := ⌈c⌉₊ with ha
  obtain ⟨T, Lb, Qs, Ptot, hTm, hpar, S, hSv, hSeq⟩ :=
    recovery_machine q hq_time hq_prime hq_poly m hm D hD a
  obtain ⟨T0, hT0⟩ := (hS (fun t => T t * m t) hTm S hSv).2 ((a : ℝ) + 1) (by positivity)
  obtain ⟨t, ht, hadv⟩ := hneg (max T0 5)
  have ht5 : 5 ≤ t := le_trans (le_max_right _ _) ht
  have htT0 : T0 ≤ t := le_trans (le_max_left _ _) ht
  have htr : (5 : ℝ) ≤ t := by exact_mod_cast ht5
  have htpos : (0 : ℝ) < t := by linarith
  obtain ⟨hQs, hLb, hTT, hPP⟩ := hpar t
  have hWpos : (0 : ℝ) < (t : ℝ) ^ a := by positivity
  -- the advantage is at least `t^{-a}`
  have hca : (t : ℝ) ^ (-(a : ℝ)) ≤ (t : ℝ) ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.le_ceil c])
  have hadv' : 1 / ((t ^ a : ℕ) : ℝ) ≤ decisionAdvantage (q t) t (m t) t (χ t) D := by
    have : (t : ℝ) ^ (-(a : ℝ)) = 1 / ((t ^ a : ℕ) : ℝ) := by
      rw [Real.rpow_neg htpos.le, Real.rpow_natCast]; push_cast; ring
    simp only [id] at hadv
    linarith
  have hW1 : 1 ≤ t ^ a := Nat.one_le_pow _ _ (by omega)
  have hb := recovery_bound (q t) t (m t) (T t) (Lb t) (Qs t) (t ^ a) (Ptot t) (hq_prime t) hQs
    hW1 hLb hTT (χ t) D hPP hadv'
  rw [← hSeq t (χ t)] at hb
  have hup := hT0 t htT0
  simp only [id] at hup
  have hpow : (t : ℝ) ^ (-((a : ℝ) + 1)) = 1 / ((t : ℝ) ^ a * t) := by
    rw [Real.rpow_neg htpos.le, show (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_succ]; ring
  rw [hpow] at hup
  push_cast at hb
  have h1 : 1 / (4 * (t : ℝ) ^ a) ≤ 1 / ((t : ℝ) ^ a * t) := le_trans hb hup
  have h2 : 1 / ((t : ℝ) ^ a * t) < 1 / (4 * (t : ℝ) ^ a) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  linarith
