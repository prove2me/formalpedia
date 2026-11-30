-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respecting_whp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:14:42.9313+00:00
-- url     : https://prove2.me/submissions/44495bc4-6698-4c5f-819a-364e19f94b46

import Mathlib
import Theorems.hex_cf.hex_a9.Thm_DirectedGlobalMincut_Sampling_amplified_one_respecting

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ)
    (k : ℕ) (hk : 1 ≤ k) (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hLk : L ≤ k) (c : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, (w e : ℝ) < 4 / 3 * L →
        ∑ x : Fin (c * Nat.clog 2 n) → Finset (Fin m), (∏ i, (μ (x i)).toReal) *
          (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤ 1 / (n : ℝ) ^ c := by
  have ht : 16 * n ≤ 2 ^ Nat.clog 2 (16 * n) := Nat.le_pow_clog (by norm_num) _
  obtain ⟨μ, hμ, hb⟩ := amplified_one_respecting G r w k hk hcut L hL0 hLk
    (Nat.clog 2 (16 * n)) ht (c * Nat.clog 2 n)
  refine ⟨μ, hμ, fun S hS hw => (hb S hS hw).trans ?_⟩
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact r.elim0)
  have hpow : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by norm_num) n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  rw [mul_comm c, pow_mul]
  exact pow_le_pow_left₀ hn0.le hpow c
