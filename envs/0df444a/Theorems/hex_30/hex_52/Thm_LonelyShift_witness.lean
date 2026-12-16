-- Prove2me | Theorems.hex_30.hex_52.Thm_LonelyShift_witness
-- name    : LonelyShift.witness
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:28:58.001576+00:00
-- url     : https://prove2.me/theorems/30520500-1f97-5171-9877-5c003866c161
-- title:
--   A rational time certifies loneliness
-- statement:
--   Let $S$ be a finite set of positive integer speeds, $k \ge 1$, and $q, M \ge 1$, $a, b \ge 0$ with $akM + b > 0$. Write $r_v = va \bmod q$. If $qM \le r_v kM + bv$ and $r_v kM + bv + qM \le qkM$ for every $v \in S$, then the time $t = (akM + b)/(qkM)$ has $\|vt\| \ge 1/k$ for all $v \in S$. Here `Lonely k S` means some $t > 0$ has $|vt - z| \ge 1/k$ for all $v \in S$ and integers $z$.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *Moving off a rational grid* (2026). These are conditional criteria for the integer-speed Lonely Runner problem: they say what a counterexample must look like at a prime modulus $q$ with $k < q \le 2k$ ($k$ runners counting the stationary one). They do not prove a new case of the conjecture, which is known up to 13 runners (Rosenfeld 2025; Trakulthongchai 2025; Sungkawichai and Trakulthongchai 2026). For related modular methods see J. Barajas and O. Serra, *The Lonely Runner with Seven Runners* (2008). Priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), Moving off a rational grid: a perturbation criterion for the Lonely Runner problem, 2026

import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_f8.hex_2e.Def_LonelyShift

theorem LonelyShift.witness {k q a M b : ℕ} {S : Finset ℕ} (hk : 0 < k) (hq : 0 < q) (hm : 0 < M)
    (hn : 0 < a*k*M+b)
    (bounds : ∀ v ∈ S, q*M ≤ (v*a%q)*k*M+b*v ∧
      (v*a%q)*k*M+b*v+q*M ≤ q*k*M) : LonelyShift.Lonely k S := by sorry
