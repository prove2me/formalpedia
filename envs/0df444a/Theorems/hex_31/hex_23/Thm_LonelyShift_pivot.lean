-- Prove2me | Theorems.hex_31.hex_23.Thm_LonelyShift_pivot
-- name    : LonelyShift.pivot
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:28:55.323766+00:00
-- url     : https://prove2.me/theorems/3123128e-41aa-57b9-b178-82e728f0907b
-- title:
--   A sufficient condition with any speed as pivot
-- statement:
--   Let $k < q \le 2k$ ($q$ need not be prime), $a \ge 0$, $u \ge 1$, and $r_v = va \bmod q$. If every $r_v$ is nonzero, every $v$ with $r_v = 1$ has $v \ge u$, and $(q-k)v + qu \le (q - r_v)ku$ for all $v \in S$, then some time is lonely.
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

theorem LonelyShift.pivot {k q a u : ℕ} {S : Finset ℕ} (hk : 0 < k) (hlo : k < q) (hu : q ≤ 2*k) (pos : 0 < u)
    (nonzero : ∀ v ∈ S, 0 < v*a%q)
    (first : ∀ v ∈ S, v*a%q = 1 → u ≤ v)
    (budget : ∀ v ∈ S, (q-k)*v + q*u ≤ (q-v*a%q)*k*u) : LonelyShift.Lonely k S := by sorry
