-- Prove2me | Theorems.hex_2e.hex_c5.Thm_CityPuzzle_puzzle_ots
-- name    : CityPuzzle.puzzle_ots
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T21:00:28.044888+00:00
-- url     : https://prove2.me/theorems/2ec593f2-27a5-58da-89bc-dff8209b18b9
-- title:
--   One-way puzzles imply one-time signatures (Lamport)
-- statement:
--   Let $P$ be a one-way puzzle: a sampler distribution on puzzle/key pairs $(s,k)$ and a verification probability $\mathrm{Ver}(k,s)\in[0,1]$. The one-bit Lamport scheme from $P$ samples two independent pairs $(s_0,k_0),(s_1,k_1)$. Its verification key is $(s_0,s_1)$, the signature of $b$ is $k_b$, and a signature $\sigma$ on $b$ is accepted with probability $\mathrm{Ver}(\sigma,s_b)$. A one-time forger sees the verification key, asks for a signature on one bit $b$ of its choice (keeping internal memory), and outputs a signature on $1-b$.
--
--   For every forger $F$, the fixed inverter $\mathrm{lamportInv}(P,F)$ works as follows on a challenge $s$. It picks $\beta$ uniformly, samples its own pair $(\tilde s,\tilde k)$, puts $\tilde s$ in slot $\beta$ and $s$ in slot $1-\beta$, and runs $F$. If $F$ asks for $\beta$, it answers $\tilde k$ and outputs $F$'s forgery; otherwise it outputs a default key. This inverter is a valid algorithm (a stochastic kernel), and
--   $$\mathrm{Adv}^{\mathrm{ots}}(F)\le 2\,\mathrm{Adv}^{\mathrm{puz}}_P(\mathrm{lamportInv}(P,F)).$$
--   Security is standard (not strong) one-time unforgeability.
-- source:
--   Chung–Goldin–Gray, On Central Primitives for Quantum Cryptography with Classical Communication, CRYPTO 2024 (Theorem 15)

import Mathlib
import Definitions.hex_a8.hex_ab.Def_CityPuzzle

namespace CityPuzzle

open scoped BigOperators

/-- **One-way puzzles ⇒ one-time signatures** (Chung–Goldin–Gray, CRYPTO 2024, Theorem 15,
Lamport construction). For a valid puzzle `P` and every valid one-time forger `F` against the
one-bit Lamport scheme built from `P`, the fixed reduction `lamportInv P F` is an inverter
(a kernel) and `lamportAdv P F ≤ 2 · puzAdv P (lamportInv P F)`.
Security is standard (not strong) one-time unforgeability for one-bit messages. -/
theorem puzzle_ots {S K : Type} [Fintype S] [Fintype K] [DecidableEq K] [Inhabited K]
    (P : Puzzle S K) (hP : P.IsValid) (F : LForger S K) (hF : F.IsValid) :
    IsKernel (lamportInv P F) ∧ lamportAdv P F ≤ 2 * puzAdv P (lamportInv P F) := by
  sorry

end CityPuzzle
