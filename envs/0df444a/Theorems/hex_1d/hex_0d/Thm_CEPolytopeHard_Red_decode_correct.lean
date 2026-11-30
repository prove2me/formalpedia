-- Prove2me | Theorems.hex_1d.hex_0d.Thm_CEPolytopeHard_Red_decode_correct
-- name    : CEPolytopeHard.Red.decode_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:10.164575+00:00
-- url     : https://prove2.me/theorems/1d0d5459-c4c6-5e13-a508-f1f216380b3b
-- title:
--   Decoding a gcircuit assignment from a listed distribution
-- statement:
--   Let $C$ be a well-formed generalized circuit with fan-out two and $d$ nodes, and $\tau,\gamma$ rational.
--   1. The parser `parseGates` recovers the gate list of $C$ from its code.
--   2. For an assignment $v$ of length $d$, `checkQ` returns true exactly when $v\in[0,1]^d$ and at least $(1-\gamma)d$ gates are satisfied at tolerance $\tau$.
--   3. Let $L$ be a list of (weight, profile) pairs whose profiles consist of $n_0\ge1$ vectors of a common length $\dim$. If for some entry $e$ and layer $\ell$ with $(\ell+1)d\le\dim$ the candidate formed by coordinates $\ell d+i$ ($i<d$) of the first vector of entry $e$ passes `checkQ`, then the answer map `decodePair` applied to the code of $C$ and the code of $L$ returns an answer of the gcircuit problem at $(\tau,\gamma)$.
--
--   This is the decoding step of the reduction of Theorem 4.
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), p.18 ("extracting a fixed point takes time polynomial in the returned support encoding") and p.20

import Mathlib
import Definitions.hex_4b.hex_94.Def_CEPolytopeHard_Red
import Definitions.hex_7b.hex_f1.Def_CEPolytopeHard_encodeDist

set_option autoImplicit false

namespace CEPolytopeHard.Red

open CorrelatedAuctionComplexity.Main

/-- **Decoding a gcircuit assignment from a listed distribution** (Anagnostides–Daskalakis–Farina–
Golowich–Sandholm–Zhang, *The Complexity of Correlated Equilibria Beyond Normal-Form Games*,
arXiv:2605.17665, p.18: "extracting a fixed point takes time polynomial in the returned support
encoding", and p.20: "this satisfies every original gate at tolerance τ").
1. The circuit code is parsed back exactly: `parseGates` recovers the gates from `C.encode`.
2. `checkQ` decides the answer predicate of the gcircuit problem for an assignment of length `d`.
3. If the answer list `L` lists profiles of `n₀ ≥ 1` players with vectors of a common length
   `dim`, and the candidate read from entry `e`, layer `ℓ` (coordinates `ℓ·d + i` of player `0`,
   `(ℓ + 1)d ≤ dim`) passes `checkQ`, then `decodePair` returns an answer of the gcircuit problem. -/
theorem decode_correct (τ γ : ℚ) (n₀ : ℕ) (hn₀ : 1 ≤ n₀) (C : GCircuit) (hwf : C.WellFormed)
    (hfo : C.FanOutTwo) :
    parseGates ((unpack C.encode).getD []) = C.gates ∧
    (∀ v : List ℚ, v.length = C.d → (checkQ τ γ C.gates v = true ↔
      ((∀ x ∈ v, 0 ≤ x ∧ x ≤ 1) ∧ (1 - (γ : ℝ)) * (C.d : ℝ) ≤
        ({i : Fin C.d | GateSat (τ : ℝ) C (fun j => ((v.getD j.val 0 : ℚ) : ℝ)) i}.ncard : ℝ)))) ∧
    ∀ (L : List (ℚ × List (List ℚ))) (dim : ℕ),
      (∀ e ∈ L, e.2.length = n₀ ∧ ∀ i < n₀, (e.2.getD i []).length = dim) →
      ∀ e < L.length, ∀ ℓ : ℕ, (ℓ + 1) * C.d ≤ dim →
        checkQ τ γ C.gates ((List.range C.d).map fun i =>
          ((L.getD e (0, [])).2.getD 0 []).getD (ℓ * C.d + i) 0) = true →
        (gcircuitProblem (τ : ℝ) (γ : ℝ)).answer C.encode
          (decodePair τ γ n₀ (C.encode, encodeDist L)) := by sorry

end CEPolytopeHard.Red
