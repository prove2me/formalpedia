-- Prove2me | Theorems.hex_10.hex_ff.Thm_DCPSim_theorem_5
-- name    : DCPSim.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:06.877993+00:00
-- url     : https://prove2.me/theorems/10ffd729-8697-5924-bbe1-24498b0d1443
-- title:
--   Theorem 5 — a deterministic $X(m)$ check is case (2a); after any DCP error it is case (1), (2a) or (2b) with post-state $\propto E_s\Pi_{B_s}\psi$
-- statement:
--   Let $\psi$ be a 3PP state with $X(m)\psi=(-1)^{c_0}\psi$. Then measuring $X(m)$ on $\psi$ is compatible and of case (2a); for every DCP operator $E$, measuring $X(m)$ on $E\psi$ is compatible and of case (1), (2a) or (2b); and for every outcome $(-1)^s$ of nonzero probability, the (unnormalized) post-measurement vector $\tfrac12(I+(-1)^sX(m))E\psi$ equals $c\,E_s\Pi_{B_s}\psi$ for some $c\in\mathbb C$, a DCP operator $E_s$ and an affine $B_s\subseteq\operatorname{supp}\psi$ (6.2).
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - encoding: 'the resulting state is proportional to E_sΠ_{B_s}ψ' → Π_s Eψ = c • E_s Π_{B_s} ψ for some c ∈ ℂ, with Π_s Eψ ≠ 0; reason: normalizing a nonzero vector does not change its line
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem 5, p. 16

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP

namespace DCPSim

/-- arXiv:2610.06811v1, Theorem 5, p. 16 (deterministic measurements under noise). Let `ψ` be a
3PP state with `X(m)ψ = (−1)^{c₀}ψ`. Then measuring `X(m)` on `ψ` is a compatible case (2a);
for every DCP error `E`, measuring `X(m)` on `Eψ` is a compatible case (1), (2a) or (2b); and for
every outcome `(−1)^s` of nonzero probability the resulting state is proportional to
`E_s Π_{B_s} ψ` (6.2) with `E_s` DCP and `B_s ⊆ supp ψ` affine. -/
theorem theorem_5 {n : ℕ} (ψ : Bits n → ℂ) (h3 : Is3PP ψ) (m : Bits n) (c₀ : ZMod 2)
    (hdet : (Xs m).mulVec ψ = ((-1 : ℂ) ^ c₀.val) • ψ) :
    (MeasCompatible (Xs m) ψ ∧ XCase2a ψ m) ∧
    (∀ E : Mat n, IsDCP E →
      MeasCompatible (Xs m) (E.mulVec ψ) ∧
        (XCase1 (E.mulVec ψ) m ∨ XCase2a (E.mulVec ψ) m ∨ XCase2b (E.mulVec ψ) m)) ∧
    (∀ E : Mat n, IsDCP E → ∀ s : ZMod 2, (pauliProj (Xs m) s).mulVec (E.mulVec ψ) ≠ 0 →
      ∃ (Es : Mat n) (B : AffineSubspace (ZMod 2) (Bits n)) (c : ℂ), IsDCP Es ∧
        (B : Set (Bits n)) ⊆ supp ψ ∧
        (pauliProj (Xs m) s).mulVec (E.mulVec ψ) =
          c • Es.mulVec ((projSet (B : Set (Bits n))).mulVec ψ)) := by sorry

end DCPSim
