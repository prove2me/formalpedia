-- Prove2me | Theorems.hex_1e.hex_8e.Thm_DCPSim_proposition_B_1
-- name    : DCPSim.proposition_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:59.485788+00:00
-- url     : https://prove2.me/theorems/1e8e58b0-96b4-5e7a-ba40-755cb9b30aea
-- title:
--   Proposition B.1 — the cases (2a), (2b), (2c) are decided by the coefficients $(\tilde k,\tilde s,\tilde M)$ of the restricted derivative
-- statement:
--   Let $S=x_0\oplus V$ (with $x_0\in S$), $q$ a third-order phase polynomial, $e_a\in V$, $v^{(1)},\dots,v^{(r)}$ a basis of $V$, and suppose the restricted derivative $\tilde D(c)=\Delta_{e_a}q(x_0\oplus\bigoplus_ic_iv^{(i)})$ equals $\tilde k+2\sum_i\tilde s_ic_i+4\sum_{i<j}\tilde M_{ij}c_ic_j\pmod 8$ for all $c\in\mathbb F_2^r$, with $\tilde k\in\mathbb Z_8$, $\tilde s\in\mathbb Z_4^r$, $\tilde M$ symmetric over $\mathbb F_2$ with zero diagonal. Then
--   1. case 2a applies iff $\tilde k\in\{0,4\}$, $\tilde s_i\in\{0,2\}$ and $\tilde M=0$;
--   2. case 2b applies iff $\tilde k\in\{2,6\}$, $\tilde s_i\in\{0,2\}$ and $\operatorname{rank}\tilde M\le2$;
--   3. case 2c applies iff $\tilde k$ is odd, $\tilde s_i\in\{0,-\tilde k\}\pmod4$ for every $i$, and $\tilde M_{ij}=\tilde s_i\tilde s_j\pmod2$ for every $i<j$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - reading: k̃, s̃, M̃ as the unique coefficients of D̃ ((B.9)-(B.13)) → any k̃ ∈ Z_8, s̃ ∈ Z_4^r, M̃ symmetric zero-diagonal satisfying the expansion for every c; reason: by (B.11)-(B.13) the coefficients are determined by D̃, so the two readings agree
--   - reading: 'case 2a/2b/2c applies' (Theorem 1) → the conditions (2a), (2b), (2c) of Theorem 1 on S with m = e_a (Case2aRep, Case2bRep, Case2cRep); reason: the readings of 'affine on S' and '2g a phase polynomial' of Theorem 1
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition B.1, p. 28

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition B.1, p. 28. Let `S = x₀ ⊕ V` be a nonempty affine subspace,
`q` a third-order phase polynomial, `e_a ∈ V`, `v⁽¹⁾, …, v⁽ʳ⁾` a basis of `V`, and write the
restricted derivative `D̃(c) = Δ_{e_a}q(x₀ ⊕ ⊕ᵢ cᵢv⁽ⁱ⁾)` as
`D̃(c) = k̃ + 2∑ s̃ᵢcᵢ + 4∑_{i<j} M̃_{ij}cᵢcⱼ (mod 8)` ((B.9)–(B.10)) with `k̃ ∈ ℤ₈`, `s̃ᵢ ∈ ℤ₄`, `M̃`
symmetric over `𝔽₂` with zero diagonal. Then case 2a applies iff `k̃ ∈ {0,4}`, `s̃ᵢ ∈ {0,2}` and
`M̃ = 0`; case 2b applies iff `k̃ ∈ {2,6}`, `s̃ᵢ ∈ {0,2}` and `rank M̃ ≤ 2`; case 2c applies iff `k̃`
is odd, `s̃ᵢ ∈ {0, −k̃} (mod 4)` for every `i`, and `M̃_{ij} = s̃ᵢs̃ⱼ (mod 2)` for every `i < j`. -/
theorem proposition_B_1 {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n))
    (q : Bits n → ZMod 8) (hq : IsThirdOrderPP q) (a : Fin n) (he : eb a ∈ S.direction)
    (x₀ : Bits n) (hx₀ : x₀ ∈ S) {r : ℕ} (v : Fin r → Bits n)
    (hv : LinearIndependent (ZMod 2) v) (hspan : Submodule.span (ZMod 2) (Set.range v) = S.direction)
    (kt : ZMod 8) (st : Fin r → ZMod 4) (Mt : Matrix (Fin r) (Fin r) (ZMod 2)) (hMt : IsSymZD Mt)
    (hD : ∀ c : Fin r → ZMod 2, dderiv (eb a) q (x₀ + ∑ i, c i • v i) =
      kt + 2 * ∑ i, ((st i).val : ZMod 8) * bitCast (c i) +
        4 * ∑ i, ∑ j, (if i < j then ((Mt i j).val : ZMod 8) * bitCast (c i) * bitCast (c j)
          else 0)) :
    (Case2aRep S q (eb a) ↔
      (kt = 0 ∨ kt = 4) ∧ (∀ i, st i = 0 ∨ st i = 2) ∧ ∀ i j, Mt i j = 0) ∧
    (Case2bRep S q (eb a) ↔
      (kt = 2 ∨ kt = 6) ∧ (∀ i, st i = 0 ∨ st i = 2) ∧ Mt.rank ≤ 2) ∧
    (Case2cRep S q (eb a) ↔
      Odd kt.val ∧ (∀ i, st i = 0 ∨ st i = -((kt.val : ℕ) : ZMod 4)) ∧
        ∀ i j, i < j → Mt i j = (((st i).val * (st j).val : ℕ) : ZMod 2)) := by sorry

end DCPSim
