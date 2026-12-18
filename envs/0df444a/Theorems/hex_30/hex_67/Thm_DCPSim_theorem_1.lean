-- Prove2me | Theorems.hex_30.hex_67.Thm_DCPSim_theorem_1
-- name    : DCPSim.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:11.562957+00:00
-- url     : https://prove2.me/theorems/3067eea8-0465-51b7-911f-55102ba725e9
-- title:
--   Theorem 1 — classification of compatible $X_a$ measurements on a 3PP state, with probabilities and post-measurement states (corrected: $q'\to q'_\mu$ in cases (2b), (2c))
-- statement:
--   Let $S=x_0\oplus V$ be a nonempty affine subspace of $\mathbb F_2^n$, $q$ a third-order phase polynomial and $\psi=|S|^{-1/2}\sum_{x\in S}\omega_8^{q(x)}|x\rangle$. The measurement of $X_a$ is compatible with $\psi$ if and only if (1) $e_a\notin V$, or $e_a\in V$ and one of (2a), (2b), (2c) holds. For each outcome $\mu\in\{0,1\}$:
--
--   1. If $e_a\notin V$: $\Pr(\mu)=\tfrac12$ and the post-measurement state is, up to global phase, the 3PP state on $S\cup(S\oplus e_a)$ with a third-order phase polynomial $q'_\mu$, $q'_\mu(x)=q(x)$, $q'_\mu(x\oplus e_a)=q(x)+4\mu$ for $x\in S$.
--   2. (a) If $e_a\in V$ and $\Delta_{e_a}q=4f$ on $S$ with $f$ affine: $\Pr(\mu)=0$ if $f\ne\mu$ on $S$, $1$ if $f=\mu$ on $S$, $\tfrac12$ otherwise; if $\Pr(\mu)\ne0$ the post-measurement state is, up to global phase, the state on $S\cap\{f=\mu\}$ with phase $q$.
--      (b) If $e_a\in V$ and $\Delta_{e_a}q=2+4g$ on $S$ with $2g$ equal on $S$ to a third-order phase polynomial: $\Pr(\mu)=\tfrac12$, support $S$, phase $q'_\mu=q-2(-1)^\mu g$.
--      (c) If $e_a\in V$ and $\Delta_{e_a}q=(-1)^hd$ on $S$ with $h$ affine, $d\in\{1,3,5,7\}$: $\Pr(\mu)=\tfrac12(1+(-1)^\mu\cos(d\pi/4))$, support $S$, phase $q'_\mu=q+(4\mu-d)h$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - correction: cases (2b), (2c) write the updated phase as q′(x) → the phase polynomial q′_µ of outcome µ; reason: typo: the theorem's preamble introduces q′_µ depending on µ, and the formulas q − 2(−1)^µg, q + (4µ − d)h depend on µ (evidence: Theorem 1 preamble, PDF 6); no case is excluded
--   - reading: 'affine function f : S → F_2' (2a), 'h : S → F_2' (2c) → f, h affine maps F_2^n → F_2, conditions imposed on S; reason: every affine function on an affine subspace extends to F_2^n, so the classes coincide
--   - reading: 'g : S → F_2 such that 2g is a third-order phase polynomial' (2b) → g : F_2^n → F_2 and a third-order phase polynomial p with p = 2g on S; reason: 2g is only defined on S; Corollary A.1 makes 'phase polynomial on S' independent of the extension
--   - reading: 'phase polynomial q′_µ : S′_µ → Z_8', 'the post-measurement state is defined by S′_µ, q′_µ' → the normalized post-measurement vector equals e^{iθ}|S′_µ|^{−1/2}Σ_{x∈S′_µ}ω_8^{q′_µ(x)}|x⟩; in case (1) a third-order q′_µ with the stated values exists; reason: the state depends only on q′_µ restricted to S′_µ; uniqueness of those values is immediate
--   - reading: case (2a) 'the post-measurement state is defined by S′_µ = S ∩ {f = µ}' for every µ → asserted for outcomes with Pr(µ) ≠ 0; reason: an outcome of probability 0 has no post-measurement state (the set S′_µ is empty)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem 1, p. 6

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP

namespace DCPSim

open Classical in
/-- arXiv:2610.06811v1, Theorem 1, pp. 6–7. Let `|ψ⟩ = |S|^{-1/2} ∑_{x ∈ S} ω₈^{q(x)}|x⟩` with
`S = x₀ ⊕ V` a nonempty affine subspace and `q` a third-order phase polynomial, and measure `X_a`.
The measurement is compatible iff (1) `e_a ∉ V`, or `e_a ∈ V` and one of (2a), (2b), (2c) holds.
In each case, for each outcome `μ ∈ {0,1}`:
(1) `Pr(μ) = 1/2` and the post-measurement state is, up to global phase, the 3PP state on
`S ∪ (S ⊕ e_a)` with the third-order phase polynomial `q′_μ`, `q′_μ(x) = q(x)`,
`q′_μ(x ⊕ e_a) = q(x) + 4μ` for `x ∈ S`;
(2a) if `Δ_{e_a}q = 4f` on `S` with `f` affine: `Pr(μ) = 0` if `f ≠ μ` on `S`, `1` if `f = μ` on
`S`, `1/2` otherwise, and for `Pr(μ) ≠ 0` the post-measurement state is the 3PP state on
`S ∩ {f = μ}` with phase `q`;
(2b) if `Δ_{e_a}q = 2 + 4g` on `S` with `2g` a third-order phase polynomial on `S`:
`Pr(μ) = 1/2`, support `S`, phase `q − 2(−1)^μ g`;
(2c) if `Δ_{e_a}q = (−1)^h d` on `S` with `h` affine and `d ∈ {1,3,5,7}`:
`Pr(μ) = (1 + (−1)^μ cos(dπ/4))/2`, support `S`, phase `q + (4μ − d)h`. -/
theorem theorem_1 {n : ℕ} (S : AffineSubspace (ZMod 2) (Bits n))
    (hS : (S : Set (Bits n)).Nonempty) (q : Bits n → ZMod 8) (hq : IsThirdOrderPP q) (a : Fin n) :
    (MeasCompatible (Xq a) (ppVec (S : Set (Bits n)) q) ↔
      (eb a ∉ S.direction ∨
        (eb a ∈ S.direction ∧ (Case2aRep S q (eb a) ∨ Case2bRep S q (eb a) ∨
          Case2cRep S q (eb a))))) ∧
    (eb a ∉ S.direction → ∀ μ : ZMod 2,
      measProb (Xq a) μ (ppVec (S : Set (Bits n)) q) = 1 / 2 ∧
      ∃ q' : Bits n → ZMod 8, IsThirdOrderPP q' ∧
        (∀ x ∈ S, q' x = q x ∧ q' (x + eb a) = q x + 4 * bitCast μ) ∧
        ∃ θ : ℝ, postState (Xq a) μ (ppVec (S : Set (Bits n)) q) =
          Complex.exp (θ * Complex.I) • ppVec {x | x ∈ S ∨ x + eb a ∈ S} q') ∧
    (eb a ∈ S.direction → ∀ f : Bits n → ZMod 2, IsAffineF2 f →
      (∀ x ∈ S, dderiv (eb a) q x = 4 * bitCast (f x)) → ∀ μ : ZMod 2,
      measProb (Xq a) μ (ppVec (S : Set (Bits n)) q) =
          (if ∀ x ∈ S, f x ≠ μ then 0 else if ∀ x ∈ S, f x = μ then 1 else 1 / 2) ∧
        (measProb (Xq a) μ (ppVec (S : Set (Bits n)) q) ≠ 0 →
          ∃ θ : ℝ, postState (Xq a) μ (ppVec (S : Set (Bits n)) q) =
            Complex.exp (θ * Complex.I) • ppVec {x | x ∈ S ∧ f x = μ} q)) ∧
    (eb a ∈ S.direction → ∀ g : Bits n → ZMod 2,
      (∃ p : Bits n → ZMod 8, IsThirdOrderPP p ∧ ∀ x ∈ S, p x = 2 * bitCast (g x)) →
      (∀ x ∈ S, dderiv (eb a) q x = 2 + 4 * bitCast (g x)) → ∀ μ : ZMod 2,
      measProb (Xq a) μ (ppVec (S : Set (Bits n)) q) = 1 / 2 ∧
        ∃ θ : ℝ, postState (Xq a) μ (ppVec (S : Set (Bits n)) q) =
          Complex.exp (θ * Complex.I) •
            ppVec (S : Set (Bits n)) (fun x => q x - 2 * (-1 : ZMod 8) ^ μ.val * bitCast (g x))) ∧
    (eb a ∈ S.direction → ∀ (h : Bits n → ZMod 2) (d : ZMod 8), IsAffineF2 h →
      (d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) →
      (∀ x ∈ S, dderiv (eb a) q x = (-1 : ZMod 8) ^ (h x).val * d) → ∀ μ : ZMod 2,
      measProb (Xq a) μ (ppVec (S : Set (Bits n)) q) =
          (1 + (-1 : ℝ) ^ μ.val * Real.cos (d.val * Real.pi / 4)) / 2 ∧
        ∃ θ : ℝ, postState (Xq a) μ (ppVec (S : Set (Bits n)) q) =
          Complex.exp (θ * Complex.I) •
            ppVec (S : Set (Bits n)) (fun x => q x + (4 * bitCast μ - d) * bitCast (h x))) := by sorry

end DCPSim
