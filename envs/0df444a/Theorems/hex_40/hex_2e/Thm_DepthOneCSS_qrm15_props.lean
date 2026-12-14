-- Prove2me | Theorems.hex_40.hex_2e.Thm_DepthOneCSS_qrm15_props
-- name    : DepthOneCSS.qrm15_props
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:44.75784+00:00
-- url     : https://prove2.me/theorems/402edd72-2581-5cb7-b734-4957b602119f
-- title:
--   15-qubit seed properties — $(d_X,d_Z)=(7,3)$, weight-8 X stabilizers, $\mathrm{wt}(a)\equiv7\lambda$ (mod 8), transversal $T$ acts as $\bar T^\dagger$
-- statement:
--   For the 15-qubit quantum Reed–Muller seed (qubits = nonzero vectors of $\mathbb F_2^4$, $S_X$ spanned by $c_\mu=\{i:\mu\cdot i=1\}$, $S_Z=(S_X+\langle\mathbf 1\rangle)^\perp$): it is a valid code with $k=1$; $Z(z)$ commutes with the X stabilizers iff the labels in $z$ sum to zero, and is a stabilizer iff moreover $|z|$ is even; $d_Z=3$ and every weight-three Z logical is a line; the nontrivial X logicals are $\mathbf 1+S_X$, i.e. $\mathbf 1$ (weight 15) and the complements of the $c_\mu$, $\mu\ne0$ (weight 7), so $d_X=7$; every nonzero $g\in S_X$ has weight 8; every basis string $a$ of $|\bar\lambda\rangle$ ($a\in\lambda\mathbf 1+S_X$) has $\mathrm{wt}(a)\equiv7\lambda\pmod 8$; and transversal $T$ multiplies $|\bar\lambda\rangle$ by $e^{-i\pi\lambda/4}$, acting as $\bar T^\dagger$.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: the logical basis |λ̄⟩ (basis strings in S_X for λ = 0, in S_Z^⊥ ∖ S_X for λ = 1) → logicalState qrm15 (fun _ => 1) λ, the coset λ·1 + S_X; reason: S_Z^⊥ ∖ S_X = 1 + S_X (this item)
-- source:
--   arXiv:2610.06730v1, 15-qubit seed properties (Appendix B 1, PDF 19), p. 19

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- 15-qubit seed properties (Appendix B 1, p. 19). `Z(z)` commutes with the seed X stabilizers
exactly when the labels in `z` sum to zero in `𝔽₂⁴`, and is a stabilizer exactly when in addition
`|z|` is even; the minimum Z logical is a line (weight three). The nontrivial X coset consists of
`1` and the complements of the sets `c_μ` (`μ ≠ 0`), of weights 15 and 7, so
`(d_X, d_Z) = (7, 3)`. Every nonzero `g ∈ S_X` has weight eight. The basis strings `a` of `|λ̄⟩`
(logical X support `1`) satisfy `wt(a) ≡ 7λ (mod 8)`, so transversal `T` acts as `T̄†`. -/
theorem qrm15_props :
    qrm15.IsValid ∧ qrm15.numLogical = 1 ∧
    (∀ z : BVec (Fin 15), z ∈ perp qrm15.SX ↔ ∑ i, z i • rmLabel i = 0) ∧
    (∀ z : BVec (Fin 15), z ∈ qrm15.SZ ↔ (∑ i, z i • rmLabel i = 0 ∧ Even (wt z))) ∧
    qrm15.dZ = 3 ∧ (∀ z ∈ qrm15.LZ, wt z = 3 → IsRMLine (supp z)) ∧
    qrm15.LX = {v | ∃ g ∈ qrm15.SX, v = allOnes15 + g} ∧
    (∀ μ : Fin 4 → ZMod 2, μ ≠ 0 → wt (allOnes15 + cMu μ) = 7) ∧ wt allOnes15 = 15 ∧
    qrm15.dX = 7 ∧
    (∀ g ∈ qrm15.SX, g ≠ 0 → wt g = 8) ∧
    (∀ (lam : ZMod 2) (a : BVec (Fin 15)), a - lam • allOnes15 ∈ qrm15.SX →
      (wt a : ZMod 8) = 7 * lam.val) ∧
    ∀ lam : BVec (Fin 1),
      transversalT15 *ᵥ logicalState qrm15 (fun _ => allOnes15) lam =
        Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I * ((lam 0).val : ℂ)) •
          logicalState qrm15 (fun _ => allOnes15) lam := by sorry

end DepthOneCSS
