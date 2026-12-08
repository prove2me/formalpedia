-- Prove2me | Theorems.hex_15.hex_bd.Thm_FBConverseQC_proposition_6
-- name    : FBConverseQC.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:53.690216+00:00
-- url     : https://prove2.me/theorems/15bd9270-78e3-5650-8356-4a465917f226
-- title:
--   Proposition 6: $\beta^\Omega_\epsilon$ as an infimum over the test set $\mathbf T^\Omega(A{:}B)$; at $\mathbf{ALL}$ every POVM element is a test
-- statement:
--   (a) For every class $\Omega$, $\epsilon\in[0,1]$ and states $\tau^{(0)},\tau^{(1)}$ of $AB$:
--   $$\beta^\Omega_\epsilon(\tau^{(0)}\|\tau^{(1)})=\inf\{\mathrm{Tr}\,\tau^{(1)}T:\ T\in\mathbf T^\Omega(A{:}B),\ \mathrm{Tr}\,\tau^{(0)}T\ge1-\epsilon\}$$
--   (31)-(33). (b) $\mathbf T^{\mathbf{ALL}}(A{:}B)$ is the set of all POVM elements $0\le T\le1$, and (c) consequently $\beta^{\mathbf{ALL}}_\epsilon$ of Definition 3 equals $\beta^{\mathbf{ALL}}_\epsilon$ of Definition 2.
--
--   Differences from the source:
--   - reading: Proposition 6 (31)-(33) together with the sentence of p. 3 "With no restriction on the measurement operation (i.e. for class ALL), T_Q can be any valid POVM element" → clauses (b) T^ALL(A:B) = {0 ≤ T ≤ 1} and (c) Definition 3 at ALL = Definition 2 added to (a); reason: the sentence is what justifies Definition 2 as the ALL case; it lets one class-generic definition serve Theorems 18, 19 and 22
--   - reading: Definition 3 "For Ω ≠ ALL" → Definition 3 applied to every class, ALL included; reason: clause (c) shows the two definitions agree at ALL, so nothing changes
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Proposition 6, p. 4

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Proposition 6, p. 4, Eqs. (31)-(33): `β^Ω_ϵ(τ(0)‖τ(1)) = inf Tr τ(1) T`
over tests `T ∈ T^Ω(A:B)` with `Tr τ(0) T ≥ 1 − ϵ`; together with the statement of p. 3 that for
class `ALL` the test can be any POVM element, so that Definitions 2 and 3 agree at `ALL`. -/
theorem proposition_6 {x y : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y] :
    (∀ (Ω : OpClass) (ϵ : ℝ), 0 ≤ ϵ → ϵ ≤ 1 → ∀ τ0 τ1 : Matrix (x × y) (x × y) ℂ,
        IsState τ0 → IsState τ1 →
        betaOmega Ω ϵ τ0 τ1 = ⨅ T ∈ testSet Ω x y, ⨅ (_ : 1 - ϵ ≤ (τ0 * T).trace.re),
          (((τ1 * T).trace.re : ℝ) : EReal)) ∧
    testSet classALL x y = {T | IsTest T} ∧
    (∀ ϵ : ℝ, 0 ≤ ϵ → ϵ ≤ 1 → ∀ τ0 τ1 : Matrix (x × y) (x × y) ℂ, IsState τ0 → IsState τ1 →
        betaOmega classALL ϵ τ0 τ1 = ((betaALL ϵ τ0 τ1 : ℝ) : EReal)) := by sorry

end FBConverseQC
