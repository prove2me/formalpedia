-- Prove2me | Theorems.hex_44.hex_69.Thm_OneHalfDeFinetti_theorem_II_2_prime
-- name    : OneHalfDeFinetti.theorem_II_2_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:19.86705+00:00
-- url     : https://prove2.me/theorems/44692ee1-2a60-53a0-86bc-e68fc0f26fc4
-- title:
--   Theorem II.2′: approximation by coherent states relative to $H_A$
-- statement:
--   Let $\rho_\mu,\rho_\nu$ be continuous irreducible unitary representations of $U(d)$ on $\mathbb C^p,\mathbb C^q$, and $v_\mu,v_\nu$ unit vectors such that the cyclic span $W$ of $v_\mu\otimes v_\nu$ under $\rho_\mu\otimes\rho_\nu$ is irreducible. Let $H_A=\mathbb C^a$ and $\Psi\in H_A\otimes W$ a unit vector, $\xi_\mu=\operatorname{tr}_\nu|\Psi\rangle\langle\Psi|$ on $H_A\otimes\mathbb C^p$. Then some $\tau\in\operatorname{conv}\{\omega\otimes|v^g_\mu\rangle\langle v^g_\mu|:\omega\text{ a state on }H_A,\ g\in U(d)\}$ satisfies
--   $$\tfrac12\|\xi_\mu-\tau\|_1\le2\Big(1-\frac{q}{\dim W}\Big).$$
--   For highest weight vectors, $W=U_{\mu+\nu}$, $q=\dim U^d_\nu$, and this is the paper's statement.
--
--   Differences from the source:
--   - generalization: |v_µ⟩, |v_ν⟩ highest weight vectors of irreducible U_µ, U_ν, and U_{µ+ν} ⊂ U_µ ⊗ U_ν → arbitrary unit vectors v_µ, v_ν of irreducible representations whose product v_µ ⊗ v_ν generates an irreducible subrepresentation W (cyclicSpan), with dim W in place of dim U_{µ+ν}; reason: specializes to the paper: v_µ ⊗ v_ν is the highest weight vector of weight µ+ν, its cyclic span is the irreducible U_{µ+ν} (p. 2); the proof uses only the Schur-lemma POVMs (4) on U_ν, U_µ, W and |v^g_{µ+ν}⟩ = |v^g_µ⟩ ⊗ |v^g_ν⟩
--   - encoding: irreducible representations U_µ of U(d) on abstract spaces → continuous group homomorphisms U(d) → U(p) (unitary matrices on C^p); reason: every finite-dimensional continuous unitary representation has this form in an orthonormal basis; the representations of the Lie group U(d) in the paper are continuous
--   - reading: H_A an unspecified Hilbert space → H_A = C^a for an arbitrary finite a; reason: the paper works with density operators on finite-dimensional systems throughout and needs K_A ≅ H_A; an infinite-dimensional H_A would need trace-class operators the paper never introduces
--   - encoding: ∫ τ_g ⊗ |v^g_µ⟩⟨v^g_µ| dm(g), m a probability measure on U(d) and τ_g states on H_A → convex hull of {ω ⊗ |v^g_µ⟩⟨v^g_µ|} (coherentHullRel); reason: a finite combination is the integral for a finitely supported m with τ_g the averages of the ω_i at g; the generating set is compact, so its convex hull contains every barycentre; same set
-- source:
--   arXiv:quant-ph/0602130v4, Theorem II.2′, p. 6

import Mathlib
import Definitions.hex_f9.hex_db.Def_ArgmaxDeFinetti_vnorm
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_ef.hex_06.Def_OneHalfDeFinetti_Coherent
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Theorem II.2′** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 6). Same data as Theorem II.2, plus `H_A = ℂ^a`. For every unit
`Ψ ∈ H_A ⊗ W` (every slice `Ψ(b, ·)` in `W`), `ξ_µ = tr_ν |Ψ⟩⟨Ψ|` (on `H_A ⊗ ℂ^p`) is within
`2(1 − dim U_ν / dim W)` (half trace norm) of the convex hull of `{ω ⊗ |v^g_µ⟩⟨v^g_µ| : ω a state on H_A, g ∈ U(d)}`,
i.e. of the states `∫ τ_g ⊗ |v^g_µ⟩⟨v^g_µ| dm(g)`. -/
theorem theorem_II_2_prime (a d p q : ℕ)
    (ρμ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin p) ℂ)
    (ρν : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin q) ℂ)
    (hcμ : IsContinuousRep ρμ) (hcν : IsContinuousRep ρν)
    (hiμ : IsIrreducibleRep ρμ) (hiν : IsIrreducibleRep ρν)
    (vμ : Fin p → ℂ) (vν : Fin q → ℂ) (hvμ : ArgmaxDeFinetti.vnorm vμ = 1) (hvν : ArgmaxDeFinetti.vnorm vν = 1)
    (hW : IsIrreducibleSub ρμ ρν (cyclicSpan ρμ ρν vμ vν))
    (Ψ : Fin a × (Fin p × Fin q) → ℂ) (hΨW : ∀ b : Fin a, (fun x => Ψ (b, x)) ∈ cyclicSpan ρμ ρν vμ vν)
    (hΨ : ArgmaxDeFinetti.vnorm Ψ = 1) :
    ∃ τ ∈ coherentHullRel (Fin a) ρμ vμ,
      tdist (reducedFirstRel Ψ) τ ≤
        2 * (1 - (q : ℝ) / (Module.finrank ℂ (cyclicSpan ρμ ρν vμ vν) : ℝ)) := by sorry

end OneHalfDeFinetti
