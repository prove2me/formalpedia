-- Prove2me | Theorems.hex_39.hex_90.Thm_OneHalfDeFinetti_theorem_II_2
-- name    : OneHalfDeFinetti.theorem_II_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:21.515947+00:00
-- url     : https://prove2.me/theorems/39900f60-8dfa-54fb-b69d-d9c7b3da765c
-- title:
--   Theorem II.2: approximation by coherent states, $\varepsilon=2(1-\dim U_\nu/\dim U_{\mu+\nu})$
-- statement:
--   Let $\rho_\mu,\rho_\nu$ be continuous irreducible unitary representations of $U(d)$ on $\mathbb C^p,\mathbb C^q$, and $v_\mu,v_\nu$ unit vectors such that the cyclic span $W=\operatorname{span}\{(\rho_\mu(g)\otimes\rho_\nu(g))(v_\mu\otimes v_\nu)\}$ is an irreducible subrepresentation of $\rho_\mu\otimes\rho_\nu$. For every unit vector $\Psi\in W$, $\xi_\mu=\operatorname{tr}_\nu|\Psi\rangle\langle\Psi|$ satisfies
--   $$\exists\,\tau\in\mathcal P_\mu=\operatorname{conv}\{|v^g_\mu\rangle\langle v^g_\mu|:g\in U(d)\}:\quad\tfrac12\|\xi_\mu-\tau\|_1\le2\Big(1-\frac{q}{\dim W}\Big),\qquad v^g_\mu=\rho_\mu(g)v_\mu .$$
--   For highest weight vectors $v_\mu,v_\nu$ this is the paper's theorem: $W=U_{\mu+\nu}$ and $q=\dim U^d_\nu$.
--
--   Differences from the source:
--   - generalization: |v_µ⟩, |v_ν⟩ highest weight vectors of irreducible U_µ, U_ν, and U_{µ+ν} ⊂ U_µ ⊗ U_ν → arbitrary unit vectors v_µ, v_ν of irreducible representations whose product v_µ ⊗ v_ν generates an irreducible subrepresentation W (cyclicSpan), with dim W in place of dim U_{µ+ν}; reason: specializes to the paper: v_µ ⊗ v_ν is the highest weight vector of weight µ+ν, its cyclic span is the irreducible U_{µ+ν} (p. 2); the proof uses only the Schur-lemma POVMs (4) on U_ν, U_µ, W and |v^g_{µ+ν}⟩ = |v^g_µ⟩ ⊗ |v^g_ν⟩
--   - encoding: irreducible representations U_µ of U(d) on abstract spaces → continuous group homomorphisms U(d) → U(p) (unitary matrices on C^p); reason: every finite-dimensional continuous unitary representation has this form in an orthonormal basis; the representations of the Lie group U(d) in the paper are continuous
--   - encoding: P_µ(C^d) = {∫|v^g_µ⟩⟨v^g_µ| dm(g)} → convex hull of the orbit {|v^g_µ⟩⟨v^g_µ|} (coherentHull); reason: the orbit of a continuous representation is compact, so its convex hull equals the set of barycentres of probability measures; same set
-- source:
--   arXiv:quant-ph/0602130v4, Theorem II.2, p. 2

import Mathlib
import Definitions.hex_f9.hex_db.Def_ArgmaxDeFinetti_vnorm
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_ef.hex_06.Def_OneHalfDeFinetti_Coherent

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Theorem II.2** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 2). Let `ρ_µ, ρ_ν` be continuous irreducible unitary representations of `U(d)` on
`ℂ^p, ℂ^q`, `v_µ, v_ν` unit vectors whose product `v_µ ⊗ v_ν` generates an irreducible subrepresentation `W` of
`ρ_µ ⊗ ρ_ν` (for highest weight vectors, `W = U_{µ+ν}`). For every unit `Ψ ∈ W`, `ξ_µ = tr_ν |Ψ⟩⟨Ψ|` is within
`2(1 − dim U_ν / dim W)` (half trace norm) of the convex hull of the coherent states `|v^g_µ⟩⟨v^g_µ|`,
`v^g_µ = ρ_µ(g) v_µ`. -/
theorem theorem_II_2 (d p q : ℕ)
    (ρμ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin p) ℂ)
    (ρν : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin q) ℂ)
    (hcμ : IsContinuousRep ρμ) (hcν : IsContinuousRep ρν)
    (hiμ : IsIrreducibleRep ρμ) (hiν : IsIrreducibleRep ρν)
    (vμ : Fin p → ℂ) (vν : Fin q → ℂ) (hvμ : ArgmaxDeFinetti.vnorm vμ = 1) (hvν : ArgmaxDeFinetti.vnorm vν = 1)
    (hW : IsIrreducibleSub ρμ ρν (cyclicSpan ρμ ρν vμ vν))
    (Ψ : Fin p × Fin q → ℂ) (hΨW : Ψ ∈ cyclicSpan ρμ ρν vμ vν) (hΨ : ArgmaxDeFinetti.vnorm Ψ = 1) :
    ∃ τ ∈ coherentHull ρμ vμ,
      tdist (reducedFirst Ψ) τ ≤
        2 * (1 - (q : ℝ) / (Module.finrank ℂ (cyclicSpan ρμ ρν vμ vν) : ℝ)) := by sorry

end OneHalfDeFinetti
