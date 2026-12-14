-- Prove2me | Theorems.hex_26.hex_cc.Thm_FermiLeeYang_q_adjoint_sq
-- name    : FermiLeeYang.q_adjoint_sq
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:21.907662+00:00
-- url     : https://prove2.me/theorems/26cce30d-aee3-5170-a00f-9b2398015377
-- title:
--   Section 1.1, note after Eq. (1) — $(q^\pm_{v,w})^\dagger=q^\mp_{v,w}$ and $(q^\pm_{v,w})^2=0$
-- statement:
--   For every pair of modes $v,w\in\mathbb C^N$ with $\|v\|=\|w\|=1$ and $\langle v,w\rangle=0$: $(q^+_{v,w})^\dagger=q^-_{v,w}$, $(q^-_{v,w})^\dagger=q^+_{v,w}$, $(q^+_{v,w})^2=0$ and $(q^-_{v,w})^2=0$.
--
--   Differences from the source:
--   - encoding: sign ± and orthonormal pair (v, w) → σ = 1 or σ = −1 in qop σ v w; orthonormality as star v ⬝ᵥ v = 1, star w ⬝ᵥ w = 1, star v ⬝ᵥ w = 0; reason: same operators and the same pairs
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.1, note after Eq. (1) (adjoints and squares of q±_{v,w}), p. 2

import Definitions.hex_6a.hex_34.Def_FermiLeeYang_LYHam
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Section 1.1, note after Eq. (1).** For every orthonormal pair of modes `(v, w)`:
`(q⁺_{v,w})† = q⁻_{v,w}`, `(q⁻_{v,w})† = q⁺_{v,w}` and `(q^±_{v,w})² = 0`
(arXiv:2609.23942v2, Section 1.1, p. 2). -/
theorem q_adjoint_sq {N : ℕ} (v w : Fin N → ℂ) (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) :
    (qop 1 v w)ᴴ = qop (-1) v w ∧ (qop (-1) v w)ᴴ = qop 1 v w ∧
      qop 1 v w * qop 1 v w = 0 ∧ qop (-1) v w * qop (-1) v w = 0 := by sorry

end FermiLeeYang
