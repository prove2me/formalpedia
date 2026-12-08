-- Prove2me | Theorems.hex_39.hex_99.Thm_FermionicQC_eq_5_6_swap
-- name    : FermionicQC.eq_5_6_swap
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:19.117478+00:00
-- url     : https://prove2.me/theorems/3999d5f7-e333-54df-a784-b22cb0bcd8bc
-- title:
--   Sec. 3, Eqs. (5)-(6) (p. 6) — Eqs. (5)-(6): the fermionic swap and the swap defect D
-- statement:
--   $(\Leftrightarrow)=I-a_0^\dagger a_0-a_1^\dagger a_1+a_1^\dagger a_0+a_0^\dagger a_1$ is unitary and solves Eq. (4), $(\Leftrightarrow)a_0(\Leftrightarrow)^\dagger=a_1$, $(\Leftrightarrow)a_1(\Leftrightarrow)^\dagger=a_0$; every unitary solution of (4) is $e^{i\theta}(\Leftrightarrow)$; $(\Leftrightarrow)=\exp\big(\tfrac{i\pi}2(a_0^\dagger-a_1^\dagger)(a_0-a_1)\big)$; it maps $|00\rangle\mapsto|00\rangle$, $|01\rangle\mapsto|10\rangle$, $|10\rangle\mapsto|01\rangle$, $|11\rangle\mapsto-|11\rangle$; and $(\Leftrightarrow)=(\leftrightarrow)D$ with $D=\Lambda(\sigma^z)$ (Eq. (6)).
--
--   Differences from the source: none.
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 3, Eqs. (5)-(6) (p. 6)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 3, Eqs. (5)-(6) (p. 6).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 3, Eqs. (5)-(6)** (p. 6). The fermionic swap `(⇔) = I - a_0†a_0 - a_1†a_1 + a_1†a_0 + a_0†a_1` is a unitary
solution of Eq. (4), `(⇔) a_0 (⇔)† = a_1`, `(⇔) a_1 (⇔)† = a_0`, unique up to an overall phase; it equals
`exp(iπ/2 (a_0† - a_1†)(a_0 - a_1))`, acts by `|00⟩ ↦ |00⟩`, `|01⟩ ↦ |10⟩`, `|10⟩ ↦ |01⟩`, `|11⟩ ↦ -|11⟩`, and
`(⇔) = (↔) D` with `D = Λ(σ^z)` (Eq. (6)). -/
theorem eq_5_6_swap :
    fswap * annihilate 2 0 * fswapᴴ = annihilate 2 1 ∧ fswap * annihilate 2 1 * fswapᴴ = annihilate 2 0 ∧
    fswap ∈ unitary (Op 2) ∧
    (∀ S ∈ unitary (Op 2), S * annihilate 2 0 * Sᴴ = annihilate 2 1 → S * annihilate 2 1 * Sᴴ = annihilate 2 0 →
      ∃ θ : ℝ, S = Complex.exp (↑θ * Complex.I) • fswap) ∧
    fswap = NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
      ((create 2 0 - create 2 1) * (annihilate 2 0 - annihilate 2 1))) ∧
    fswap *ᵥ Pi.single ![0, 0] 1 = Pi.single ![0, 0] 1 ∧
    fswap *ᵥ Pi.single ![0, 1] 1 = Pi.single ![1, 0] 1 ∧
    fswap *ᵥ Pi.single ![1, 0] 1 = Pi.single ![0, 1] 1 ∧
    fswap *ᵥ Pi.single ![1, 1] 1 = -Pi.single ![1, 1] 1 ∧
    fswap = qswap * cz := by sorry

end FermionicQC
