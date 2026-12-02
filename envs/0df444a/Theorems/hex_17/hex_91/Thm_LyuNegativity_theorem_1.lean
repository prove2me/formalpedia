-- Prove2me | Theorems.hex_17.hex_91.Thm_LyuNegativity_theorem_1
-- name    : LyuNegativity.theorem_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T17:56:25.164973+00:00
-- url     : https://prove2.me/theorems/17913b20-81a5-570f-90ef-cc89b22fd36c
-- title:
--   He-Vidal monogamy of squared negativity
-- statement:
--   For every pure state $\psi\in\mathbb{C}^{d_A}\otimes\mathbb{C}^{d_B}\otimes\mathbb{C}^{d_C}$ with $\langle\psi|\psi\rangle=1$ (any finite dimensions),
--   $$N_{AB}^2+N_{AC}^2\le N_{A|BC}^2,$$
--   where $N_{AB}$, $N_{AC}$ are the negativities of the partial transposes (on $A$) of the reduced states $\rho_{AB}=\mathrm{Tr}_C|\psi\rangle\langle\psi|$, $\rho_{AC}=\mathrm{Tr}_B|\psi\rangle\langle\psi|$, and $N_{A|BC}$ is the negativity of $(|\psi\rangle\langle\psi|)^{T_A}$ across the cut $A|BC$.
-- source:
--   L. Lyu, Quantum Negativity Is Monogamous, arXiv:2611.40361v1 (30 Nov 2026), https://arxiv.org/abs/2611.40361 p. 1, Theorem 1 (He-Vidal conjecture, Phys. Rev. A 91, 012339 (2015))

import Definitions.hex_20.hex_af.Def_LyuNegativity_Defs
import Mathlib

open Matrix Finset
open scoped ComplexOrder

namespace LyuNegativity
theorem theorem_1 {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (ψ : a × (b × c) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    negativity (ptA (rhoAB ψ)) ^ 2 + negativity (ptA (rhoAC ψ)) ^ 2 ≤
      negativity (ptA (pureState ψ)) ^ 2 := by sorry
end LyuNegativity
