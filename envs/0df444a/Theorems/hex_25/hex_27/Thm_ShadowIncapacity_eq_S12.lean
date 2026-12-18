-- Prove2me | Theorems.hex_25.hex_27.Thm_ShadowIncapacity_eq_S12
-- name    : ShadowIncapacity.eq_S12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:09.204953+00:00
-- url     : https://prove2.me/theorems/25279683-1f56-56da-9fef-3aa1c4a4ffc6
-- title:
--   Eq. (S12) — tensorization of the complete less-noisy order
-- statement:
--   (S12) For quantum channels $M_i:A_i\to E_i$, $N_i:A_i\to B_i$ ($i=1,2$), if $M_1\succeq_{cRE}N_1$ and $M_2\succeq_{cRE}N_2$ then $M_1\otimes M_2\succeq_{cRE}N_1\otimes N_2$. (S13) Consequently, for channels $M:A\to E$, $N:A\to B$, $M\succeq_{cRE}N$ implies $M^{\otimes n}\succeq_{cRE}N^{\otimes n}$ for every $n\ge1$.
--
--   Differences from the source:
--   - encoding: every finite-dimensional reference system R → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
--   - encoding: relative entropy D with value +∞ off support → EReal-valued relEnt (⊤ off support), base 2; reason: Lean convention; same instances
--   - encoding: quantum channels (CPTP maps) → functions on matrices satisfying IsChannel (complex-linear, CP for every reference Fin r, TP); reason: Lean convention; same instances
--   - encoding: N^{⊗n} on A^n = A_1 ⋯ A_n → tensorPow N n on the index type Fin n → A, defined on matrix units and extended linearly; reason: the standard product basis of H_A^{⊗n}; same instances
-- source:
--   arXiv:2607.24693v3, Eq. (S12) (two-pair tensorization of ⪰cRE), p. S4, PDF 13

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Eq. (S12)** and **(S13)** (arXiv:2607.24693v3, p. S4): the complete less-noisy order
tensorizes. (S12) If `M₁ ⪰_cRE N₁` and `M₂ ⪰_cRE N₂` for channels `M_i : A_i → E_i`,
`N_i : A_i → B_i`, then `M₁ ⊗ M₂ ⪰_cRE N₁ ⊗ N₂`. (S13) If `M ⪰_cRE N` then `M^{⊗n} ⪰_cRE N^{⊗n}` for
every `n ≥ 1`. -/
theorem eq_S12 :
    (∀ {A₁ A₂ B₁ B₂ E₁ E₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
      [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂] [Fintype E₁] [DecidableEq E₁]
      [Fintype E₂] [DecidableEq E₂]
      (M₁ : SOp A₁ E₁) (N₁ : SOp A₁ B₁) (M₂ : SOp A₂ E₂) (N₂ : SOp A₂ B₂),
      IsChannel M₁ → IsChannel N₁ → IsChannel M₂ → IsChannel N₂ →
      CRE M₁ N₁ → CRE M₂ N₂ → CRE (tensorMap M₁ M₂) (tensorMap N₁ N₂)) ∧
    (∀ {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
      [DecidableEq E] (M : SOp A E) (N : SOp A B),
      IsChannel M → IsChannel N → CRE M N →
      ∀ n : ℕ, 1 ≤ n → CRE (tensorPow M n) (tensorPow N n)) := by sorry

end ShadowIncapacity
