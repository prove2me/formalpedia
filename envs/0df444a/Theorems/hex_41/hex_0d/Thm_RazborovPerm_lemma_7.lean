-- Prove2me | Theorems.hex_41.hex_0d.Thm_RazborovPerm_lemma_7
-- name    : RazborovPerm.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:11.615579+00:00
-- url     : https://prove2.me/theorems/410d2672-97ab-5131-bb42-16e45c8f4411
-- title:
--   Lemma 7 — $\rho(f_m,\mathfrak M_m)\ge m^{(1/16-\varepsilon)\log_2 m}$ for large $m$
-- statement:
--   For any $\varepsilon>0$ there is $m_0$ such that for every $m\ge m_0$: whenever $M,M_i,N_i\in\mathfrak M_m$ ($1\le i\le t$) satisfy $M\subseteq A(f_m)\cup\bigcup_{i=1}^t\delta_-(M_i,N_i)$ (26) and $A(f_m)\subseteq M\cup\bigcup_{i=1}^t\delta_+(M_i,N_i)$ (27), then $t\ge m^{(1/16-\varepsilon)\log_2 m}$. That is, $\rho(f_m,\mathfrak M_m)\ge m^{(1/16-\varepsilon)\log_2 m}$.
--
--   Differences from the source:
--   - encoding: ρ(f_m, 𝔐_m) ≥ m^{(1/16−ε) log₂ m} → every t admitting witnesses of (26)–(27) satisfies t ≥ m^{(1/16−ε) log₂ m}; reason: ρ is the least such t; the form does not depend on sInf ∅ = 0
--   - encoding: for sufficiently large m → ∃ m₀, ∀ m ≥ m₀; log₂ = Real.logb 2 and a real power; reason: same statement
--   - encoding: variables x_ij and edges e_ij = (v_i, w_j), 1 ≤ i, j ≤ m → the pair (i, j) : Fin m × Fin m (0-based); reason: a relabelling of the m² variables, same instances
-- source:
--   Razborov, Math. Notes 37 (1985), Lemma 7, p. 491

import Mathlib
import Definitions.hex_5f.hex_71.Def_RazborovPerm_RegularLattice
import Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent

set_option autoImplicit false

namespace RazborovPerm

/-- Lemma 7 (Razborov, Math. Notes 37 (1985), p. 491): for any `ε > 0` and sufficiently large `m`,
`ρ(fₘ, 𝔐ₘ) ≥ m^{(1/16 − ε) log₂ m}`. Stated for every witness family: whenever
`M, Mᵢ, Nᵢ ∈ 𝔐ₘ` (`1 ≤ i ≤ t`) satisfy (26)–(27), `t ≥ m^{(1/16 − ε) log₂ m}`. -/
theorem lemma_7 (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ t : ℕ, HasDistanceWitness (logicalPermanent m) (frakM m) t →
      (m : ℝ) ^ ((1 / 16 - ε) * Real.logb 2 m) ≤ (t : ℝ) := by sorry

end RazborovPerm
