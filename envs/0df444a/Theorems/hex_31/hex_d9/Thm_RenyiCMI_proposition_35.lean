-- Prove2me | Theorems.hex_31.hex_d9.Thm_RenyiCMI_proposition_35
-- name    : RenyiCMI.proposition_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:53:12.928921+00:00
-- url     : https://prove2.me/theorems/31d97b85-4293-5df0-a330-cd4ab08c997e
-- title:
--   Proposition 35: recoverability of $A$ from $C$ bounds $I(A;B|C)$ by $4\varepsilon\log d_B+2h_2(\varepsilon)$
-- statement:
--   Let $\rho_{ABC}$ be a state, $\mathcal R_{C\to AC}$ a CPTP map, $\varepsilon\in[0,1]$, and $\|\rho_{ABC}-\omega_{ABC}\|_1\le\varepsilon$ with $\omega_{ABC}=\mathcal R_{C\to AC}(\rho_{BC})$. Then
--   $$I(A;B|C)_\rho\le4\varepsilon\log d_B+2h_2(\varepsilon),\qquad I(A;B|C)_\omega\le4\varepsilon\log d_B+2h_2(\varepsilon)\qquad(8.28)\text{-}(8.29)$$
--   (natural logarithm, $d_B=\dim H_B$).
--
--   Differences from the source:
--   - encoding: ω_ABC = R_{C→AC}(ρ_BC), d_B, h₂ → recoveredState R ρ = (id_B ⊗ R)(ρ_BC) regrouped as A × B × C; Fintype.card B; h2 with Real.log (h₂(0) = h₂(1) = 0); reason: same objects, natural log
--   - reading: "By symmetry, a related bound holds if one can recover system B from system C alone" → not stated; reason: the sentence does not pin down a statement; the item is (8.28) and (8.29)
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: quantum operations N_{A→A′}, M_{B→B′} (CPTP maps, p. 6) → ℂ-linear maps with the published MomentPolytopes.QuantumFunctionals.IsCPTP, acting as N ⊗ id (chanFirst) or id_A ⊗ M ⊗ id_C (chanMid); A′, B′ arbitrary finite types; reason: the standard definition of a channel; same maps
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Proposition 35, p. 32 (PDF 32)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Proposition 35** (arXiv:1403.6102v6, p. 32, Eqs. (8.28)-(8.29)). Let `R : C → AC` be CPTP,
`ε ∈ [0,1]` and `‖ρ_ABC − ω_ABC‖₁ ≤ ε` with `ω_ABC = R_{C→AC}(ρ_BC)`. Then
`I(A;B|C)_ρ ≤ 4ε log d_B + 2h₂(ε)` and `I(A;B|C)_ω ≤ 4ε log d_B + 2h₂(ε)` (natural log). -/
theorem proposition_35 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (R : Matrix C C ℂ →ₗ[ℂ] Matrix (A × C) (A × C) ℂ) (hR : MomentPolytopes.QuantumFunctionals.IsCPTP R)
    (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (hrec : traceNorm (ρ - recoveredState R ρ) ≤ ε) :
    cmi ρ ≤ 4 * ε * Real.log (Fintype.card B) + 2 * h2 ε ∧
      cmi (recoveredState R ρ) ≤ 4 * ε * Real.log (Fintype.card B) + 2 * h2 ε := by sorry

end RenyiCMI
