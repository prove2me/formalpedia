-- Prove2me | Theorems.hex_0e.hex_99.Thm_IntrinsicCutCost_corollary_7_1
-- name    : IntrinsicCutCost.corollary_7_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:23.276594+00:00
-- url     : https://prove2.me/theorems/0e996d63-2bc2-5e35-982c-c85ce85bd4ad
-- title:
--   Corollary 7.1: intrinsic bound on square patches
-- statement:
--   Let $S$ be the binary space of a stabilizer code (independent commuting signed generators) on $n$ data qubits with $\chi_U(S)\ge\gamma|U|$ for every $U$ with $0<|U|\le\eta n/2$, where $\gamma>0$, $0<\eta\le1$ and $\eta n\ge2$. Let $C$ be an exact extraction circuit of Definition 2.2 on an $N$-site square patch ($N=m^2$) whose hardware edges join sites at Chebyshev distance at most a positive integer $b$ (edges may be missing). Then
--
--   $$
--   \operatorname{depth}(C)\ge\min\Big\{\frac{\gamma\eta}{8b^2(2b+1)},\ \frac\eta4\Big\}\frac n{\sqrt N}.
--   $$
--
--   For the quantum Tanner family, Theorem 6.1 supplies $\gamma=2\tau$, so the bound holds for every placement of that family's data on the patch.
--
--   Differences from the source: none.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Corollary 7.1, eq. (7.1), p. 29; Appendix D.2, eqs. (D.22)-(D.23), p. 58

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford

namespace IntrinsicCutCost

open Matrix

/-- Corollary 7.1 (arXiv:2609.39705v2, p. 29, eq. (7.1)): let `S` be a stabilizer space on `n`
data qubits with `χ_U(S) ≥ γ|U|` for every `U` with `0 < |U| ≤ ηn/2`, where `γ > 0`,
`0 < η ≤ 1`, `ηn ≥ 2`.  Every exact circuit of Definition 2.2 on an `N`-site square patch
(`N = m²`) whose hardware edges join sites at Chebyshev distance at most a positive integer `b`
(edges may be missing) satisfies
`depth(C) ≥ min{γη/(8b²(2b + 1)), η/4} · n/√N`. -/
theorem corollary_7_1 {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (γ η : ℝ) (hγ : 0 < γ)
    (hη : 0 < η ∧ η ≤ 1) (hηn : 2 ≤ η * Fintype.card D)
    (hχ : ∀ U : Finset D, 0 < U.card → (U.card : ℝ) ≤ η * Fintype.card D / 2 →
      γ * U.card ≤ (chi C.space (U : Set D) : ℝ))
    (m b : ℕ) (hb : 1 ≤ b) (G : SimpleGraph (Fin m × Fin m)) (hG : RangeLE G b)
    (pos : D ↪ Fin m × Fin m) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    min (γ * η / (8 * b ^ 2 * (2 * b + 1))) (η / 4) *
        (Fintype.card D / Real.sqrt (Fintype.card (Fin m × Fin m))) ≤ (c.depth : ℝ) := by sorry

end IntrinsicCutCost
