-- Prove2me | Theorems.hex_28.hex_25.Thm_LinTimeQEC_proposition_5_3
-- name    : LinTimeQEC.proposition_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:43.119095+00:00
-- url     : https://prove2.me/theorems/28252aa8-fd27-58ea-b50a-96b5671f1fce
-- title:
--   Proposition 5.3 (p. 28): Algorithm 3 has constant depth and linear size
-- statement:
--   Fix degrees $\Delta_1,\Delta_2$ and a ratio $\rho$. There is $C$ such that for all $n,m$ with $n=\rho m$ and every Z-graph with these degrees, some Boolean circuit of fan-in two with depth $\le C$ and size $\le C(n+m)$ computes $\sigma_z\mapsto\tilde X_{Res}$ of the parallel error-reduction algorithm for X errors (Algorithm 3).
--
--   Differences from the source:
--   - reading: "may be run in constant depth and with a linear total number of gates" → a Boolean circuit of fan-in 2 with depth ≤ C and size ≤ C(n+m), C depending only on Δ1, Δ2, ρ; reason: constants are uniform over the family (Section 7)
--   - generalization: codes built from lossless Z-graphs → every Z-graph with the degrees; no expansion assumed; reason: only sparsity is used
-- source:
--   arXiv:2603.04543v2, Proposition 5.3, p. 28

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

namespace LinTimeQEC

/-- **Proposition 5.3** (arXiv:2603.04543v2, p. 28). The parallel error-reduction algorithm for
X errors (Algorithm 3) may be run in constant depth and with a linear total number of gates:
for fixed degrees and ratio `ρ = n/m` there is `C` such that for every Z-graph with these
degrees a Boolean circuit of fan-in two, depth `≤ C` and size `≤ C (n + m)` computes
`σz ↦ X̃Res`. -/
theorem proposition_5_3 (Δ1 Δ2 : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : ZGraph n m, G.HasDegrees Δ1 Δ2 →
      ∃ Φ : BoolCircuit, (Φ.depth : ℝ) ≤ C ∧ (Φ.size : ℝ) ≤ C * (n + m) ∧
        ∀ σz : Fin m → ZMod 2, Φ.eval (toBits σz) = toBits (G.alg3 σz).2.2 := by sorry

end LinTimeQEC
