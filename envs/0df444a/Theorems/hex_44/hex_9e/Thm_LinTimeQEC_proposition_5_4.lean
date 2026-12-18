-- Prove2me | Theorems.hex_44.hex_9e.Thm_LinTimeQEC_proposition_5_4
-- name    : LinTimeQEC.proposition_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:43.426171+00:00
-- url     : https://prove2.me/theorems/449e13e9-dd43-51f1-9e37-81a16f7be7cf
-- title:
--   Proposition 5.4 (p. 31): Algorithm 4 has constant depth and linear size
-- statement:
--   Fix degrees $\Delta_1,\Delta_2$ and a ratio $\rho$. There is $C$ such that for all $n,m$ with $n=\rho m$ and every Z-graph with these degrees, some Boolean circuit of fan-in two with depth $\le C$ and size $\le C(n+m)$ computes $\sigma_x\mapsto\tilde Z_{Res}$ of the parallel error-reduction algorithm for Z errors (Algorithm 4).
--
--   Differences from the source:
--   - reading: "may be run in constant depth and with a linear total number of gates" → a Boolean circuit of fan-in 2 with depth ≤ C and size ≤ C(n+m), C depending only on Δ1, Δ2, ρ; reason: constants are uniform over the family (Section 7)
--   - generalization: codes built from lossless Z-graphs → every Z-graph with the degrees; no expansion assumed; reason: only sparsity is used
-- source:
--   arXiv:2603.04543v2, Proposition 5.4, p. 31

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_d8.hex_b4.Def_LinTimeQEC_Classical
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

namespace LinTimeQEC

/-- **Proposition 5.4** (arXiv:2603.04543v2, p. 31). The parallel error-reduction algorithm for
Z errors (Algorithm 4) may be run in constant depth and with a linear total number of gates:
for fixed degrees and ratio `ρ = n/m` there is `C` such that for every Z-graph with these
degrees a Boolean circuit of fan-in two, depth `≤ C` and size `≤ C (n + m)` computes
`σx ↦ Z̃Res`. -/
theorem proposition_5_4 (Δ1 Δ2 : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : ZGraph n m, G.HasDegrees Δ1 Δ2 →
      ∃ Φ : BoolCircuit, (Φ.depth : ℝ) ≤ C ∧ (Φ.size : ℝ) ≤ C * (n + m) ∧
        ∀ σx : Fin m → ZMod 2, Φ.eval (toBits σx) = toBits (G.alg4 σx) := by sorry

end LinTimeQEC
