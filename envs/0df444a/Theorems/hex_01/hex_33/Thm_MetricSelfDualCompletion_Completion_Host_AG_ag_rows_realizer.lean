-- Prove2me | Theorems.hex_01.hex_33.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_rows_realizer
-- name    : MetricSelfDualCompletion.Completion.Host.AG.ag_rows_realizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:03:01.235208+00:00
-- url     : https://prove2.me/theorems/0133aa86-df55-5676-aa4f-02a86c851fe9
-- title:
--   The explicit AG rows are computable in polynomial time
-- statement:
--   There is a function $F$ on bit strings, computed by a stack-machine `Realizer` with polynomially bounded charge and output volume,
--   $$\mathrm{vol}(F(x))+\mathrm{time}(x)\le C(\mathrm{vol}(x)+1)^d,$$
--   with the following property. For every $\Delta$, let $h=\mathrm{levelOf}(\Delta)=\lfloor\log_{16}\Delta\rfloor+1$. On the unary input $\Delta$, $F$ outputs the generator matrix
--   $$\big(e(\mathrm{agRow}_h(\rho(a),\,\epsilon(c)))\big)_{a,c},$$
--   flattened to bits by the polynomial-basis coordinates $e:\mathbb F_{256}\cong\mathbb F_2^8$. Here $\epsilon:\{0,\dots,240\cdot16^h-1\}\to\mathrm{Pt}_h$ is a bijection enumerating the good points, and $\rho$ is a surjective list of row indices $(i,a,j)$, so every row of the AG family occurs at least once.
--
--   The algorithm enumerates good points fibre by fibre, solving $y^{16}+y=c$ by search over $\mathbb F_{256}$. It computes the truncated power series $\mathrm{ser}_i$ to precision $Q^*$ by the fixed-point iteration, then forms the truncated products $\mathrm{ser}_0^j\,\mathrm{monoS}_a$. Finally it evaluates $\sum_{l<Q^*}p_0^l[s^l](\cdot)$ and applies the Frobenius root. All sizes are polynomial in $16^h\le16\Delta$.
-- source:
--   Chao–Liu–Li–Ma–Wang, Quasilinear Encoding via Short Cartier Bases, §4 (fibre evaluation); this mission's Realizer framework (Def_OAIThreeMachineSched01)

import Mathlib
import Definitions.hex_1c.hex_7a.Def_OAIThreeMachineSched01
import Definitions.hex_d3.hex_b8.Def_MetricSelfDualCompletion_Completion_Encoding
import Definitions.hex_d5.hex_c9.Def_MetricSelfDualCompletion_Completion_Host_FieldCodes
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows

namespace MetricSelfDualCompletion.Completion.Host.AG
open OAI.ThreeMachine.StackCompiler QEC.Coding
theorem ag_rows_realizer :
    ∃ (F : List Bool → List Bool) (R : Realizer F),
      (∃ C d : ℕ, ∀ xs, volume (F xs) + R.time xs ≤ C * (volume xs + 1) ^ d) ∧
      ∀ Δ : ℕ, ∃ (e : Fin (240 * 16 ^ levelOf Δ) ≃ Pt (levelOf Δ)) (k : ℕ)
        (ρ : Fin k → RowIdx (levelOf Δ)), Function.Surjective ρ ∧
        F (encNat Δ) =
          encMatrix (flatK f256Coordinates (fun a c => agRow (levelOf Δ) (ρ a) (e c))) := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
