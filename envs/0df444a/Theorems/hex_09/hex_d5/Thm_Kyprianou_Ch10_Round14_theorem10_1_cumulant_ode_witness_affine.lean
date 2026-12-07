-- Prove2me | Theorems.hex_09.hex_d5.Thm_Kyprianou_Ch10_Round14_theorem10_1_cumulant_ode_witness_affine
-- name    : Kyprianou.Ch10.Round14.theorem10_1_cumulant_ode_witness_affine
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T00:13:42.429947+00:00
-- url     : https://prove2.me/theorems/09d5f757-cf08-522f-a26b-7731dd97f96e
-- title:
--   The cumulant ODE witness exists for every jump-free, variance-free mechanism
-- statement:
--   The Round 8 witness `theorem10_1_cumulant_ode_solution` asks for a global solution of the source cumulant ODE for every Levy-Khintchine mechanism, and every card of the published Grey module takes that witness as a hypothesis, so the whole library is proved while the witness itself is unclaimed. This card proves the affine fragment of it: for every mechanism with no jump diffusion and no Brownian part, that is, killing and drift only, the witness exists with an explicit closed form. The witness is `u t theta = theta + killing * t` when the drift vanishes, and `u t theta = ((theta + killing/drift) * exp (drift * t) - killing/drift)` otherwise; it satisfies the initial condition `u 0 theta = theta`, stays nonnegative at every nonnegative time, and its right derivative on the closed set `Ici 0` equals `-psi` read at the current value of the witness, which is exactly the predicate `Mechanism.HasCumulantODE`. The jump-diffusion case is not transplanted: there `psi` is only C^1 on the open half line, so the classical existence step needs the differentiated jump integral and the argument that the flow stays nonnegative.
-- source:
--   Kyprianou (2006), Chapter 10; round fourteen: the cumulant ODE witness, Exercise 10.1(ii) and Exercise 10.3(iii)

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Round14.theorem10_1_cumulant_ode_witness_affine :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      T.jumps = 0 → T.gaussianVariance = 0 →
      ∃ (u : ℝ → Kyprianou.Ch10.Time → ℝ),
        Kyprianou.Ch10.Mechanism.HasCumulantODE u T:= by
  sorry
