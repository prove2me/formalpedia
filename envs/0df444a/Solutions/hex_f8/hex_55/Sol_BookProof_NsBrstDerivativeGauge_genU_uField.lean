-- Prove2me | solution 1 for BookProof.NsBrstDerivativeGauge.genU_uField
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T12:28:37.964983+00:00
-- url     : https://prove2.me/submissions/3d56d389-1c0f-482a-a9c1-c5b0eb721a84

-- Generated from ChapterNsBrstDerivativeGauge.lean — solution of BookProof.NsBrstDerivativeGauge.genU_uField
import Mathlib
import Definitions.hex_52.hex_97.Def_ChapterNsBrstDerivativeGauge
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Definitions.hex_24.hex_8a.Def_ChapterNavierStokesGaugeY2
import Definitions.hex_22.hex_86.Def_ChapterNavierStokesGaugeY
open BookProof.NsBrstDerivativeGauge




open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge
open BookProof.NavierStokesGaugeY BookProof.NavierStokesGaugeY2
open BookProof.NavierStokesGaugeY

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (m j : Fin 3) : genU m (uField j) = if m = j then 1 else 0 := by

  simp only [genU_apply, uField, map_add, map_sum, pderiv_mul, pderiv_X, Pi.single_apply,
    NSVar.u.injEq]
  simp [eq_comm]
