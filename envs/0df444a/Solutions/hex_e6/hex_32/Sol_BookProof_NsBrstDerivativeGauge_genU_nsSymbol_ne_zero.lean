-- Prove2me | solution 1 for BookProof.NsBrstDerivativeGauge.genU_nsSymbol_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T12:28:40.290884+00:00
-- url     : https://prove2.me/submissions/040f681e-4b31-49a1-babb-ba854851cc3e

-- Generated from ChapterNsBrstDerivativeGauge.lean — solution of BookProof.NsBrstDerivativeGauge.genU_nsSymbol_ne_zero
import Mathlib
import Definitions.hex_52.hex_97.Def_ChapterNsBrstDerivativeGauge
import Theorems.hex_d8.hex_dc.Thm_BookProof_NsBrstDerivativeGauge_genU_nsSymbol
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
theorem solution (nu : ℂ) (i m : Fin 3) : genU m (nsSymbol nu i) ≠ 0 := by

  rw [genU_nsSymbol]
  exact X_ne_zero _
