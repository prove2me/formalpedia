-- Prove2me | solution 2 for PI.OrbJet.OJ.applyHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:45.983353+00:00
-- url     : https://prove2.me/submissions/762ad10a-80a2-4874-b659-ff1a687cea8e

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]
theorem solution (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (P : MvPolynomial (XZ Lt N0 N1) ℤ) :
    applyHom l Th P = applyAt0 N0 N1 l Th P := by 
  rfl
