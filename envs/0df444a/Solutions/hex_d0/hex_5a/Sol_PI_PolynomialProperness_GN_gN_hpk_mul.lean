-- Prove2me | solution 1 for PI.PolynomialProperness.GN.gN_hpk_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T10:13:43.086406+00:00
-- url     : https://prove2.me/submissions/b3b73be5-a778-4a8e-8ffd-d2ab95d328dc

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Theorems.hex_e8.hex_53.Thm_PI_PolynomialProperness_GN_gN_eq
import Theorems.hex_75.hex_35.Thm_PI_PolynomialProperness_GN_hs_hpk_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open PI PI.PolynomialProperness PI.PolynomialProperness.GN
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace PI.PolynomialProperness.GN
theorem _root_.solution {k r : ℕ} (g : B.Mat k r) : B.gN (Hpk k r * g) = B.gN g := by
  rw [gN_eq, gN_eq, hs_hpk_mul]
end PI.PolynomialProperness.GN
