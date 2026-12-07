-- Prove2me | solution 2 for Formalism.L2.Th1.C.USideB.mem_intSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:53.728432+00:00
-- url     : https://prove2.me/submissions/9ae7f2a4-f83c-4afd-bc9a-bda11f174f4b

import Definitions.hex_0d.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_IntBinomScalar
import Definitions.hex_cf.hex_c8.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_VeluIntegral
import Definitions.hex_1d.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_USideB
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
open PowerSeries
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
open USideB
open Formalism.L2.Th1.C.USideB
variable {K : Type} [Field K]
theorem solution {R : Subring K} {f : PowerSeries K} : f ∈ intSub R ↔ IntPS R f := by 
  exact Iff.rfl
