-- Prove2me | solution 2 for PI.QnHermHaar.vecMulSingle
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:54:26.033491+00:00
-- url     : https://prove2.me/submissions/67412d70-b7d5-4d9d-9f78-3bfc327bf5bb

import Definitions.hex_a0.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_SumFourCommVersion
import Definitions.hex_ca.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_GeneralSecondMinorExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.QnHermHaar
open Formalism.REAL Formalism.FourierDecayAlt.Q
theorem solution {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (l l' : Fin m) :
    (Pi.single l (1 : ℂ) ᵥ* P) l' = P l l' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
