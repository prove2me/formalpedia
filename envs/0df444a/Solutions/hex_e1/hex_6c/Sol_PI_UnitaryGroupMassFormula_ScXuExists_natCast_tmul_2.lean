-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.ScXuExists.natCast_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:10.87759+00:00
-- url     : https://prove2.me/submissions/e8b7d304-04c7-4349-91a2-6eb4e5ef0f7e

import Definitions.hex_0d.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_ValNatCastLtOne
import Definitions.hex_1c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_NatCastTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScXuExists
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped TensorProduct
open Formalism.MainNotions.S PI.ScRefExists
theorem solution (I : AutInst) (v : HeightOneSpectrum (𝓞 I.F)) (m : ℕ) :
    ((m : KV I v) ⊗ₜ[I.F] (1 : I.E)) = (m : RV I v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
