-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.AdIndexEq.spl_sigV_inclV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:09:35.029074+00:00
-- url     : https://prove2.me/submissions/debd44d2-1f20-4e67-af20-85ea9b7c3d2d

import Definitions.hex_66.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_SplitIso
import Definitions.hex_82.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_SplitGL
import Definitions.hex_2d.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_LocSplitChiOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.MainNotions.S
theorem solution (I : AutInst) (v : HeightOneSpectrum (𝓞 I.F)) (x : I.E) :
    sigV I v (inclV I v x) = inclV I v (starRingEnd I.E x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
