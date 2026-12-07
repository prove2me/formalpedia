-- Prove2me | solution 2 for Formalism.L2.SG.Pf.RedBasicsPf.coe_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:02.675493+00:00
-- url     : https://prove2.me/submissions/7a3db9f7-12af-4dd6-a9ea-fccfdaac76f4

import Mathlib
import Definitions.hex_10.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictCore
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct Matrix Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RedBasicsPf
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin
attribute [local instance] Ideal.Quotient.field
variable (I : AutInst) (w : HeightOneSpectrum (𝓞 I.E))
theorem solution (a : 𝓞 I.E) (y : Fin I.n → I.E) : ((a : 𝓞 I.E) : I.E) • y = a • y := by 
  rfl
