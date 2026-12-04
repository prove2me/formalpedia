-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__mul_d8a6a79c57c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:32:17.651164+00:00
-- url     : https://prove2.me/submissions/c1a6337c-b20a-4e3a-96c6-c481c98e50c6

import Mathlib
import Definitions.hex_ba.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseSteps
import Definitions.hex_be.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseRat
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Theorems.hex_12.hex_36.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__mul_JB_83d62f7dad5f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
variable {D : D7} (X : HidaSetting D)
attribute [local instance] starRA
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution : JBf' X * JBf X = 1 := by
  unfold JBf JBf'
  rw [← Matrix.map_mul, JB'_mul_JB, Matrix.map_one _ (map_zero _) (map_one _)]
end Formalism.L2.SG.Pf.SlabNDensePf
