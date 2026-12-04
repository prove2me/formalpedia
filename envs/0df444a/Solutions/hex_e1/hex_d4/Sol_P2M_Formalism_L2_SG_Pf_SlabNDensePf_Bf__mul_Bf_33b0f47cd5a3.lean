-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_SlabNDensePf_Bf__mul_Bf_33b0f47cd5a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:32:12.174424+00:00
-- url     : https://prove2.me/submissions/fa849ee3-5efc-4e21-8442-ddfc52b58c02

import Mathlib
import Definitions.hex_ba.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseSteps
import Definitions.hex_be.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseRat
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Theorems.hex_67.hex_2a.Thm_P2M_Formalism_L2_SG_Pf_UnipB_Bm__mul_Bm_2fcd0549a960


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
theorem _root_.solution : Bf' X * Bf X = 1 := by
  unfold Bf Bf'
  rw [← Matrix.map_mul, Bm'_mul_Bm, Matrix.map_one _ (map_zero _) (map_one _)]
end Formalism.L2.SG.Pf.SlabNDensePf
