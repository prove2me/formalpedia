-- Prove2me | solution 1 for Formalism.L2.Th1.Top.Inh.fourth_power_standard_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:39.771851+00:00
-- url     : https://prove2.me/submissions/91796459-9198-4d5f-ab5b-1a501e344610

import Definitions.hex_a3.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelConditionEquivalent
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_d3.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_FourthPowerStandardLattice
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.Inh
open Formalism.L2.Th1.D
open Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual)
namespace Formalism.L2.Th1.Top.Inh
theorem _root_.solution (L : PeriodPair) (n : Type) [Fintype n] :
    pow4 (stdLat L n) = stdLat L (Fin 4 × n) := by
  ext z
  rw [Formalism.L2.Th1.H.mem_stdLat]
  constructor
  · intro hz w
    exact (Formalism.L2.Th1.H.mem_stdLat L n _).1 (hz w.1) w.2
  · intro hz a
    exact (Formalism.L2.Th1.H.mem_stdLat L n _).2 fun i => hz (a, i)
end Formalism.L2.Th1.Top.Inh
