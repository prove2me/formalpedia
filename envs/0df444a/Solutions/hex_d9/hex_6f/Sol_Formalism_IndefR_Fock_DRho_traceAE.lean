-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.traceAE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:18.596152+00:00
-- url     : https://prove2.me/submissions/53904226-ab69-4b7b-87f9-7c56f07dba64

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_7a.hex_47.Thm_Formalism_IndefR_Fock_DRho_trace_tmul
import Theorems.hex_64.hex_54.Thm_Formalism_IndefR_Fock_DRho_traceE_one
import Theorems.hex_83.hex_a6.Thm_Formalism_IndefR_Fock_DRho_traceE_alpha
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_2f.Thm_Formalism_IndefR_PHeisTh_trace_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (D)
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (c : AE D) :
    Algebra.trace (AF D.host.F) (AE D) c = 2 * (basR D (AF D.host.F)).repr c 0 := by
  conv_lhs => rw [decR D c]
  rw [map_add, trace_tmul, trace_tmul, traceE_one, traceE_alpha, (algebraMap D.host.F (AF D.host.F)).map_zero,
    mul_zero, add_zero, map_ofNat, mul_comm]
end Formalism.IndefR.Fock.DRho
