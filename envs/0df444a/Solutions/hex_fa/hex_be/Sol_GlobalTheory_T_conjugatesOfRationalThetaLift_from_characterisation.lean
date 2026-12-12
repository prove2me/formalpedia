-- Prove2me | solution 1 for GlobalTheory.T.conjugatesOfRationalThetaLift_from_characterisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:10:56.992815+00:00
-- url     : https://prove2.me/submissions/d8a44941-1c12-4221-9092-23ba18b1eaf2

import Mathlib
import Definitions.hex_2b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatesOfRationalThetaLiftFromCharacterisatio
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatesOfRationalThetaLiftFromCharacterisatioStatement
import Theorems.hex_ca.hex_7d.Thm_GlobalTheory_ConjRatLiftFive_conjRatLift5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ConjRatLift5 := by
  first | exact @GlobalTheory.ConjRatLiftFive.conjRatLift5 | exact GlobalTheory.ConjRatLiftFive.conjRatLift5 | (intros; apply GlobalTheory.ConjRatLiftFive.conjRatLift5 <;> assumption)
end _root_.GlobalTheory.T
