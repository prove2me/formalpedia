-- Prove2me | solution 1 for GlobalTheory.VacCyclic.fin_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:55:32.0662+00:00
-- url     : https://prove2.me/submissions/33fddffa-8bed-4147-8221-058cc8cdc174

import Mathlib
import Definitions.hex_f2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsAreGridArrows
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_8d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumMemSpanHeisenbergTranslatesOfNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacCyclic
namespace GlobalTheory.VacCyclic
theorem _root_.solution {D : D7} {S T : HSp D} {a : WO S T} (ha : a.map (infPart D) = 0) : (-a).map (infPart D) = 0 := by
  ext i j
  have h1 : infPart D (a i j) = 0 := congrFun (congrFun ha i) j
  show infPart D (-a i j) = 0
  rw [RingHom.map_neg, h1, neg_zero]
end GlobalTheory.VacCyclic
