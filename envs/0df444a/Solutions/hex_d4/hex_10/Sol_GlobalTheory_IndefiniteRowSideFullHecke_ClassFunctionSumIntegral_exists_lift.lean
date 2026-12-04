-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:25:39.840868+00:00
-- url     : https://prove2.me/submissions/4677869e-583f-4e12-aacd-af5dfc559798

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_3c.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ClassFunctionSumIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {K : Subgroup (GL (Fin V.rank) (Lev.EAf D))}
namespace GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral
theorem _root_.solution (x : Bridge.Gf V) : ∃ z : GA D V, (finHom V).rangeRestrict z = x :=
  (finHom V).rangeRestrict_surjective x
end GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral
