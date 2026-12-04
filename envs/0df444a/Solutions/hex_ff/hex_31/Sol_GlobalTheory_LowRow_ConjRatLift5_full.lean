-- Prove2me | solution 1 for GlobalTheory.LowRow.ConjRatLift5.full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:49.091544+00:00
-- url     : https://prove2.me/submissions/fdc59d64-ed01-48bb-8a13-895c6e6a07b2

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_9d.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarThm
import Definitions.hex_c8.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfCore
import Definitions.hex_b8.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilGramSignature
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Theorems.hex_72.hex_4b.Thm_GlobalTheory_Core5_of_char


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
open Formalism.MainNotions Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LowRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LowRow
namespace ConjRatLift5
theorem _root_.solution (h : ConjRatLift5) : GlobalTheory.ConjScalar.ConjRatLift :=
  fun D G _ _ Pl0 T0 A T _ R F κ v₀ O ph hc => h D G Pl0 T0 A T R F κ v₀ O ph (GlobalTheory.Core5.of_char hc)
end ConjRatLift5
end GlobalTheory.LowRow
