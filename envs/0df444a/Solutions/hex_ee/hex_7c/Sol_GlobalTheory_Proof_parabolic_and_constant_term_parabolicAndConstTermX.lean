-- Prove2me | solution 1 for GlobalTheory.Proof.parabolic_and_constant_term.parabolicAndConstTermX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T12:18:48.117811+00:00
-- url     : https://prove2.me/submissions/7e111cae-1899-4629-a382-f7b41e4eab81

import Mathlib
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Definitions.hex_72.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicAndConstantTermStatement
import Definitions.hex_82.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishingStatement
import Definitions.hex_a4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EllipticPartStatement
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonFieldTypeVanishingX
import Theorems.hex_28.hex_bf.Thm_GlobalTheory_Proof_parabolic_and_constant_term_testFnConstTermVanishX
import Theorems.hex_b6.hex_e3.Thm_GlobalTheory_Proof_parabolic_and_constant_term_parabolicAtSplitPlaces
import Theorems.hex_6a.hex_a9.Thm_GlobalTheory_T_parabolic_and_constant_term


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.parabolic_and_constant_term
namespace GlobalTheory.Proof.parabolic_and_constant_term
theorem _root_.solution : ParabolicAndConstTermX := ⟨parabolicAtSplitPlaces, testFnConstTermVanishX⟩
end GlobalTheory.Proof.parabolic_and_constant_term
