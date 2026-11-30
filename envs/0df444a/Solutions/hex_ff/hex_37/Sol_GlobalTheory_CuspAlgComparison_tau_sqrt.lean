-- Prove2me | solution 1 for GlobalTheory.CuspAlgComparison.tau_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:12:41.755798+00:00
-- url     : https://prove2.me/submissions/fe5376c0-6b63-471d-a0e7-6a014f3618c4

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HermPartIsHermitian
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspAlgComparison
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open Matrix hiding vec
open scoped ComplexOrder
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.CuspAlgComparison
theorem _root_.solution (τ : Pl R) : tau H τ H.sqrtMinusD = Complex.I * (Real.sqrt H.d : ℂ) :=
  ((factEmb R H).2 _).2 τ.2
end GlobalTheory.CuspAlgComparison
