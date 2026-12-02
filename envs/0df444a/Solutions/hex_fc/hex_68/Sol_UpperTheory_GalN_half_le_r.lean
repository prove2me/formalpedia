-- Prove2me | solution 1 for UpperTheory.GalN.half_le_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:38:15.725788+00:00
-- url     : https://prove2.me/submissions/0f9b5205-45a8-41d5-be84-da0d6158af0c

import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentEigenvalueSumFormula
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_86.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RankOneOfLong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open GlobalTheory
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace UpperTheory.GalN
theorem _root_.solution (R : Ranks) : (1 / 2 : ℝ) ≤ ((R.r : ℝ) - 1) / 2 := by
  have : 2 ≤ R.r := by
    have h1 := R.two_le_m
    have h2 := R.m_add_three_le_k
    show 2 ≤ R.k + R.m - 1
    omega
  have h' : (2 : ℝ) ≤ R.r := by exact_mod_cast this
  linarith
end UpperTheory.GalN
