-- Prove2me | solution 1 for GlobalTheory.TameTwistEps.isUnitary_of_orderDvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:49:53.095772+00:00
-- url     : https://prove2.me/submissions/f5c4618c-198d-4442-ad95-d52459fc0de1

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLocalGaussSumNormSqEqAbsNormPow
import Definitions.hex_7c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEpsilonFactorTameFiniteOrderTwist
import Theorems.hex_dc.hex_96.Thm_GlobalTheory_TameTwistEps_pow_apply_eq_one
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TameTwistEps
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TameTwistEps
theorem _root_.solution {ξ : HChar E} {N : ℕ} (hN : 0 < N) (h : ξ.OrderDvd N) : IsUnitary ξ := fun x =>
  Complex.norm_eq_one_of_pow_eq_one (pow_apply_eq_one h x) hN.ne'
end GlobalTheory.TameTwistEps
