-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.ringKrullDim_quotient_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:21.648078+00:00
-- url     : https://prove2.me/submissions/cd13a8ca-895d-4215-9983-8253e856f022

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {k : Type} [Field k] {N : ℕ}
local notation "S" => MvPolynomial (Fin N) k
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution {I J : Ideal S} (h : I ≤ J) :
    ringKrullDim (S ⧸ J) ≤ ringKrullDim (S ⧸ I) :=
  ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective h)
end GlobalTheory.ChowHt.Associativity
