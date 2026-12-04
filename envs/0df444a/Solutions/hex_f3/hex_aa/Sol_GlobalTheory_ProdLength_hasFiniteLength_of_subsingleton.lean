-- Prove2me | solution 1 for GlobalTheory.ProdLength.hasFiniteLength_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:41.465626+00:00
-- url     : https://prove2.me/submissions/e523739c-7f4d-4b2b-bbaa-6ce538a8843f

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_58.hex_43.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GrothendieckRingPolynomial
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_bb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBijectiveOfIsSubquotient
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.ProdLength
variable {F G U V X : Type} [Field F] [Group G] [AddCommGroup U] [Module F U] [AddCommGroup V]
  [Module F V] [AddCommGroup X] [Module F X]
namespace GlobalTheory.ProdLength
theorem _root_.solution [Subsingleton V] (β : Representation F G V) :
    HasFiniteLength β := by
  haveI : Subsingleton (Subrepresentation β) := ⟨fun S T => by
    ext v
    rw [Subsingleton.elim v 0]
    exact ⟨fun _ => T.toSubmodule.zero_mem, fun _ => S.toSubmodule.zero_mem⟩⟩
  exact (hasFiniteLength_iff_wellFounded β).2 ⟨Finite.to_wellFoundedGT, Finite.to_wellFoundedLT⟩
end GlobalTheory.ProdLength
