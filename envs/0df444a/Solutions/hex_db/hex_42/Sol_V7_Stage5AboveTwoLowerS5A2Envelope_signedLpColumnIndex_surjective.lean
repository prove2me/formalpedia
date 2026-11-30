-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpColumnIndex_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:58:48.645853+00:00
-- url     : https://prove2.me/submissions/db07ef6f-399c-4126-878e-84cf2e262ba6

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_87.hex_d6.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpColumnIndex_injective

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual) :
    Function.Surjective (signedLpColumnIndex hp Q Qdual hsym) :=
  Finite.surjective_of_injective (signedLpColumnIndex_injective hp hsym)
end V7.Stage5AboveTwoLowerS5A2Envelope
