-- Prove2me | solution 1 for GlobalTheory.FockInclAct.polIncl_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:52:47.139928+00:00
-- url     : https://prove2.me/submissions/ba7438ee-e4c4-4b76-a7d0-95ac60b8cd63

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
noncomputable section
open GlobalTheory GlobalTheory.FockInclAct
variable {P Q R S : ℕ} (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1))
namespace GlobalTheory.FockInclAct
theorem _root_.solution (a : Ix P Q) (c : Ix R S) :
    polIncl P Q r₀ s₀ (MvPolynomial.X (a, c)) = MvPolynomial.X (a, skipIx r₀ s₀ c) :=
  MvPolynomial.rename_X _ _
end GlobalTheory.FockInclAct
