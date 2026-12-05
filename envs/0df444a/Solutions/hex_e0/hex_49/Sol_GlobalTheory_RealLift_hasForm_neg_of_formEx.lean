-- Prove2me | solution 1 for GlobalTheory.RealLift.hasForm_neg_of_formEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:52:43.455549+00:00
-- url     : https://prove2.me/submissions/71a3e3d2-14ae-43a6-af61-607e9c410ca1

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_d4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBounds
import Theorems.hex_c2.hex_29.Thm_GlobalTheory_RealLift_hasForm_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.RealLift
open GlobalTheory.FockSecondSwap
namespace GlobalTheory.RealLift
theorem _root_.solution : FormEx → ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), P ≤ S → Q ≤ R → 0 < k → 0 < k' →
    x - Formalism.BasicNotions.TH.cPair S R = k → x + Formalism.BasicNotions.TH.cPair S R = k' → HasForm P Q R S (-x) :=
  fun hF P Q R S x k k' h1 h2 h3 h4 h5 h6 => hasForm_swap (hF P Q S R x k k' h1 h2 h3 h4 h5 h6)
end GlobalTheory.RealLift
