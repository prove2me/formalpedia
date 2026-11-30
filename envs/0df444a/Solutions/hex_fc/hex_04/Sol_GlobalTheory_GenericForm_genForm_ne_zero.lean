-- Prove2me | solution 1 for GlobalTheory.GenericForm.genForm_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:14:28.838623+00:00
-- url     : https://prove2.me/submissions/0a135d28-1b43-4071-924d-1fd855045f06

import Mathlib
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularMapCAppendMapLinForm
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericLinearFormPrime
import Theorems.hex_74.hex_4c.Thm_GlobalTheory_GenericForm_polyEquiv_genForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenericForm
variable (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (N : ℕ)
variable {k A N}
namespace GlobalTheory.GenericForm
theorem _root_.solution (a : Fin N → A) {j : Fin N} (hu : IsUnit (a j)) :
    genForm (k := k) a ≠ 0 := by
  intro h
  have h1 := congrArg (polyEquiv k A N) h
  rw [polyEquiv_genForm, map_zero, ← linFormEquiv_X_of_mem (ι := Unit) a hu (Set.mem_univ ())] at h1
  exact X_ne_zero _ ((linFormEquiv a Set.univ j hu).injective (h1.trans (map_zero _).symm))
end GlobalTheory.GenericForm
