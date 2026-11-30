-- Prove2me | solution 1 for GlobalTheory.T.piola_identity_adjugate_divergence_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:18:03.972832+00:00
-- url     : https://prove2.me/submissions/1a7558e3-5686-442b-979e-ec4410bfb298

import Mathlib
import Definitions.hex_ce.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityAdjugateDivergenceFree
import Mathlib
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityAdjugateDivergenceFreeStatement
import Theorems.hex_8c.hex_0f.Thm_GlobalTheory_PiolaAlg_piola_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {ι : Type} [Fintype ι] [DecidableEq ι] (δ : ι → Derivation K R R) (M : Matrix ι ι R), (∀ h i j, δ h (M i j) = δ i (M h j)) → ∀ j, ∑ i, δ i (M.adjugate j i) = 0 := by
  first | exact @GlobalTheory.PiolaAlg.piola_identity | exact GlobalTheory.PiolaAlg.piola_identity | (intros; apply GlobalTheory.PiolaAlg.piola_identity <;> assumption)
end _root_.GlobalTheory.T
