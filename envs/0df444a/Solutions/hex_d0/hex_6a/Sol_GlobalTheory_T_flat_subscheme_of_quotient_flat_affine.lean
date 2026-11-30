-- Prove2me | solution 1 for GlobalTheory.T.flat_subscheme_of_quotient_flat_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:34:19.276818+00:00
-- url     : https://prove2.me/submissions/53f6eb71-eb6b-48e0-99fa-e94d59e5a824

import Mathlib
import Definitions.hex_ad.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSubschemeOfQuotientFlatAffine
import Mathlib
import Definitions.hex_48.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSubschemeOfQuotientFlatAffineStatement
import Theorems.hex_8b.hex_0b.Thm_GlobalTheory_closedSub_flat_of_quotient_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [CommRing V] (X : Scheme.{0}) [IsAffine X] (p : X ⟶ Spec (CommRingCat.of V)) (J : X.IdealSheafData), ((Ideal.Quotient.mk (J.ideal ⟨⊤, isAffineOpen_top X⟩)).comp (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom)).Flat → Flat (J.subschemeι ≫ p) := by
  first | (exact @GlobalTheory.closedSub_flat_of_quotient_flat) | (exact GlobalTheory.closedSub_flat_of_quotient_flat) | (intros; apply GlobalTheory.closedSub_flat_of_quotient_flat  <;> assumption)
end _root_.GlobalTheory.T
