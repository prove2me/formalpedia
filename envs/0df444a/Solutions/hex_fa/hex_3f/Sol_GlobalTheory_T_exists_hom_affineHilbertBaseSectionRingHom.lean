-- Prove2me | solution 1 for GlobalTheory.T.exists_hom_affineHilbertBaseSectionRingHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:31:55.810182+00:00
-- url     : https://prove2.me/submissions/6605173b-dbcd-4f4f-8cb5-7ae799264dd2

import Mathlib
import Definitions.hex_cb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomAffineHilbertBaseSectionRingHom
import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_a0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomAffineHilbertBaseSectionRingHomStatement
import Theorems.hex_e4.hex_fa.Thm_GlobalTheory_HilbAff_exists_hom_secAlg_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Z : Scheme.{0}) (C : Type) [CommRing C] (Φ : C →+* Γ(Z, ⊤)), ∃ h : Z ⟶ Spec (CommRingCat.of C), GlobalTheory.HilbAff.secAlg C h ⊤ = Φ := by
  first | (exact @GlobalTheory.HilbAff.exists_hom_secAlg_top) | (exact GlobalTheory.HilbAff.exists_hom_secAlg_top) | (intros; apply GlobalTheory.HilbAff.exists_hom_secAlg_top  <;> assumption)
end _root_.GlobalTheory.T
