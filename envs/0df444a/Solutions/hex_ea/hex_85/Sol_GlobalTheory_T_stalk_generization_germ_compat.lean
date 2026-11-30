-- Prove2me | solution 1 for GlobalTheory.T.stalk_generization_germ_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:20:38.549+00:00
-- url     : https://prove2.me/submissions/27d3a8a4-b2af-4510-a120-b96f3d4fbb26

import Mathlib
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Mathlib
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompatStatement
import Theorems.hex_e6.hex_39.Thm_GlobalTheory_LocalRingGeneralisation_exists_stalk_equiv_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} (x : X) (p : Ideal (X.presheaf.stalk x)) [p.IsPrime], ∃ (q : X) (e : X.presheaf.stalk q ≃+* Localization.AtPrime p), q ⤳ x ∧ ∀ (U : X.Opens) (hq : q ∈ U) (hx : x ∈ U) (s : Γ(X, U)), e ((X.presheaf.germ U q hq).hom s) = algebraMap (X.presheaf.stalk x) (Localization.AtPrime p) ((X.presheaf.germ U x hx).hom s) := by
  first | exact @GlobalTheory.LocalRingGeneralisation.exists_stalk_equiv_localization | exact GlobalTheory.LocalRingGeneralisation.exists_stalk_equiv_localization | (intros; apply GlobalTheory.LocalRingGeneralisation.exists_stalk_equiv_localization <;> assumption)
end _root_.GlobalTheory.T
