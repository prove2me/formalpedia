-- Prove2me | solution 1 for GlobalTheory.IntTerm.ptOfMat_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:19:00.796866+00:00
-- url     : https://prove2.me/submissions/26b263a8-0d7a-40ca-b15b-a9952a4d8358

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_1f.hex_9c.Thm_GlobalTheory_SgGlob_IsRed_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J s Y : Matrix (Fin n) (Fin n) E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {u v A Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
namespace GlobalTheory.IntTerm
theorem _root_.solution {Z' : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (h : ∀ w, LiesAt w Z ↔ LiesAt w Z') :
    ptOfMat Z = ptOfMat Z' := by
  have e : (fun w => LiesAt w Z) = fun w => LiesAt w Z' := funext fun w => propext (h w)
  have k (p q : Formalism.MainNotions.S.Point E (r + 1) → Prop) (e : p = q) [Decidable (∃ w, p w)] [Decidable (∃ w, q w)] :
      (if h : ∃ w, p w then h.choose else onePt E r) = if h : ∃ w, q w then h.choose else onePt E r := by
    subst e; congr
  exact @k _ _ e (Classical.propDecidable _) (Classical.propDecidable _)
end GlobalTheory.IntTerm
