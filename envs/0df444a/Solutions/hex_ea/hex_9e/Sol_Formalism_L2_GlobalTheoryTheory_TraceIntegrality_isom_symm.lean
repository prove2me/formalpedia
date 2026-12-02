-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.isom_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:55:14.962445+00:00
-- url     : https://prove2.me/submissions/24940082-dde6-4699-865d-ffe3fc46d05e

import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (S : HSpace E) (γ : S.V ≃ₗ[E] S.V) (hγ : ∀ x y, S.hT (γ x) (γ y) = S.hT x y) :
    ∀ x y, S.hT (γ.symm x) (γ.symm y) = S.hT x y := by
  intro x y
  rw [← hγ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
