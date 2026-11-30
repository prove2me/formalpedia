-- Prove2me | solution 1 for GlobalTheory.pencil_map_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:40:31.777283+00:00
-- url     : https://prove2.me/submissions/9b4bee1c-2609-41fd-b0bb-ffc045fdfd8c

import Mathlib
import Definitions.hex_24.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PencilOptionEquivLeftRenameSome
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_pencil_optionEquivLeft_rename_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {τ : Type} (a b : MvPolynomial τ ℂ) :
    MvPolynomial.optionEquivLeft ℂ τ
      (MvPolynomial.X none * MvPolynomial.rename some a + MvPolynomial.rename some b) =
      Polynomial.X * Polynomial.C a + Polynomial.C b := by
  simp [map_add, map_mul, MvPolynomial.optionEquivLeft_X_none, pencil_optionEquivLeft_rename_some]
end GlobalTheory
