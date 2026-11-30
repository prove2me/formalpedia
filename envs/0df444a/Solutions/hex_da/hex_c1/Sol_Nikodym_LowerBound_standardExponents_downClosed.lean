-- Prove2me | solution 1 for Nikodym.LowerBound.standardExponents_downClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:46:33.535643+00:00
-- url     : https://prove2.me/submissions/abab7950-8650-48d4-94fd-8b8d7983d4ce

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_13.hex_ef.Thm_Nikodym_LowerBound_leadingExponents_add_mem

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    ∀ α ∈ standardExponents I, ∀ β : Fin d →₀ ℕ, (∀ i, β i ≤ α i) → β ∈ standardExponents I := by
  intro α hα β hβ hβI
  apply hα
  have hle : β ≤ α := Finsupp.le_def.mpr hβ
  have := leadingExponents_add_mem hβI (α - β)
  rwa [add_tsub_cancel_of_le hle] at this
end Nikodym.LowerBound
