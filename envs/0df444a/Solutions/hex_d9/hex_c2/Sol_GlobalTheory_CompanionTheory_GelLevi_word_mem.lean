-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelLevi.word_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:17:12.097796+00:00
-- url     : https://prove2.me/submissions/48323466-b43f-4752-a725-50b2aea5967f

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
import Theorems.hex_86.hex_b7.Thm_GlobalTheory_CompanionTheory_GelLevi_word_split
import Theorems.hex_0d.hex_b3.Thm_GlobalTheory_CompanionTheory_GelLevi_word_levi
import Theorems.hex_d7.hex_93.Thm_GlobalTheory_CompanionTheory_GelLevi_word_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]
variable (T : ι → ι → Module.End R M) (blk : ι → ℕ) (F Z : AddSubgroup M)
namespace GlobalTheory.CompanionTheory.GelLevi
theorem _root_.solution (comm : ∀ a b c d, T a b * T c d - T c d * T a b =
      (if b = c then T a d else 0) - (if d = a then T c b else 0))
    (stab : ∀ a b, ∀ x ∈ F, T a b x ∈ F)
    (pos : ∀ a b, blk a < blk b → ∀ x ∈ F, T a b x ∈ Z)
    (lev : ∀ a b, blk a = blk b → ∀ x ∈ Z, T a b x ∈ Z) {f : M} (hf : f ∈ F) (hz : f ∈ Z)
    (w : List (ι × ι)) (hw : 0 ≤ wordWt blk w) : wordOp T w f ∈ Z := by
  induction hk : w.length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    rcases word_split blk w with ⟨p, x, t, rfl, hx, hp⟩ | h
    · exact word_inner T blk F Z comm stab pos hf k (fun w' hl hw' => ih _ hl w' hw' rfl) p x t hp hx hk hw
    · exact word_levi T blk Z lev w h hw hz
end GlobalTheory.CompanionTheory.GelLevi
