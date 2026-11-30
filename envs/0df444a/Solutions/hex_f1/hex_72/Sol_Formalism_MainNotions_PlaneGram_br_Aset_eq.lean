-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.br_Aset_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:33.468068+00:00
-- url     : https://prove2.me/submissions/ecf195d1-04fc-4b62-8f84-52d07acd083b

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Theorems.hex_4f.hex_af.Thm_Formalism_MainNotions_PlaneGram_valS_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {K : Type} [Field K]
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution {L : Type} [DecidableEq L] {r : ℕ} [NeZero r] (sg : L → Bool) (S : Finset L) (th : ℤ) :
    (Aset sg S th : Set (MvPolynomial (L × Fin r) K)) = ASet (⟨sg⟩ : Letters L) (↑S : Set L) th := by
  ext F
  show ((th : ℤ) : WithTop ℤ) ≤ valS sg S F ↔ ((th : ℤ) : WithTop ℤ) ≤ Formalism.MainNotions.G.valS (⟨sg⟩ : Letters L) (↑S : Set L) F
  rw [valS_eq]
end Formalism.MainNotions.PlaneGram
