-- Prove2me | solution 1 for Formalism.MainNotions.N.RepresentationBoundsCohomology.blkG_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:31:14.934072+00:00
-- url     : https://prove2.me/submissions/e255ef2a-f0b7-4e9b-a733-1cef85b3573d

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_a6.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open Matrix Polynomial Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {r t : ℕ} {A : Type} [CommRing A]
namespace Formalism.MainNotions.N.RepresentationBoundsCohomology
theorem _root_.solution {a b : Fin (r + t)} (h : blkG r t a = blkG r t b) (ha : blkG r t a ≠ 0) : a = b := by
  unfold blkG at h ha
  by_cases h1 : (a : ℕ) < r
  · rw [dif_pos h1] at ha
    exact absurd rfl ha
  · by_cases h2 : (b : ℕ) < r
    · rw [dif_pos h2, dif_neg h1] at h
      exact absurd (congrArg Fin.val h) (by simp)
    · rw [dif_neg h1, dif_neg h2] at h
      have h3 : (a : ℕ) - r + 1 = (b : ℕ) - r + 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
end Formalism.MainNotions.N.RepresentationBoundsCohomology
