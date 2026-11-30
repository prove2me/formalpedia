-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.strip_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:35:55.565948+00:00
-- url     : https://prove2.me/submissions/fd83ecb5-515f-4245-a0c9-8cd090d9bfdd

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {n : ℕ} {nu mu : Fin n → ℤ} {b : ℕ} (hs : HStrip nu mu b) (hd : Dominant mu) {a a' : Fin n}
    (h : a < a') : mu a' ≤ nu a := by
  have h0 : a.1 < a'.1 := h
  have h1 : a.1 + 1 < n := by have := a'.2; omega
  have h2 : (⟨a.1 + 1, h1⟩ : Fin n) ≤ a' := by
    show a.1 + 1 ≤ a'.1
    omega
  exact (hd h2).trans (hs.2.1 a h1)
end Formalism.MainNotions.G.Joints
