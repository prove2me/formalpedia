-- Prove2me | solution 1 for GlobalTheory.FlatTypeOneOne.per_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:29:42.734729+00:00
-- url     : https://prove2.me/submissions/7c436119-ef3c-496c-a486-a860498085f3

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatTypeOneOne
namespace GlobalTheory.FlatTypeOneOne
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fl g) :
    (fun i => (per τ u i).re) =
      (fun i => u (Sum.inl i)) ᵥ* τ.map Complex.re + fun i => u (Sum.inr i) := by
  funext j; simp [per, Matrix.vecMul, dotProduct, Complex.re_sum]
end GlobalTheory.FlatTypeOneOne
