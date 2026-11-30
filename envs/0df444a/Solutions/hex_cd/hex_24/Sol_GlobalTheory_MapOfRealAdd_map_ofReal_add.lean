-- Prove2me | solution 1 for GlobalTheory.MapOfRealAdd.map_ofReal_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:08:59.808662+00:00
-- url     : https://prove2.me/submissions/7f3f140a-451a-4eac-bbe5-3ce75d29e728

import Mathlib
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MapOfRealAdd
namespace GlobalTheory.MapOfRealAdd
theorem _root_.solution :
    (let d1 : {m n : Type} → Matrix m n ℝ → Matrix m n ℂ :=
      @(fun {m n : Type} (M : Matrix m n ℝ) ↦ Matrix.map M fun (t : ℝ) ↦ (↑t : ℂ));
    ∀ {m n : Type} (M N : Matrix m n ℝ), d1 (M + N) = d1 M + d1 N) := by
  intro d1 m n M N
  ext i j
  show ((M i j + N i j : ℝ) : ℂ) = (M i j : ℂ) + (N i j : ℂ)
  exact Complex.ofReal_add _ _
end GlobalTheory.MapOfRealAdd
