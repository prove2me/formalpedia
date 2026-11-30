-- Prove2me | solution 1 for GlobalTheory.MapOfRealOne.map_ofReal_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:09:02.520816+00:00
-- url     : https://prove2.me/submissions/3b7b5b05-7468-4e6e-a905-6c63892ff1ed

import Mathlib
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MapOfRealOne
namespace GlobalTheory.MapOfRealOne
theorem _root_.solution :
    (let d1 : {m n : Type} → Matrix m n ℝ → Matrix m n ℂ := @(fun {m n : Type} (M : Matrix m n ℝ) ↦ Matrix.map M fun (t : ℝ) ↦ (↑t : ℂ)); ∀ {m : Type} [inst : DecidableEq m], d1 (1 : Matrix m m ℝ) = (1 : Matrix m m ℂ)) := by
  intro d1 m inst
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
end GlobalTheory.MapOfRealOne
