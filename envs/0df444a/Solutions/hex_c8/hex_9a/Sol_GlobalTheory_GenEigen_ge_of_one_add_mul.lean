-- Prove2me | solution 1 for GlobalTheory.GenEigen.ge_of_one_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T00:27:35.68645+00:00
-- url     : https://prove2.me/submissions/f1cbeec6-5e00-4d97-b941-219057dff08b

import Mathlib
import Definitions.hex_fd.hex_d5.Def_Formalism_LocalToGlobal_CharacterGerms_GeNatCast
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EigenvectorOfGeneralizedEigenUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.GenEigen
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.GenEigen
theorem _root_.solution {e z : C} {m : ℝ} (he : V.Ge 1 e) (h : V.Ge m ((1 + e) * z)) :
    V.Ge m z := by
  have h0 : V.v (1 + e) = 0 := by
    have : V.v 1 < V.v e := by
      rw [V.v.map_one]
      exact lt_of_lt_of_le (by exact_mod_cast (zero_lt_one : (0 : ℝ) < 1)) he
    rw [V.v.map_add_eq_of_lt_left this, V.v.map_one]
  unfold VF.Ge at h ⊢
  rwa [V.v.map_mul, h0, zero_add] at h
end GlobalTheory.GenEigen
