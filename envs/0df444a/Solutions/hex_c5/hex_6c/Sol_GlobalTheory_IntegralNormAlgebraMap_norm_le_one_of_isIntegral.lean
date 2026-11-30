-- Prove2me | solution 1 for GlobalTheory.IntegralNormAlgebraMap.norm_le_one_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:12:10.920313+00:00
-- url     : https://prove2.me/submissions/c40b3883-3335-4cf7-95a0-db9abf37ceb4

import Mathlib
import Definitions.hex_3f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralBis
import Theorems.hex_ba.hex_67.Thm_GlobalTheory_IntegralNormAlgebraMap_norm_algebraMap_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormAlgebraMap
namespace GlobalTheory.IntegralNormAlgebraMap
theorem _root_.solution {l : ℕ} [Fact (Nat.Prime l)] (x : PadicAlgCl l)
    (hx : IsIntegral ℤ_[l] x) : ‖x‖ ≤ (1 : ℝ) := by
  let v : Valuation (PadicAlgCl l) NNReal := NormedField.valuation
  have hv : ∀ y : PadicAlgCl l, v y ≤ 1 ↔ ‖y‖ ≤ 1 := fun y => by
    change ‖y‖₊ ≤ 1 ↔ _
    exact_mod_cast Iff.rfl
  let φ : ℤ_[l] →+* v.integer :=
    (algebraMap ℤ_[l] (PadicAlgCl l)).codRestrict v.integer
      (fun a => (hv _).2 (norm_algebraMap_le_one a))
  have h : IsIntegral v.integer x :=
    IsIntegral.map_of_comp_eq φ (RingHom.id _) (by ext a; rfl) hx
  exact (hv x).1 (Valuation.Integers.mem_of_integral (Valuation.integer.integers v) h)
end GlobalTheory.IntegralNormAlgebraMap
