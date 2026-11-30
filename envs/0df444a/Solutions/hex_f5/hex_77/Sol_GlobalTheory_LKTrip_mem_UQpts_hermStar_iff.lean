-- Prove2me | solution 1 for GlobalTheory.LKTrip.mem_UQpts_hermStar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:17:57.180707+00:00
-- url     : https://prove2.me/submissions/6680f9e1-74a4-427b-95a3-b8c2fcd256b3

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Theorems.hex_05.hex_ba.Thm_GlobalTheory_LKTrip_mem_uGroup
import Theorems.hex_5f.hex_4f.Thm_GlobalTheory_LKTrip_hermStar_mul_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {n : ℕ}
namespace GlobalTheory.LKTrip
theorem _root_.solution {H : Matrix (Fin n) (Fin n) F}
    (hH : (H.map (IsCMField.complexConj F : F →+* F))ᵀ = H) (hdet : H.det ≠ 0)
    (x : (Matrix (Fin n) (Fin n) F)ˣ × ℚˣ) :
    x ∈ UQpts (hermStar H hdet) ↔ ((x.1 : Matrix (Fin n) (Fin n) F))ᵀ * H *
      (x.1 : Matrix (Fin n) (Fin n) F).map (IsCMField.complexConj F : F →+* F) = algebraMap ℚ F (x.2 : ℚ) • H := by
  have hc : algebraMap ℚ F (x.2 : ℚ) ≠ 0 := (map_ne_zero _).2 x.2.ne_zero
  rw [UQpts, mem_uGroup, ← hermStar_mul_eq_iff hH hdet hc, Algebra.algebraMap_eq_smul_one, algebraMap_smul]
end GlobalTheory.LKTrip
