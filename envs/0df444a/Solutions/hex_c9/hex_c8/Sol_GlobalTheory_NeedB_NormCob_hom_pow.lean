-- Prove2me | solution 1 for GlobalTheory.NeedB.NormCob.hom_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:56:13.323074+00:00
-- url     : https://prove2.me/submissions/a1e9577f-5cb0-4043-bdb6-9aae8ce14d38

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
import Definitions.hex_28.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCarryCocycleCoboundaryOfNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open scoped IntermediateField
open GlobalTheory GlobalTheory.NeedB GlobalTheory.NeedB.NormCob
namespace GlobalTheory.NeedB.NormCob
theorem _root_.solution {G : Type*} [Group G] {N : ℕ} (y : G → ZMod N) (hy : ∀ g h, y (g * h) = y g + y h) (σ : G) (q : ℕ) :
    y (σ ^ q) = q * y σ := by
  have h1 : y 1 = 0 := by
    have := hy 1 1
    rw [mul_one] at this
    exact left_eq_add.mp this
  induction q with
  | zero => simp [h1]
  | succ q ih => rw [pow_succ, hy, ih]; push_cast; ring
end GlobalTheory.NeedB.NormCob
