-- Prove2me | solution 1 for GlobalTheory.AbsDifferent.smallIdeal_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:05:31.164026+00:00
-- url     : https://prove2.me/submissions/34441781-1a55-436b-805c-c4defc677b1c

import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBound
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_AbsDifferent_mem_smallIdeal
import Theorems.hex_f1.hex_0a.Thm_GlobalTheory_AbsDifferent_abs_eq_one_of_not_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.AbsDifferent
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {w : AbsoluteValue K ℝ}
variable (hw : IsNonarchimedean w) (φ : E →+* K)
namespace GlobalTheory.AbsDifferent
theorem _root_.solution : (smallIdeal hw φ).IsPrime where
  ne_top' := fun h => by
    have h1 : (1 : 𝓞 E) ∈ smallIdeal hw φ := h ▸ Submodule.mem_top
    rw [mem_smallIdeal, map_one, map_one, map_one] at h1
    exact lt_irrefl _ h1
  mem_or_mem' := by
    intro x y hxy
    by_contra hc
    push_neg at hc
    rw [mem_smallIdeal, map_mul, map_mul, map_mul, abs_eq_one_of_not_mem hw φ hc.1,
      abs_eq_one_of_not_mem hw φ hc.2, mul_one] at hxy
    exact lt_irrefl _ hxy
end GlobalTheory.AbsDifferent
