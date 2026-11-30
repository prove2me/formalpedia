-- Prove2me | solution 1 for GlobalTheory.T.hypercohomologyCoefficientMap_functorial_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:32:04.326861+00:00
-- url     : https://prove2.me/submissions/9537bbfc-d500-4ac8-87df-80851e99a798

import Mathlib
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyCoefficientMapFunctorialAdditive
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyCoefficientMapFunctorialAdditiveStatement
import Theorems.hex_6f.hex_32.Thm_GlobalTheory_EtC_PostFun_main
import Theorems.hex_90.hex_a8.Thm_GlobalTheory_EtC_ZcFun_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (K : Cx R) (n : ℤ), (∀ (F : Shv R) x, HK.post R K (𝟙 F) n x = x) ∧ (∀ {F G M : Shv R} (φ : F ⟶ G) (ψ : G ⟶ M) x, HK.post R K (φ ≫ ψ) n x = HK.post R K ψ n (HK.post R K φ n x)) ∧ (∀ {F G : Shv R} (φ ψ : F ⟶ G), HK.post R K (φ + ψ) n = HK.post R K φ n + HK.post R K ψ n) ∧ (∀ {F G : Shv R} (φ : F ⟶ G) (c : ℤ) x, HK.post R K (c • φ) n x = c • HK.post R K φ n x) ∧ ∀ {L : Cx R} (f : L ⟶ K) {F G : Shv R} (φ : F ⟶ G) x, HK.pull R f G n (HK.post R K φ n x) = HK.post R L φ n (HK.pull R f F n x) := by
  first | (exact @GlobalTheory.EtC.PostFun.main) | (exact GlobalTheory.EtC.PostFun.main) | (intros; apply GlobalTheory.EtC.PostFun.main  <;> assumption)
end _root_.GlobalTheory.T
