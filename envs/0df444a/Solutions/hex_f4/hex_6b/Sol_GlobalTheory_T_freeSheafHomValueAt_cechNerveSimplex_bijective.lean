-- Prove2me | solution 1 for GlobalTheory.T.freeSheafHomValueAt_cechNerveSimplex_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T14:59:39.629704+00:00
-- url     : https://prove2.me/submissions/f124bae2-c516-4a11-9de8-38f8127c551e

import Mathlib
import Definitions.hex_3f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeSheafHomValueAtCechNerveSimplexBijective
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeSheafHomValueAtCechNerveSimplexBijectiveStatement
import Theorems.hex_e4.hex_ea.Thm_GlobalTheory_EtC_CechPts_main
import Theorems.hex_4d.hex_df.Thm_GlobalTheory_EtC_FreeHom_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (Y X : Scheme.{0}) (f : Y ⟶ X) (k : ℕ) (Z : Scheme.{0}) (x : Z ⟶ X) (y : Fin (k + 1) → (Z ⟶ Y)) (h : ∀ i, y i ≫ f = x), IsLimit (WidePullbackCone.mk (f := fun _ : Fin (k + 1) => f) x y h) → Function.Bijective (fun s : (free R).obj ((cech f).obj (op (SimplexCategory.mk (k)))) ⟶ F => val s Z (cechPt f k x y h)) := by
  first | exact @GlobalTheory.EtC.CechPts.main | exact GlobalTheory.EtC.CechPts.main | (intros; apply GlobalTheory.EtC.CechPts.main <;> assumption)
end _root_.GlobalTheory.T
