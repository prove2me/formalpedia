-- Prove2me | solution 1 for GlobalTheory.T.exists_intersectionForm_picard_doubleSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:11:18.250471+00:00
-- url     : https://prove2.me/submissions/10a3359b-21ae-4ee8-b4bd-3bf7d147baf0

import Mathlib
import Definitions.hex_b0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntersectionFormPicardDoubleSpace
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_27.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntersectionFormPicardDoubleSpaceStatement
import Theorems.hex_31.hex_98.Thm_GlobalTheory_FlagPush_exists_interForm_dbl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (Y : Var F) (W : Dbl Y), W.Small → ∃ T : MultilinearMap ℤ (fun _ : Fin (Y.dim + 1) => Pic W.Z) ℤ, (∀ (σ : Equiv.Perm (Fin (Y.dim + 1))) (y : Fin (Y.dim + 1) → Pic W.Z), T (y ∘ σ) = T y) ∧ ∀ y : Fin (Y.dim + 1) → CartierDiv W.Z, T (fun i => toPic (y i)) = W.num y := by
  first | exact @GlobalTheory.FlagPush.exists_interForm_dbl | exact GlobalTheory.FlagPush.exists_interForm_dbl | (intros; apply GlobalTheory.FlagPush.exists_interForm_dbl <;> assumption)
end _root_.GlobalTheory.T
