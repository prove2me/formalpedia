-- Prove2me | solution 1 for GlobalTheory.T.isAlmostLowerTriangular_of_shear_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:17:10.549397+00:00
-- url     : https://prove2.me/submissions/f978a118-7290-43cf-8c13-8584fba41150

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlmostLowerTriangularOfShearParabolic
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlmostLowerTriangularOfShearParabolicStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_FlagPush_almostLow_of_shear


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
theorem _root_.solution : ∀ (ι : Type) (m : ι → ℕ) (τ : ι) (a b : Fin (m τ)), (b : ℕ) = a + 1 → ∀ (L K : Type) [Field L] [Field K] (j : L →+* K) (t : K), t ≠ 0 → ∀ C : Mat m L, Par m ⊤ (shear τ a b t * C.map j) → AlmostLow τ a b C := by
  first | exact @GlobalTheory.FlagPush.almostLow_of_shear | exact GlobalTheory.FlagPush.almostLow_of_shear | (intros; apply GlobalTheory.FlagPush.almostLow_of_shear <;> assumption)
end _root_.GlobalTheory.T
