-- Prove2me | solution 1 for GlobalTheory.T.trdeg_le_succ_of_embedding_ratFunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:11:17.514876+00:00
-- url     : https://prove2.me/submissions/569c4ed7-800d-499b-a870-a8e9ddc23240

import Mathlib
import Definitions.hex_d2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegLeSuccOfEmbeddingRatFunc
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegLeSuccOfEmbeddingRatFuncStatement
import Theorems.hex_b2.hex_c3.Thm_GlobalTheory_FlagPush_trdeg_le_succ_of_ratFunc
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
theorem _root_.solution : ∀ (F k L : Type) [Field F] [Field k] [Field L] [Algebra F k] [Algebra F L] (α : k →+* L) (j : L →+* RatFunc k) (d : ℕ), α.comp (algebraMap F k) = algebraMap F L → j.comp α = algebraMap k (RatFunc k) → Algebra.trdeg F k = d → Algebra.trdeg F L ≤ (d + 1 : ℕ) := by
  first | exact @GlobalTheory.FlagPush.trdeg_le_succ_of_ratFunc | exact GlobalTheory.FlagPush.trdeg_le_succ_of_ratFunc | (intros; apply GlobalTheory.FlagPush.trdeg_le_succ_of_ratFunc <;> assumption)
end _root_.GlobalTheory.T
