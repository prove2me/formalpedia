-- Prove2me | solution 1 for GlobalTheory.LatDom.eq_of_nrm_dir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:13:57.742599+00:00
-- url     : https://prove2.me/submissions/0a9c0f48-1b8a-42f9-8818-ff15977363c6

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution {x y : MatInf E j} (h : nrm x = nrm y) (h' : dir x = dir y) : x = y := by
  have h1 := (measurableEmbedding_embeddingReal (InfinitePlace E → Fin j → Fin j → ℂ)).injective h'
  by_cases h0 : nrm x = 0
  · have hx : (show InfinitePlace E → Fin j → Fin j → ℂ from x) = 0 := norm_eq_zero.1 h0
    have hy : (show InfinitePlace E → Fin j → Fin j → ℂ from y) = 0 := norm_eq_zero.1 (h.symm.trans h0)
    exact hx.trans hy.symm
  · rw [← h] at h1
    funext w a b
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero h0)) (congrFun (congrFun (congrFun h1 w) a) b)
end GlobalTheory.LatDom
