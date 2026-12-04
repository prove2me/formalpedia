-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Data.MulBound.mulBoundAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:40:22.329682+00:00
-- url     : https://prove2.me/submissions/f9e091df-315f-4ccb-a28a-03b5211ad22f

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_16.hex_16.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt
import Definitions.hex_9f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtOfNotIsReal
import Theorems.hex_55.hex_c3.Thm_GlobalTheory_HilbertSamuel_Data_MulBound_mulBoundAt_of_not_isReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ChowHt GlobalTheory.HermTools
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Data
variable {X : Data F} {β : (F →+* ℂ) → ℝ}
namespace GlobalTheory.HilbertSamuel.Data
namespace MulBound
theorem _root_.solution [IsTotallyComplex F] (h : X.MulBound β) (σ : F →+* ℂ) : X.MulBoundAt σ (β σ) :=
  h.mulBoundAt_of_not_isReal (IsTotallyComplex.complexEmbedding_not_isReal σ)
end MulBound
end GlobalTheory.HilbertSamuel.Data
