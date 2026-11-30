-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PathCoef.leftRule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:28:56.546542+00:00
-- url     : https://prove2.me/submissions/8e224323-2fc1-4113-8a66-4b1dd57af514

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_b9.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_InvMulSelfOfMemIndefiniteUnitary
import Definitions.hex_41.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentLeftRule
import Theorems.hex_04.hex_0f.Thm_GlobalTheory_CompanionTheory_PathCoef_left_path
import Theorems.hex_a0.hex_fb.Thm_GlobalTheory_CompanionTheory_PathCoef_left_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PathCoef
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PathCoef
theorem _root_.solution : CompanionTheory.RgExh.Dec.N.LeftRule := by
  intro n ε H _ _ _ σ D E hK χ ss hσ i
  exact left_path ss ⟨D, E, hK.gl⟩ χ (fun ξ : D => baseCoef σ D (ξ : H)) (fun ξ => left_base hσ hK ξ) i
end GlobalTheory.CompanionTheory.PathCoef
