-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.convexOn_lpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:28:18.525679+00:00
-- url     : https://prove2.me/submissions/c0b1462f-b078-4548-a610-4b3482ccdddc

import Definitions.hex_60.hex_d2.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PrimalOptimality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_f9.hex_df.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelConvexity
import Theorems.hex_d7.hex_57.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_add_le
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 1 ≤ p) {d : ℕ} :
    ConvexOn ℝ Set.univ (lpNorm p : Point d → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have htri := lpNorm_add_le hp (a • x) (b • y)
  have hsa := O3.Stage2RouteC.lpNorm_smul hp a x
  have hsb := O3.Stage2RouteC.lpNorm_smul hp b y
  change O3.lpNorm p (a • x + b • y) ≤
    O3.lpNorm p (a • x) + O3.lpNorm p (b • y) at htri
  change O3.lpNorm p (a • x + b • y) ≤
    a * O3.lpNorm p x + b * O3.lpNorm p y
  rw [hsa, hsb, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  exact htri
end V7.Stage5AboveTwoLowerS5A2Envelope
