-- Prove2me | Theorems.hex_30.hex_df.Thm_P2M_CoverDenseAlt_Rename__out_eq_2208c1f4a791
-- name    : P2M_CoverDenseAlt_Rename__out_eq_2208c1f4a791
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:34:26.36672+00:00
-- url     : https://prove2.me/theorems/30dfbdb3-3e79-5d93-996c-a5df7a06d87e
-- title:
--   P2 M Cover Dense Alt Rename  out eq 2208c1f4a791: P2 M Cover Dense Alt Rename  out eq 2208c1f4a791
-- statement:
--   The P2 M Cover Dense Alt Rename  out eq 2208c1f4a791 construction uses the P2 M Cover Dense Alt Rename  out eq 2208c1f4a791 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L183-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L183-L190

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)

theorem P2M_CoverDenseAlt_Rename__out_eq_2208c1f4a791 (V : Ideal (MRing ι)) (g : ((Σ k, ι k) → ℂ) → ℝ)
    (hg : ∀ (c : K → ℂ) (z : (Σ k, ι k) → ℂ), (∀ k, c k ≠ 0) → z ∈ mcPts V → g (fun p => c p.1 * z p) = g z)
    (z : mcPts V) : g (Quot.out (Quot.mk _ z : projPts V) : mcPts V) = g z := by sorry

alias «CoverDenseAlt».«Rename₂».«out_eq» := P2M_CoverDenseAlt_Rename__out_eq_2208c1f4a791
