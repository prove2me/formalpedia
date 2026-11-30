-- Prove2me | Theorems.hex_1b.hex_35.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_eq_23a6e8825fc6
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_eq_23a6e8825fc6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:51:27.982354+00:00
-- url     : https://prove2.me/theorems/1b3577f0-bf52-5179-90bc-bc79a9da4a1a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo patch Map eq 23a6e8825fc6: P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo patch Map eq 23a6e8825fc6
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo patch Map eq 23a6e8825fc6 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo patch Map eq 23a6e8825fc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L45-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L45-L69

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_24.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (IsCompatChart)
open GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_eq_23a6e8825fc6 {P : Ideal (MRing ι)} {n : ℕ} (M : CxModel P n)
    (Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (ψ : OpenPartialHomeomorph M.Xc (Fin n → ℂ)) (s : M.Xc → (Σ k, ι k) → ℂ)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) {x' : M.Xc} (hzx : M.proj z = x')
    (hsrc : x' ∈ ψ.source) (hs : s x' ∈ mcPts P ∧ M.proj (s x') = x') {y : Fin n → ℂ}
    (hQ : Q (segre z) = Fin.cons 1 y) :
    Q (segre (s (ψ.symm (ψ x')))) 0 ≠ 0 ∧ patchMap Q ψ s (ψ x') = y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«SheetChartHolo».«patchMap_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_eq_23a6e8825fc6
