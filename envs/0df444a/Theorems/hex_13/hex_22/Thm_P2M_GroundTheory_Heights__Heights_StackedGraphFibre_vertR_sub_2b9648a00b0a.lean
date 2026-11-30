-- Prove2me | Theorems.hex_13.hex_22.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphFibre_vertR_sub_2b9648a00b0a
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphFibre_vertR_sub_2b9648a00b0a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:21.959782+00:00
-- url     : https://prove2.me/theorems/1322a19a-760c-5667-ba81-50813d17deb4
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Fibre vert R sub 2b9648a00b0a: P2 M Ground Theory Heights  Heights Stacked Graph Fibre vert R sub 2b9648a00b0a
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Fibre vert R sub 2b9648a00b0a construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Fibre vert R sub 2b9648a00b0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphFibre.lean#L37-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphFibre.lean#L37-L57

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_ab.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphFibre
variable {K' : Type} [Fintype K'] {ι : K' → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphFibre_vertR_sub_2b9648a00b0a (P : Ideal (MRing ι)) {n : ℕ} (L : Fin n → HermLine ι) (s₁ s₂ : MRing ι)
    (E : Ideal (MRing ι)) (hhor : ¬ IsHorizontal E)
    (hE : (divCycle P s₂ E : ℤ) = divCycle P s₁ E + 1)
    (hW : ∀ W, ¬ IsHorizontal W → W ≠ E → divCycle P s₂ W = divCycle P s₁ W) :
    vertR P L s₁ - vertR P L s₂ = -((geoNum n E (fun j => (L j).a) : ℝ) * Real.log (charOf E)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphFibre».«vertR_sub» := P2M_GroundTheory_Heights__Heights_StackedGraphFibre_vertR_sub_2b9648a00b0a
