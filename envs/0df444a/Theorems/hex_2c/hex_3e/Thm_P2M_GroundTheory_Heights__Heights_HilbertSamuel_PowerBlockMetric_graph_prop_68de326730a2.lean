-- Prove2me | Theorems.hex_2c.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_graph_prop_68de326730a2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_graph_prop_68de326730a2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:02.159211+00:00
-- url     : https://prove2.me/theorems/2c3e70f2-51cb-5937-a01a-d9c0e895e8ea
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric graph prop 68de326730a2: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric graph prop 68de326730a2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric graph prop 68de326730a2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric graph prop 68de326730a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L426-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L426-L439

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_graph_prop_68de326730a2 {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m N : ℕ} {v : Fin N → Ω}
    (hv : ∀ j, v j ∈ chartLat y A.a m) (hgen : KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v)
    {z : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v))) :
    ∃ c : ℂ, ∀ j, z ⟨none, j⟩ = c * val y A m (v j) (basePart₂ z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«graph_prop» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_graph_prop_68de326730a2
