-- Prove2me | Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_PtsPosPartLocal_nrm_mem_fibre_55d042252cc5
-- name    : P2M_GroundTheory_Heights__Heights_PtsPosPartLocal_nrm_mem_fibre_55d042252cc5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T04:16:34.828307+00:00
-- url     : https://prove2.me/theorems/23d82a18-6a8e-4aa7-a8c3-ae914f105e39
-- title:
--   P2 M Ground Theory Heights  Heights Pts Pos Part Local nrm mem fibre 55d042252cc5: P2 M Ground Theory Heights  Heights Pts Pos Part Local nrm mem fibre 55d042252cc5
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Pos Part Local nrm mem fibre 55d042252cc5 construction uses the P2 M Ground Theory Heights  Heights Pts Pos Part Local nrm mem fibre 55d042252cc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsPosPartLocal.lean#L161-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsPosPartLocal.lean#L161-L175

import Mathlib
import Definitions.hex_cb.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeF
import Definitions.hex_3f.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsPosPartLocal
import Definitions.hex_02.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsPosPartLocal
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsPosPartLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ}
variable {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}

theorem P2M_GroundTheory_Heights__Heights_PtsPosPartLocal_nrm_mem_fibre_55d042252cc5 {P : Ideal (MRing ι)} (hPh : IsMultiHomogIdeal P) (k0 : K)
    {z' : (Σ k, ι k) → ℂ} (hz' : z' ∈ mcPts P) (h0 : Ψ (segre z') 0 ≠ 0) :
    nrm Ψ (segre z') ∈ fibre P Ψ (crd Ψ (segre z')) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsPosPartLocal».«nrm_mem_fibre» := P2M_GroundTheory_Heights__Heights_PtsPosPartLocal_nrm_mem_fibre_55d042252cc5
