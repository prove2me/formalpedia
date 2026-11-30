-- Prove2me | Theorems.hex_42.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjRegular_proof_85eb971859f8
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ProjRegular_proof_85eb971859f8
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T03:53:56.788972+00:00
-- url     : https://prove2.me/theorems/420497ff-2726-4747-9b4b-a67bdb71d8f7
-- title:
--   P2 M Ground Theory Heights  Heights Targets Proj Regular proof 85eb971859f8: P2 M Ground Theory Heights  Heights Targets Proj Regular proof 85eb971859f8
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Proj Regular proof 85eb971859f8 construction uses the P2 M Ground Theory Heights  Heights Targets Proj Regular proof 85eb971859f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PProjRegular.lean#L146-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PProjRegular.lean#L146-L169

import Mathlib
import Definitions.hex_d0.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeH
import Definitions.hex_41.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegular
import Definitions.hex_e1.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjRegular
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.Targets.ProjRegular
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)}
  {n : ℕ} {R : AnLogRes P J (n + 1)} (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))

theorem P2M_GroundTheory_Heights__Heights_Targets_ProjRegular_proof_85eb971859f8 : ProjRegular.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ProjRegular».«proof» := P2M_GroundTheory_Heights__Heights_Targets_ProjRegular_proof_85eb971859f8
