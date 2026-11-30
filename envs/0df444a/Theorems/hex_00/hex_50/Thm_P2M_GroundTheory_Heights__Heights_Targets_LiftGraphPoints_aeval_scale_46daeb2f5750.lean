-- Prove2me | Theorems.hex_00.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_scale_46daeb2f5750
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_scale_46daeb2f5750
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:25.583755+00:00
-- url     : https://prove2.me/theorems/00500860-7a69-5612-b688-2119b6629ed8
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval scale 46daeb2f5750: P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval scale 46daeb2f5750
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval scale 46daeb2f5750 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval scale 46daeb2f5750 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L20-L34

import Mathlib
import Definitions.hex_eb.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphPoints
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_f3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftGraphPoints
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_scale_46daeb2f5750 {S : Type} [CommRing S] {g : MRing ι} {a : K → ℕ} (hg : IsMultiHomog g a)
    (t : K → S) (x z : (Σ k, ι k) → S) (hz : ∀ p, z p = t p.1 * x p) :
    aeval z g = (∏ k, t k ^ a k) * aeval x g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphPoints».«aeval_scale» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_scale_46daeb2f5750
