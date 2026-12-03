-- Prove2me | Theorems.hex_0e.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Inter_mCoordIdeal_eq_ker_multiConeMap_c9e92bf969a0
-- name    : P2M_GroundTheory_Heights__Heights_Inter_mCoordIdeal_eq_ker_multiConeMap_c9e92bf969a0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:00:52.685245+00:00
-- url     : https://prove2.me/theorems/0eba76ac-3b06-5404-9f58-c11fa9430703
-- title:
--   P2 M Ground Theory Heights  Heights Inter m Coord Ideal eq ker multi Cone Map c9e92bf969a0: P2 M Ground Theory Heights  Heights Inter m Coord Ideal eq ker multi Cone Map c9e92bf969a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter m Coord Ideal eq ker multi Cone Map c9e92bf969a0 construction uses the P2 M Ground Theory Heights  Heights Inter m Coord Ideal eq ker multi Cone Map c9e92bf969a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PWWArithVar.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PWWArithVar.lean#L25-L31

import Mathlib
import Definitions.hex_bb.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StBaseRatioBasis
import Definitions.hex_09.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StChartDetRatio
import Definitions.hex_56.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StChartDualRational
import Definitions.hex_57.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StWWRatioBasis
import Definitions.hex_e9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StDiagRatioBasis
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_b4.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PWWArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Inter_mCoordIdeal_eq_ker_multiConeMap_c9e92bf969a0 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {Φ : Type} [Field Φ] (c : (Σ k, ι k) → Φ) : mCoordIdeal c = RingHom.ker (T.multiConeMap c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«mCoordIdeal_eq_ker_multiConeMap» := P2M_GroundTheory_Heights__Heights_Inter_mCoordIdeal_eq_ker_multiConeMap_c9e92bf969a0
