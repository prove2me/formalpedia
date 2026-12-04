-- Prove2me | Theorems.hex_40.hex_fb.Thm_P2M_GroundTheory_ProfCoh_kummerRes__apply_ffbee7f3a77d
-- name    : P2M_GroundTheory_ProfCoh_kummerRes__apply_ffbee7f3a77d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:17.812176+00:00
-- url     : https://prove2.me/theorems/40fbefab-37ec-548b-b83a-887816ac7072
-- title:
--   P2 M Ground Theory Prof Coh kummer Res  apply ffbee7f3a77d: P2 M Ground Theory Prof Coh kummer Res  apply ffbee7f3a77d
-- statement:
--   The P2 M Ground Theory Prof Coh kummer Res  apply ffbee7f3a77d construction uses the P2 M Ground Theory Prof Coh kummer Res  apply ffbee7f3a77d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L43-L45

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {n : ℕ} {f : T ⟶ O} {w : f ≫ (n • 𝟙 O) = 0} (hS : (ShortComplex.mk f (n • 𝟙 O) w).ShortExact)

theorem P2M_GroundTheory_ProfCoh_kummerRes__apply_ffbee7f3a77d (i : ℕ) (y : cohomology (Rep.res N.subtype O) i) :
    kummerResδ N hS i y = (δ (shortExact_map_res N hS) i (i + 1) rfl).hom y := by sorry

alias «GroundTheory».«ProfCoh».«kummerResδ_apply» := P2M_GroundTheory_ProfCoh_kummerRes__apply_ffbee7f3a77d
