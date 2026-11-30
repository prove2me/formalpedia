-- Prove2me | Theorems.hex_42.hex_17.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_span_bijective_second_basis_9dcafcc002ff
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_span_bijective_second_basis_9dcafcc002ff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:54:15.630807+00:00
-- url     : https://prove2.me/theorems/421745b6-5329-4f0e-bbe9-9e1b3fd5f130
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles quotient span bijective second basis 9dcafcc002ff: P2 M Ground Theory Heights  Heights Flag Bundles quotient span bijective second basis 9dcafcc002ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles quotient span bijective second basis 9dcafcc002ff construction uses the P2 M Ground Theory Heights  Heights Flag Bundles quotient span bijective second basis 9dcafcc002ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSectionLocalEquation.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSectionLocalEquation.lean#L9-L30

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_73.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSectionLocalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Submodule

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_span_bijective_second_basis_9dcafcc002ff {R : Type} [CommRing R] (v : Fin 2 → R) (hv : v 0 = 1) :
    Function.Bijective (fun r : R => r • (span R {v}).mkQ (eps R 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«quotient_span_bijective_second_basis» := P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_span_bijective_second_basis_9dcafcc002ff
