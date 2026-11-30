-- Prove2me | Theorems.hex_06.hex_d7.Thm_Formalism_MainNotions_DIV_Inh_mem_ydOf
-- name    : Formalism.MainNotions.DIV.Inh.mem_ydOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:23:46.379078+00:00
-- url     : https://prove2.me/theorems/06d74104-bc1d-54dd-ba8c-b0a242740d81
-- title:
--   Inh: mem yd Of
-- statement:
--   The Inh construction uses the mem yd Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L20-L27

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces

theorem Formalism.MainNotions.DIV.Inh.mem_ydOf (f : ℕ → ℕ) (hf : Antitone f) (N r c : ℕ) : (r, c) ∈ ydOf f hf N ↔ r < N ∧ c < f r := by sorry
