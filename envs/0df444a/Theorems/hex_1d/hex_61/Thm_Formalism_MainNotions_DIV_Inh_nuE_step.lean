-- Prove2me | Theorems.hex_1d.hex_61.Thm_Formalism_MainNotions_DIV_Inh_nuE_step
-- name    : Formalism.MainNotions.DIV.Inh.nuE_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:24:04.776002+00:00
-- url     : https://prove2.me/theorems/1d61dee0-597f-58be-adf6-015ba94811de
-- title:
--   Inh: nu E step
-- statement:
--   The Inh construction uses the nu E step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L86-L92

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
variable (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)

theorem Formalism.MainNotions.DIV.Inh.nuE_step (a : ℕ) (h : a + 1 < D.R.m) : (D.R.t : ℚ) + 3 ≤ nuE D τ (a + 1) - nuE D τ a := by sorry
