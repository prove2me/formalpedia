-- Prove2me | Theorems.hex_44.hex_ec.Thm_P2M_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT__413d33f6585e
-- name    : P2M_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT__413d33f6585e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:00:37.956256+00:00
-- url     : https://prove2.me/theorems/44ec1058-ad60-41ed-98bb-20110cb94b14
-- title:
--   P2 M Ground Theory Automorphic Sobolev pderiv eq d T  413d33f6585e: P2 M Ground Theory Automorphic Sobolev pderiv eq d T  413d33f6585e
-- statement:
--   The P2 M Ground Theory Automorphic Sobolev pderiv eq d T  413d33f6585e construction uses the P2 M Ground Theory Automorphic Sobolev pderiv eq d T  413d33f6585e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L35-L35

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem P2M_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT__413d33f6585e (α : Fin n → ℕ) (f : 𝔼 → ℂ) : pderiv α f = dT (mdir α) f := by sorry

alias «GroundTheory».«Automorphic».«Sobolev».«pderiv_eq_dT'» := P2M_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT__413d33f6585e
