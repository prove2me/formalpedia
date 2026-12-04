-- Prove2me | Theorems.hex_02.hex_13.Thm_GlobalTheory_JSW_WhitModel_exists_psiN_ne_one
-- name    : GlobalTheory.JSW.WhitModel.exists_psiN_ne_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:38:09.363012+00:00
-- url     : https://prove2.me/theorems/02130bc5-5ade-50f2-afe3-ebabda02fd69
-- title:
--   Whit Model: exists psi N ne one
-- statement:
--   The Whit Model construction uses the exists psi N ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NAInterSupSSubset.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NAInterSupSSubset.lean#L59-L67

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.WhitModel
open GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.JSW.WhitModel.exists_psiN_ne_one : ∃ u ∈ NA E 2, psiN u ≠ 1 := by sorry
