-- Prove2me | Theorems.hex_3f.hex_02.Thm_GlobalTheory_coef_acyclic_of_two_sections
-- name    : GlobalTheory.coef_acyclic_of_two_sections
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:32:28.264267+00:00
-- url     : https://prove2.me/theorems/3f02172b-22d6-5d2a-8ee1-efab2232dbc1
-- title:
--   Global Theory: coef acyclic of two sections
-- statement:
--   The Global Theory construction uses the coef acyclic of two sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientsAcyclicOfTwoSectionsRetraction.lean#L10-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientsAcyclicOfTwoSectionsRetraction.lean#L10-L74

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_34.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientsAcyclicOfTwoSectionsRetraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory

theorem GlobalTheory.coef_acyclic_of_two_sections (C : Type 1) [Category.{0} C] (M : Coef C) (S : C ⥤ C) (u v : 𝟭 C ⟶ S)
    (r : ∀ T, M.obj (S.obj T) →+ M.obj T)
    (hr : ∀ (T T' : C) (φ : T ⟶ T') x, r T' (M.map (S.map φ) x) = M.map φ (r T x))
    (hu : ∀ T x, r T (M.map (u.app T) x) = 0) (hv : ∀ T x, r T (M.map (v.app T) x) = x) :
    M.Ac0 ∧ M.Ac1 ∧ M.Ac2 := by sorry
