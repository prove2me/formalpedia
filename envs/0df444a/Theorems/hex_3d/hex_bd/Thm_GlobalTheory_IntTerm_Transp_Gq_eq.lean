-- Prove2me | Theorems.hex_3d.hex_bd.Thm_GlobalTheory_IntTerm_Transp_Gq_eq
-- name    : GlobalTheory.IntTerm.Transp.Gq_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:22:02.869517+00:00
-- url     : https://prove2.me/theorems/3dbdfadc-b634-54df-810a-1cc15dd77da6
-- title:
--   Transp: Gq eq
-- statement:
--   The Transp construction uses the Gq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L300-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L300-L303

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}

theorem GlobalTheory.IntTerm.Transp.Gq_eq (h : Transp σ J P Λ A Λ' B) (T T' : E) :
    Gq σ T T' (pairM σ J B P) = Gq σ T T' (pairM σ J A P) := by sorry
