-- Prove2me | Theorems.hex_19.hex_46.Thm_GlobalTheory_FinGL_RootExchange_finrank_eig_conj
-- name    : GlobalTheory.FinGL.RootExchange.finrank_eig_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:52.853917+00:00
-- url     : https://prove2.me/theorems/1946c5d5-3d7c-52ec-b19a-623654c78215
-- title:
--   Root Exchange: finrank eig conj
-- statement:
--   The Root Exchange construction uses the finrank eig conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L95-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L95-L119

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.FinGL.RootExchange.finrank_eig_conj (τ : Representation ℂ G V) (S T : Set G) (χ χ' : G → ℂ) (w : G)
    (hS : ∀ g, g ∈ T ↔ w⁻¹ * g * w ∈ S) (hχ : ∀ g, χ (w⁻¹ * g * w) = χ' g) :
    finrank ℂ (eig τ S χ) = finrank ℂ (eig τ T χ') := by sorry
