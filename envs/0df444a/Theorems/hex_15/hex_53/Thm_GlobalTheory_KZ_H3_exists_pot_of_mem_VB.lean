-- Prove2me | Theorems.hex_15.hex_53.Thm_GlobalTheory_KZ_H3_exists_pot_of_mem_VB
-- name    : GlobalTheory.KZ.H3.exists_pot_of_mem_VB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:54.552828+00:00
-- url     : https://prove2.me/theorems/15536ec0-46d2-454f-ae29-7ded9dacf8b8
-- title:
--   H3: exists pot of mem VB
-- statement:
--   The H3 construction uses the exists pot of mem VB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEichlerShimuraPotentialOfMemVB.lean#L28-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEichlerShimuraPotentialOfMemVB.lean#L28-L63

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraPotentialOfMemVB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3

theorem GlobalTheory.KZ.H3.exists_pot_of_mem_VB : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (N l w : ℕ)
    [Fact l.Prime] {E : Type} [Field E] [Algebra ℤ_[l] E],
    (∀ b ∈ X.BSet N l w, ∃ F ∈ Pot ℤ_[l] w (Gam N l), H3.Rel X l b F) →
      ∀ x ∈ X.VB N l w E, ∃ G ∈ Pot E w (Gam N l), (x, G) ∈ H3.abelian₂ X l E := by sorry
