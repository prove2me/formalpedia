-- Prove2me | Theorems.hex_1f.hex_c1.Thm_GlobalTheory_CompanionTheory_NilChangeVar_two_mem
-- name    : GlobalTheory.CompanionTheory.NilChangeVar.two_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:04.957154+00:00
-- url     : https://prove2.me/theorems/1fc15eba-f539-5377-a7f7-b95f18b52fd4
-- title:
--   Nil Change Var: two mem
-- statement:
--   The Nil Change Var construction uses the two mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L318-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L318-L320

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Theorems.hex_23.hex_16.Thm_Formalism_FrobeniusOrbits_Decomp_two_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilChangeVar
variable {n : ℕ}
local notation "cj" => (starRingEnd ℂ)
local notation "Mx" => Matrix (Fin n) (Fin n) ℂ
variable {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.CompanionTheory.NilChangeVar.two_mem (hle : W₁ ≤ W₂) {A : Mx} (hA : ∀ y, A *ᵥ y ∈ W₁) (hA' : ∀ y ∈ W₂, A *ᵥ y = 0) :
    A ∈ nilrad W₁ W₂ := by sorry
