-- Prove2me | Theorems.hex_05.hex_a0.Thm_GlobalTheory_AdelicSvN_closure_gens_symp
-- name    : GlobalTheory.AdelicSvN.closure_gens_symp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:47:10.227874+00:00
-- url     : https://prove2.me/theorems/05a0578e-8258-5966-bc25-615a2f6d3379
-- title:
--   Adelic Sv N: closure gens symp
-- statement:
--   The Adelic Sv N construction uses the closure gens symp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesForm.lean#L55-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesForm.lean#L55-L75

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.AdelicSvN

theorem GlobalTheory.AdelicSvN.closure_gens_symp (F : Type) [Field F] (κ : Type) [Fintype κ] [DecidableEq κ]
    (g : Matrix (κ ⊕ κ) (κ ⊕ κ) F) (hg : g ∈ Submonoid.closure (gens F κ)) :
    (∀ v w : κ ⊕ κ → F, ((g *ᵥ v) ∘ Sum.inl) ⬝ᵥ ((g *ᵥ w) ∘ Sum.inr) - ((g *ᵥ w) ∘ Sum.inl) ⬝ᵥ ((g *ᵥ v) ∘ Sum.inr) =
      (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr) - (w ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr)) ∧ Function.Surjective fun v : κ ⊕ κ → F => g *ᵥ v := by sorry
