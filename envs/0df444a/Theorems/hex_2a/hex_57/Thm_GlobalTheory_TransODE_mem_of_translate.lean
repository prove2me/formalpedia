-- Prove2me | Theorems.hex_2a.hex_57.Thm_GlobalTheory_TransODE_mem_of_translate
-- name    : GlobalTheory.TransODE.mem_of_translate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:13:48.654498+00:00
-- url     : https://prove2.me/theorems/2a57b8c3-56e3-5ed2-bf38-cba0bb38f899
-- title:
--   Trans ODE: mem of translate
-- statement:
--   The Trans ODE construction uses the mem of translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimTranslationInvariant.lean#L28-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimTranslationInvariant.lean#L28-L93

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_df.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TransODE
open NormedSpace

theorem GlobalTheory.TransODE.mem_of_translate (G : Type) [Group G] (W : Submodule ℂ (G → ℂ)) (γ : ℝ → G)
    (hfin : FiniteDimensional ℂ W) (hγ : γ 0 = 1)
    (hder : ∀ ψ ∈ W, ∃ ψ' ∈ W, ∀ (g : G) (t : ℝ),
      HasDerivAt (fun τ : ℝ => ψ (γ τ * g)) (ψ' (γ t * g)) t) :
    ∀ ψ ∈ W, ∀ t : ℝ, (fun g => ψ (γ t * g)) ∈ W := by sorry
