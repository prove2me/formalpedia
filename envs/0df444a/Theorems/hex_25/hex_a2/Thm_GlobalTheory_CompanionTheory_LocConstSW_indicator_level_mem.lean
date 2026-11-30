-- Prove2me | Theorems.hex_25.hex_a2.Thm_GlobalTheory_CompanionTheory_LocConstSW_indicator_level_mem
-- name    : GlobalTheory.CompanionTheory.LocConstSW.indicator_level_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:44.338081+00:00
-- url     : https://prove2.me/theorems/25a26ef0-4596-4d67-8eb7-5b9086a7ed98
-- title:
--   Loc Const SW: indicator level mem
-- statement:
--   The Loc Const SW construction uses the indicator level mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocallyConstantSeparatingSubalgebra.lean#L9-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocallyConstantSeparatingSubalgebra.lean#L9-L54

import Mathlib
import Definitions.hex_86.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantSeparatingSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocConstSW
open Set Topology
variable {B : Type} [TopologicalSpace B]

theorem GlobalTheory.CompanionTheory.LocConstSW.indicator_level_mem [CompactSpace B] (V : Submodule ℂ (B → ℂ)) (h1 : (1 : B → ℂ) ∈ V)
    (hmul : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ V) {f : B → ℂ} (hf : f ∈ V)
    (hlc : IsLocallyConstant f) (v : ℂ) :
    ({x | f x = v} : Set B).indicator (1 : B → ℂ) ∈ V := by sorry
