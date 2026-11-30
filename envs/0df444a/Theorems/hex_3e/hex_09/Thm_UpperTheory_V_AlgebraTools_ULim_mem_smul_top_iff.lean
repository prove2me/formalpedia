-- Prove2me | Theorems.hex_3e.hex_09.Thm_UpperTheory_V_AlgebraTools_ULim_mem_smul_top_iff
-- name    : UpperTheory.V.AlgebraTools.ULim.mem_smul_top_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:33:12.726911+00:00
-- url     : https://prove2.me/theorems/3e09ee5e-d890-4d99-a873-306a4384becd
-- title:
--   ULim: mem smul top iff
-- statement:
--   The ULim construction uses the mem smul top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ULimKer.lean#L21-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ULimKer.lean#L21-L70

import Mathlib
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_41.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_Imports
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ULimKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct

theorem UpperTheory.V.AlgebraTools.ULim.mem_smul_top_iff :
    ∀ (R : Type) [CommRing R] (F : Filter ℕ), F ≤ atTop → ∀ (I : ℕ → Ideal R) (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (a : Ideal R), a.FG → Antitone I →
      ∀ p : ∀ i, M i, ULim.mk F I M p ∈ (a • ⊤ : Submodule R (ULim F I M)) ↔
        ∀ j, ∀ᶠ N in F, p N ∈ ((a ⊔ I j) • ⊤ : Submodule R (M N)) := by sorry
