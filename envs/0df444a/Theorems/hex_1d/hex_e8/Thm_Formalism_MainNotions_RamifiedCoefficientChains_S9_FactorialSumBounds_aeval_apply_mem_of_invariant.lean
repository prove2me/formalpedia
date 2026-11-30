-- Prove2me | Theorems.hex_1d.hex_e8.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_aeval_apply_mem_of_invariant
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.aeval_apply_mem_of_invariant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:42.699365+00:00
-- url     : https://prove2.me/theorems/1de8bedd-f9d0-44ac-b4ea-1ae86ab5dadd
-- title:
--   Factorial Sum Bounds: aeval apply mem of invariant
-- statement:
--   The Factorial Sum Bounds construction uses the aeval apply mem of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsMemMapEqSmul.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsMemMapEqSmul.lean#L45-L51

import Mathlib
import Definitions.hex_1a.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsMemMapEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
open Polynomial
variable {O M₁ M₂ : Type*} [CommRing O] [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂]
  [Module O M₂]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.aeval_apply_mem_of_invariant (N : Submodule O M₁) (d : M₁ →ₗ[O] M₁) (hN : ∀ y ∈ N, d y ∈ N)
    (P : O[X]) {y : M₁} (hy : y ∈ N) : aeval d P y ∈ N := by sorry
