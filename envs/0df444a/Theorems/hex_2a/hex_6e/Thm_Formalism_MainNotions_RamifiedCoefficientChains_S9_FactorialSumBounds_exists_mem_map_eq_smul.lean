-- Prove2me | Theorems.hex_2a.hex_6e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_exists_mem_map_eq_smul
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.exists_mem_map_eq_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:57.131989+00:00
-- url     : https://prove2.me/theorems/2a6e1b73-299e-52d8-9a25-b45223761a23
-- title:
--   Factorial Sum Bounds: exists mem map eq smul
-- statement:
--   The Factorial Sum Bounds construction uses the exists mem map eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsMemMapEqSmul.lean#L60-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsMemMapEqSmul.lean#L60-L76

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.exists_mem_map_eq_smul (f : M₁ →ₗ[O] M₂) (d₁ : M₁ →ₗ[O] M₁) (d₂ : M₂ →ₗ[O] M₂)
    (hf : ∀ y, f (d₁ y) = d₂ (f y)) (N₁ : Submodule O M₁) (hN : ∀ y ∈ N₁, d₁ y ∈ N₁)
    (P₁ P₂ : O[X]) (e : O) (he : C e ∈ Ideal.span ({P₁, P₂} : Set O[X])) (x : M₂)
    (h₁ : ∃ y ∈ N₁, f y = aeval d₂ P₁ x) (h₂ : ∃ y ∈ N₁, f y = aeval d₂ P₂ x) :
    ∃ y ∈ N₁, f y = e • x := by sorry
