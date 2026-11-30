-- Prove2me | Theorems.hex_0f.hex_1b.Thm_UpperTheory_V_Chr_layerLevel
-- name    : UpperTheory.V.Chr.layerLevel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:50.543968+00:00
-- url     : https://prove2.me/theorems/0f1ba530-4443-58be-9cfe-d00ae0037e4f
-- title:
--   Chr: layer Level
-- statement:
--   The Chr construction uses the layer Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/LayerLevel.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/LayerLevel.lean#L17-L44

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_c7.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevChange
import Definitions.hex_bb.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LayerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr

theorem UpperTheory.V.Chr.layerLevel :
    ∀ (A : AbF) (l j : ℕ), l.Prime → ∀ (L₀ : Type) [Field L₀] [NumberField L₀] (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L₀ L₁],
          IsAbField A L₀ → IsLayer l j L₀ L₁ → ∃ (N : ℕ) (_ : NeZero N) (H : Subgroup (ZMod N)ˣ), HasLevel L₁ N H := by sorry
