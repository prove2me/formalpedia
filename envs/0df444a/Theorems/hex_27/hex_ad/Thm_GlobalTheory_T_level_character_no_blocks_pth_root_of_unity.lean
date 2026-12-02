-- Prove2me | Theorems.hex_27.hex_ad.Thm_GlobalTheory_T_level_character_no_blocks_pth_root_of_unity
-- name    : GlobalTheory.T.level_character_no_blocks_pth_root_of_unity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:12:36.220089+00:00
-- url     : https://prove2.me/theorems/27adb6e7-85e4-51a1-8aba-0bbf97e71103
-- title:
--   T: level character no blocks pth root of unity
-- statement:
--   The T construction uses the level character no blocks pth root of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelCharacterNoBlocksPthRootOfUnityStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelCharacterNoBlocksPthRootOfUnityStatement.lean#L9-L10

import Mathlib
import Definitions.hex_70.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelCharacterNoBlocksPthRootOfUnity
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_39.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelCharacterNoBlocksPthRootOfUnityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.level_character_no_blocks_pth_root_of_unity : ∀ (k K : Type) [Field k] [Field K] (s : K →+* ℂ) (p : ℕ), p.Prime → (p : k) = 0 → (∃ ζ : K, IsPrimitiveRoot ζ p) → ∀ (n : ℕ) (ψ : AddChar k ℂ) (χ : ℕ → MulChar k ℂ) (a t skip : ℕ) (M : Matrix (Fin n) (Fin n) k), (∃ r : K, s r = lamJ ψ χ a t 0 skip M) ∧ lamJ ψ χ a t 0 skip M ^ p = 1 := by sorry
