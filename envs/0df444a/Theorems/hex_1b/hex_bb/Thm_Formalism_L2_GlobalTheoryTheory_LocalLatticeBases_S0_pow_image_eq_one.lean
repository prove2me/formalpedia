-- Prove2me | Theorems.hex_1b.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_pow_image_eq_one
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.pow_image_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:50:24.179143+00:00
-- url     : https://prove2.me/theorems/1bbb7a09-9115-53f5-8edc-68544579b2dd
-- title:
--   S0: pow image eq one
-- statement:
--   The S0 construction uses the pow image eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/EqOneOfCoprimeTorsionTwoPrimes.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/EqOneOfCoprimeTorsionTwoPrimes.lean#L28-L30

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_52.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_EqOneOfCoprimeTorsionTwoPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.pow_image_eq_one {H A B : Type} [Group H] [Group A] [Group B] (ψ : A →* B) (ι : H →* A) (z yy : A) (γ : H)
    (hz : ∀ j : ℕ, z ^ j = yy⁻¹ * ι (γ ^ j) * yy) (j N : ℕ) (h : (γ ^ j) ^ N = 1) : (ψ (z ^ j)) ^ N = 1 := by sorry
