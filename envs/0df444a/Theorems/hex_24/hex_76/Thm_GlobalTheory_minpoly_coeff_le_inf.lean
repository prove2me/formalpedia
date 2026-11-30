-- Prove2me | Theorems.hex_24.hex_76.Thm_GlobalTheory_minpoly_coeff_le_inf
-- name    : GlobalTheory.minpoly_coeff_le_inf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:59.95717+00:00
-- url     : https://prove2.me/theorems/24763815-c6ce-578d-9e4e-ab6e2a1b1418
-- title:
--   Global Theory: minpoly coeff le inf
-- statement:
--   The Global Theory construction uses the minpoly coeff le inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InfinitePlaceMinpolyCoeffLePowMaxEmbeddings.lean#L10-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InfinitePlaceMinpolyCoeffLePowMaxEmbeddings.lean#L10-L46

import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_b0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceMinpolyCoeffLePowMaxEmbeddings
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open Classical
open GlobalTheory

theorem GlobalTheory.minpoly_coeff_le_inf (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (x : E) (w : InfinitePlace F) (j : ℕ) :
    w ((minpoly F x).coeff j) ≤ 2 ^ Module.finrank F E *
      ((max 1 (Finset.univ.sup fun τ : EmbOver E w => ‖τ.1 x‖₊) : ℝ≥0) : ℝ) ^ Module.finrank F E := by sorry
