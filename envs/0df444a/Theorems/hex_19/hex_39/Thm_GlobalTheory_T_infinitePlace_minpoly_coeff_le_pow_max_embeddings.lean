-- Prove2me | Theorems.hex_19.hex_39.Thm_GlobalTheory_T_infinitePlace_minpoly_coeff_le_pow_max_embeddings
-- name    : GlobalTheory.T.infinitePlace_minpoly_coeff_le_pow_max_embeddings
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:39:57.866789+00:00
-- url     : https://prove2.me/theorems/193995c5-d139-532f-a842-89467a6db488
-- title:
--   T: infinite Place minpoly coeff le pow max embeddings
-- statement:
--   The T construction uses the infinite Place minpoly coeff le pow max embeddings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InfinitePlaceMinpolyCoeffLePowMaxEmbeddingsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InfinitePlaceMinpolyCoeffLePowMaxEmbeddingsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_b0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceMinpolyCoeffLePowMaxEmbeddings
import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_31.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceMinpolyCoeffLePowMaxEmbeddingsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.infinitePlace_minpoly_coeff_le_pow_max_embeddings : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (x : E) (w : InfinitePlace F) (j : ℕ), w ((minpoly F x).coeff j) ≤ 2 ^ Module.finrank F E * ((max 1 (Finset.univ.sup fun τ : EmbOver E w => ‖τ.1 x‖₊) : ℝ≥0) : ℝ) ^ Module.finrank F E := by sorry
