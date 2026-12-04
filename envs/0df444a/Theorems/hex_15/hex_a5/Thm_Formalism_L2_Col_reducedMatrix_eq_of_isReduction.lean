-- Prove2me | Theorems.hex_15.hex_a5.Thm_Formalism_L2_Col_reducedMatrix_eq_of_isReduction
-- name    : Formalism.L2.Col.reducedMatrix_eq_of_isReduction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:33:09.250642+00:00
-- url     : https://prove2.me/theorems/15a56ec3-9fa5-5ba9-8f78-30f0bfad4e9f
-- title:
--   Col: reduced Matrix eq of is Reduction
-- statement:
--   The Col construction uses the reduced Matrix eq of is Reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L274-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L274-L282

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV

theorem Formalism.L2.Col.reducedMatrix_eq_of_isReduction {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q n c : ℕ}
    {h₀ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    {hbar : (Fin (n + c) → 𝓞 E ⧸ P.asIdeal) ≃ₗ[𝓞 E ⧸ P.asIdeal] (Fin (n + c) → 𝓞 E ⧸ P.asIdeal)}
    (h : ocbIsRed P q n c h₀ hbar) : ob2M P q h₀ = ob2rMat hbar := by sorry
