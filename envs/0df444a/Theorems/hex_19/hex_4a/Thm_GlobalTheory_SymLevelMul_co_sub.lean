-- Prove2me | Theorems.hex_19.hex_4a.Thm_GlobalTheory_SymLevelMul_co_sub
-- name    : GlobalTheory.SymLevelMul.co_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:25:17.962771+00:00
-- url     : https://prove2.me/theorems/194ad6f1-ab7f-5fb1-b16a-6d5e3bf42f9d
-- title:
--   Sym Level Mul: co sub
-- statement:
--   The Sym Level Mul construction uses the co sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L122-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L122-L127

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
omit [NumberField E] [StarRing E]

theorem GlobalTheory.SymLevelMul.co_sub (k₀ n c : ℕ) (v w : Sp E (n + c)) (p : ℕ) :
    co q k₀ n c (v - w) p = co q k₀ n c v p - co q k₀ n c w p := by sorry
