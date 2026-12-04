-- Prove2me | Theorems.hex_17.hex_fe.Thm_GlobalTheory_SymLevelMul_co_sum
-- name    : GlobalTheory.SymLevelMul.co_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:52.71542+00:00
-- url     : https://prove2.me/theorems/17feb649-2d6b-5f24-b91a-1ce183e3042d
-- title:
--   Sym Level Mul: co sum
-- statement:
--   The Sym Level Mul construction uses the co sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L130-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L130-L138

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

theorem GlobalTheory.SymLevelMul.co_sum (k₀ n c : ℕ) (s : Finset ℕ) (a : ℕ → E) (v : ℕ → Sp E (n + c)) (p : ℕ) :
    co q k₀ n c (∑ l ∈ s, a l • v l) p = ∑ l ∈ s, co q k₀ n c (v l) p * a l := by sorry
