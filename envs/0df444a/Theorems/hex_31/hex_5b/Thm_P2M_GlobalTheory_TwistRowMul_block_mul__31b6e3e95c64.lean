-- Prove2me | Theorems.hex_31.hex_5b.Thm_P2M_GlobalTheory_TwistRowMul_block_mul__31b6e3e95c64
-- name    : P2M_GlobalTheory_TwistRowMul_block_mul__31b6e3e95c64
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:12.356774+00:00
-- url     : https://prove2.me/theorems/315b3561-a814-5c0c-bff0-e930b29e922f
-- title:
--   P2 M Global Theory Twist Row Mul block mul  31b6e3e95c64: P2 M Global Theory Twist Row Mul block mul  31b6e3e95c64
-- statement:
--   The P2 M Global Theory Twist Row Mul block mul  31b6e3e95c64 construction uses the P2 M Global Theory Twist Row Mul block mul  31b6e3e95c64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnLevelAtTwistPrime.lean#L42-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnLevelAtTwistPrime.lean#L42-L118

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
import Definitions.hex_86.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrime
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
open GlobalTheory GlobalTheory.TwistRowMul
open GlobalTheory.TwistRowType
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]

theorem P2M_GlobalTheory_TwistRowMul_block_mul__31b6e3e95c64 (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : q ≠ 0) (hq : (q : 𝓞 E) ∈ P.asIdeal) (kj n c : ℕ)
    {g g' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ stabL E (n + c) (stdAt E (n + c) P))
    (hg' : g' ∈ stabL E (n + c) (stdAt E (n + c) P)) (hp : g ∈ stabL E (n + c) (LocE.parL P q kj n c)) :
    (redHom P).mapMatrix (blockD P kj n hg * blockD P kj n hg') =
      (redHom P).mapMatrix (blockD P kj n (mul_mem hg hg')) := by sorry

alias «GlobalTheory».«TwistRowMul».«block_mul'» := P2M_GlobalTheory_TwistRowMul_block_mul__31b6e3e95c64
