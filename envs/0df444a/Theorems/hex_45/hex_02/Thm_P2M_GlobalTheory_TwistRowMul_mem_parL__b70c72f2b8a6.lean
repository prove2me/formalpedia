-- Prove2me | Theorems.hex_45.hex_02.Thm_P2M_GlobalTheory_TwistRowMul_mem_parL__b70c72f2b8a6
-- name    : P2M_GlobalTheory_TwistRowMul_mem_parL__b70c72f2b8a6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:27.280257+00:00
-- url     : https://prove2.me/theorems/4502ea5d-53de-5c65-a4cb-dd83efc35005
-- title:
--   P2 M Global Theory Twist Row Mul mem par L  b70c72f2b8a6: P2 M Global Theory Twist Row Mul mem par L  b70c72f2b8a6
-- statement:
--   The P2 M Global Theory Twist Row Mul mem par L  b70c72f2b8a6 construction uses the P2 M Global Theory Twist Row Mul mem par L  b70c72f2b8a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnLevelAtTwistPrime.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnLevelAtTwistPrime.lean#L35-L40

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

theorem P2M_GlobalTheory_TwistRowMul_mem_parL__b70c72f2b8a6 (P : HeightOneSpectrum (𝓞 E)) (q kj n c : ℕ) (x : Sp E (n + c)) :
    x ∈ LocE.parL P q kj n c ↔
      ∀ i : Fin (n + c), IntAt P (((q : E) ^ (if kj ≤ i.1 ∧ i.1 < n then (1 : ℤ) else 0))⁻¹ * x i) := by sorry

alias «GlobalTheory».«TwistRowMul».«mem_parL'» := P2M_GlobalTheory_TwistRowMul_mem_parL__b70c72f2b8a6
