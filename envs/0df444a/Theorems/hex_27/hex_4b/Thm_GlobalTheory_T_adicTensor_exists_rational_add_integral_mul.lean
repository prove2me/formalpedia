-- Prove2me | Theorems.hex_27.hex_4b.Thm_GlobalTheory_T_adicTensor_exists_rational_add_integral_mul
-- name    : GlobalTheory.T.adicTensor_exists_rational_add_integral_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:36:02.631216+00:00
-- url     : https://prove2.me/theorems/274bcea5-bb6b-5ab8-8960-08f11c7ceb11
-- title:
--   T: adic Tensor exists rational add integral mul
-- statement:
--   The T construction uses the adic Tensor exists rational add integral mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicTensorExistsRationalAddIntegralMulStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicTensorExistsRationalAddIntegralMulStatement.lean#L9-L13

import Mathlib
import Definitions.hex_50.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicTensorExistsRationalAddIntegralMul
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicTensorExistsRationalAddIntegralMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adicTensor_exists_rational_add_integral_mul : ∀ (L : Type) [Field L] [NumberField L] (κ : Type) (ℓ : Module.Basis κ ℚ L)
    (v : HeightOneSpectrum ℤ) (x : v.adicCompletion ℚ ⊗[ℚ] L) (D : ℤ), D ≠ 0 →
    ∃ (y : L) (ρ : v.adicCompletion ℚ ⊗[ℚ] L), IsIntB v ℓ ρ ∧
      x = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] y + (D : v.adicCompletion ℚ ⊗[ℚ] L) * ρ := by sorry
