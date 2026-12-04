-- Prove2me | solution 1 for GlobalTheory.ExpCartan.exists_posDef_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:13:35.775103+00:00
-- url     : https://prove2.me/submissions/03b4e9e3-a58b-481d-bb58-f24dcaaabf36

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_41.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieAlgebraExpEqOfCommuteCartanInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.ExpCartan
open scoped Matrix.Norms.L2Operator ComplexOrder
open scoped MatrixOrder
namespace GlobalTheory.ExpCartan
theorem _root_.solution {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ, S.PosDef ∧ S * S = P := by
  refine ⟨CFC.sqrt P, ?_, CFC.sqrt_mul_sqrt_self _ hP.posSemidef.nonneg⟩
  have hP' := hP
  rw [← isStrictlyPositive_iff_posDef] at hP' ⊢
  exact IsStrictlyPositive.sqrt _ hP'
end GlobalTheory.ExpCartan
