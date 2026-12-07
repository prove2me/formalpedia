-- Prove2me | solution 1 for GlobalTheory.GoodFactor.eq_of_sum_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:17.219478+00:00
-- url     : https://prove2.me/submissions/452306f3-213a-4450-bfdb-20427a901c76

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_b4.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_ConjugateCharacterFormula
import Definitions.hex_17.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_CharacterEqOfRepIso
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_23.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimpleLabelOfSeriesIdempotentPairStatement
import Definitions.hex_0d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeLabelIsCuspidalParabolicProductCharactStatement
import Definitions.hex_d1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterGoodIdempotentCuspidalProduc
import Theorems.hex_ee.hex_83.Thm_GlobalTheory_GoodFactor_exists_simple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.GoodFactor
open Formalism.L2.NT
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)]
variable [∀ i, Fintype (G i)]
variable {H : Type} [Group H] [Fintype H]
namespace GlobalTheory.GoodFactor
theorem _root_.solution {χ ψ : H → ℂ} (hχ : IsIrrChar χ) (hψ : IsIrrChar ψ)
    (h : ∑ x, χ x * ψ x⁻¹ ≠ 0) : χ = ψ := by
  classical
  obtain ⟨V, hV, rfl⟩ := exists_simple hχ
  obtain ⟨W, hW, rfl⟩ := exists_simple hψ
  haveI := hV
  haveI := hW
  have hc : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  haveI := invertibleOfNonzero hc
  have ho := FDRep.char_orthonormal V W
  by_cases hi : Nonempty (V ≅ W)
  · obtain ⟨i⟩ := hi
    exact FDRep.char_iso i
  · rw [if_neg hi] at ho
    exact absurd ((mul_eq_zero.mp ho).resolve_left (inv_ne_zero hc)) h
end GlobalTheory.GoodFactor
