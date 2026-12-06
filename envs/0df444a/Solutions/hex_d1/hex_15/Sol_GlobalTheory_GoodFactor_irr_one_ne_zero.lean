-- Prove2me | solution 1 for GlobalTheory.GoodFactor.irr_one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:39:11.894489+00:00
-- url     : https://prove2.me/submissions/3f24a896-9fea-4bfc-b73a-5474af8bb3cb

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
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_57.hex_0e.Thm_PI_CharIdemW_nontrivial_of_simple
import Theorems.hex_99.hex_6c.Thm_PI_GreenLabelSurjWork_nontrivial_of_simple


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
theorem _root_.solution {ψ : H → ℂ} (h : IsIrrChar ψ) : ψ 1 ≠ 0 := by
  obtain ⟨V, hV, rfl⟩ := exists_simple h
  haveI := hV
  haveI := PI.CharIdemW.nontrivial_of_simple V
  rw [FDRep.char_one]
  exact_mod_cast Module.finrank_pos.ne'
end GlobalTheory.GoodFactor
