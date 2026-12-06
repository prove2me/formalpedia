-- Prove2me | solution 1 for GlobalTheory.ThK.InducedCons.unip_mix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:35.664069+00:00
-- url     : https://prove2.me/submissions/7809e8b9-4f4f-4a40-b705-22004dedb45e

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParDec
import Definitions.hex_18.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfClosedCoords
import Definitions.hex_b1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneParabolicDecomposition
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_09.hex_f5.Thm_GlobalTheory_ThK_CuspTransfer_actsOnFlag_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InducedCons
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n n₁ : ℕ} {H : Plane E n n₁} {W : Spc F E n} {W₁ : Spc F E n₁} {e : AE F E}
namespace GlobalTheory.ThK.InducedCons
theorem _root_.solution {u u' : UA σ W.J} (hu : u ∈ unip σ W H)
    (hu' : mat u' = (1 - e) • (1 : Matrix _ _ (AE F E)) + e • mat u) : u' ∈ unip σ W H := by
  obtain ⟨h1, h2⟩ := GlobalTheory.ThK.CuspTransfer.actsOnFlag_unip hu
  refine Subgroup.subset_closure ⟨?_, fun z => ?_⟩
  · rw [hu', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1, smul_smul, ← add_smul,
      mul_one, sub_add_cancel, one_smul]
  · obtain ⟨a, ha⟩ := h2 z
    refine ⟨e * a, ?_⟩
    rw [hu', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ha, Matrix.one_mulVec, smul_add,
      smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
end GlobalTheory.ThK.InducedCons
