-- Prove2me | solution 3 for GlobalTheory.DblGoodInt.dblEquivFun_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:23:57.597114+00:00
-- url     : https://prove2.me/submissions/281eef15-123c-40cf-83f4-27c5829b92a9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_7c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapPartRightEquivariant
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_25.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwineStatement
import Definitions.hex_c8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameConjMapStatement
import Definitions.hex_bd.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRightStatement
import Definitions.hex_6f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartLeftStatement
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartzStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectivePairStatement
import Definitions.hex_2a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierRightIsometryL2Statement
import Definitions.hex_d7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierLeftIsometryL2Statement
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationAutomorphismCommutesSchwartzStatement
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectivePairedModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open GlobalTheory.DoublingEv
open scoped Matrix ENNReal
noncomputable section
open GlobalTheory GlobalTheory.DblGoodInt
variable {R : Type}
theorem solution {κ : Type} (T : ((κ → R) → ℂ) ≃ₗ[ℂ] ((κ → R) → ℂ)) :
    (dblEquivFun T).toLinearMap = evDbl T.toLinearMap := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold dblEquivFun; try unfold toLinearMap; try unfold evDbl; first | rfl | simp_all | ring | omega | grind | aesop)
