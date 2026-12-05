-- Prove2me | solution 1 for GlobalTheory.ThetaRatSum.schA_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:56:59.058507+00:00
-- url     : https://prove2.me/submissions/c064dc46-1c53-49ea-be7b-071f58a587df

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_e1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharApplyEqAdelicCharStatement
import Definitions.hex_01.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalCoordsEqPosMulAdeleHaarStatement
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictTranslatedDiagonalMemStatement
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummablePartialFourierAdelicSchwartzRationalPairStatement
import Definitions.hex_d0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenberg
import Theorems.hex_5b.hex_1a.Thm_GroundTheory_Automorphic_GJMatrix_mem_finiteSchwartzBruhatPi
import Theorems.hex_41.hex_80.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open scoped FourierTransform
noncomputable section
open GlobalTheory GlobalTheory.ThetaRatSum
open MeasureTheory GroundTheory.Automorphic.GJMatrix
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution (ι : Type) [Fintype ι] : schA F ι ≤ schwartzBruhatPi F ι := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, g, hg, rfl⟩
  have e : pureA F f g = schwartzBruhatTensorPi f g := rfl
  rw [e]
  exact schwartzBruhatTensorPi_mem f ((mem_finiteSchwartzBruhatPi F).2 ⟨hg.1, hg.2⟩)
