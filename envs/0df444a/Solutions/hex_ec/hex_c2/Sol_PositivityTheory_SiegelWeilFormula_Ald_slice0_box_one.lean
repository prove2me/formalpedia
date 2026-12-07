-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.slice0_box_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:35:39.133516+00:00
-- url     : https://prove2.me/submissions/8d114f75-b7f6-44e2-8b58-f7d13ce1822d

import Definitions.hex_1f.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SubSplit
import Definitions.hex_60.hex_93.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelicCoordinatesEvalZeroFormMemAdmissible
import Definitions.hex_79.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxChangeIntertwine
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_59.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SubSplitOf
import Theorems.hex_a4.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_Ald_slice0_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
variable {F : Type} [Field F] [NumberField F]
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution {κ' κ'' : Type} (φ' : (κ' → AF F) → ℂ) {φ₁ : (κ'' → AF F) → ℂ} (h : φ₁ 0 = 1) :
    slice0 κ' κ'' (boxFun φ' φ₁) = φ' := by
  rw [slice0_box, h, one_smul]
end PositivityTheory.SiegelWeilFormula.Ald
