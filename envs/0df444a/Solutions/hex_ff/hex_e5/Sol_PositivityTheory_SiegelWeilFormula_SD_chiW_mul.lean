-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SD.chiW_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:50:15.086495+00:00
-- url     : https://prove2.me/submissions/daf0acf2-f4da-4e32-be7f-ee41cedcf5d5

import Definitions.hex_71.hex_ed.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocForm
import Definitions.hex_f9.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_Imports
import Definitions.hex_85.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepMVal
import Definitions.hex_b8.hex_7f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_ChiWPf
import Definitions.hex_4e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryMultiplicativeEqArgPowStatement
import Definitions.hex_6a.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocOpMMLaw
import Theorems.hex_46.hex_2a.Thm_PositivityTheory_SiegelWeilFormula_SD_chiW_mul_pf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.SD
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.SD
theorem _root_.solution (w : InfinitePlace F) : ∀ z z' : ℂ, z ≠ 0 → z' ≠ 0 → d.chiW w (z * z') = d.chiW w z * d.chiW w z' :=
  d.chiW_mul_pf w
end PositivityTheory.SiegelWeilFormula.SD
