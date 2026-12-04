-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_SD_incM_one__94c0040bf302
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:52:29.71812+00:00
-- url     : https://prove2.me/submissions/866ed2ed-8750-4687-a6fe-1987b8e9f176

import Definitions.hex_c9.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_IsLocOpOfOk
import Definitions.hex_b2.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_MatrixRepMul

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
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.SD
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.SD
theorem _root_.solution {p : Type} [DecidableEq p] : incM F (1 : Matrix p p E) = 1 := by
  unfold incM
  exact Matrix.map_one _ (map_zero _) (map_one _)
end PositivityTheory.SiegelWeilFormula.SD
