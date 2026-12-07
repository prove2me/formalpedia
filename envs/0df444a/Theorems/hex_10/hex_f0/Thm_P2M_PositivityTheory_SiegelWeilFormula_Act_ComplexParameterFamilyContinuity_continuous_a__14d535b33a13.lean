-- Prove2me | Theorems.hex_10.hex_f0.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_continuous_a__14d535b33a13
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_continuous_a__14d535b33a13
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:25.817409+00:00
-- url     : https://prove2.me/theorems/10f04d46-3c46-5ec8-b1b4-18c3c14cd713
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act Complex Parameter Family Continuity continuous a  14d535b33a13: P2 M Positivity Theory Siegel Weil Formula Act Complex Parameter Family Continuity contin
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act Complex Parameter Family Continuity continuous a  14d535b33a13 construction uses the P2 M Positivity Theory Siegel Weil Formula Act Complex Parameter Family Continuity continuous a  14d535b33a13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/IsClosedDiagonalStabiliser.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/IsClosedDiagonalStabiliser.lean#L25-L34

import Definitions.hex_f9.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IsClosedSiegelStabiliser
import Definitions.hex_9a.hex_36.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_MemStabiliserIffFrameLowerBlock
import Definitions.hex_92.hex_3f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_IsClosedDiagonalStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.ComplexParameterFamilyContinuity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_continuous_a__14d535b33a13 (d : SD σ) : Continuous d.a := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«ComplexParameterFamilyContinuity».«continuous_a'» := P2M_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_continuous_a__14d535b33a13
