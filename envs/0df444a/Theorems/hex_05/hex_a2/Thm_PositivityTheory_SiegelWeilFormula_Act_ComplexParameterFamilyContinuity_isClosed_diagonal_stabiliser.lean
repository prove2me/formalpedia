-- Prove2me | Theorems.hex_05.hex_a2.Thm_PositivityTheory_SiegelWeilFormula_Act_ComplexParameterFamilyContinuity_isClosed_diagonal_stabiliser
-- name    : PositivityTheory.SiegelWeilFormula.Act.ComplexParameterFamilyContinuity.isClosed_diagonal_stabiliser
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:36:22.872074+00:00
-- url     : https://prove2.me/theorems/05a2e522-fbdc-5ebf-a258-5ef3eec9e2cb
-- title:
--   Complex Parameter Family Continuity: is Closed diagonal stabiliser
-- statement:
--   The Complex Parameter Family Continuity construction uses the is Closed diagonal stabiliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/IsClosedDiagonalStabiliser.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/IsClosedDiagonalStabiliser.lean#L14-L23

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

theorem PositivityTheory.SiegelWeilFormula.Act.ComplexParameterFamilyContinuity.isClosed_diagonal_stabiliser (d : SD σ) : IsClosed (par2 σ d.Y : Set d.G) := by sorry
