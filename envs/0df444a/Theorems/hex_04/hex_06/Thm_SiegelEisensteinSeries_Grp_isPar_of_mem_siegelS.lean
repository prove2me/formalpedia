-- Prove2me | Theorems.hex_04.hex_06.Thm_SiegelEisensteinSeries_Grp_isPar_of_mem_siegelS
-- name    : SiegelEisensteinSeries.Grp.isPar_of_mem_siegelS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:48:09.483171+00:00
-- url     : https://prove2.me/theorems/0406dede-72f2-5e88-8762-476f71b85320
-- title:
--   Grp: is Par of mem siegel S
-- statement:
--   The Grp construction uses the is Par of mem siegel S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/BlockTriangularFrames/SiegelParabolicEqStabiliserCols.lean#L219-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/BlockTriangularFrames/SiegelParabolicEqStabiliserCols.lean#L219-L244

import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_52.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_BlockTriangularFrames_SiegelParabolicEqStabiliserCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open SiegelEisensteinSeries SiegelEisensteinSeries.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}

theorem SiegelEisensteinSeries.Grp.isPar_of_mem_siegelS {b : GL (Fin n ⊕ Fin n) E} {t0 : GL (Fin n) E}
    (hb : b.1.toCols₁ = (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) E) * (t0.1 : Matrix (Fin n) (Fin n) E))
    (hn : 0 < n) {p : G2 σ Y} (hp : p ∈ parS σ Y b (siegelS hn)) :
    ∃ t : GL (Fin n) (AE F E), IsPar p t ∧
      ((Matrix.GeneralLinearGroup.det t : (AE F E)ˣ) : AE F E) = (inFrame b p).toBlocks₁₁.det := by sorry
