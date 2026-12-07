-- Prove2me | Theorems.hex_11.hex_70.Thm_PositivityTheory_SiegelWeilFormula_jj_split
-- name    : PositivityTheory.SiegelWeilFormula.jj_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:13.285048+00:00
-- url     : https://prove2.me/theorems/1170f520-b93d-51f2-9234-a30843869d59
-- title:
--   Siegel Weil Formula: jj split
-- statement:
--   The Siegel Weil Formula construction uses the jj split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/LocalOperatorLongWeylIntegral.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalWeilOperators/LocalOperatorLongWeylIntegral.lean#L15-L25

import Definitions.hex_83.hex_22.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocNbar
import Definitions.hex_14.hex_8c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepWN
import Definitions.hex_dc.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocJJA
import Definitions.hex_22.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Decomp
import Definitions.hex_76.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolutionStatement
import Definitions.hex_33.hex_31.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocalOperatorLongWeylIntegral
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

theorem PositivityTheory.SiegelWeilFormula.jj_split {n : ℕ} (y : GR n) (hy : mR y = JJ n) :
    ∃ y₁ y₂ : GR n, mR y₁ = nU 1 ∧ mR y₂ = nbLoc (-1) ∧ y = y₁ * y₂ * y₁ := by sorry
