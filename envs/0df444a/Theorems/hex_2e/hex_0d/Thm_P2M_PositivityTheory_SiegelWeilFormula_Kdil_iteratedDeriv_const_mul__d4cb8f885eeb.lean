-- Prove2me | Theorems.hex_2e.hex_0d.Thm_P2M_PositivityTheory_SiegelWeilFormula_Kdil_iteratedDeriv_const_mul__d4cb8f885eeb
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Kdil_iteratedDeriv_const_mul__d4cb8f885eeb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:12.286243+00:00
-- url     : https://prove2.me/theorems/2e0dd219-afe4-5f12-b983-1c7be501ef00
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Kdil iterated Deriv const mul  d4cb8f885eeb: P2 M Positivity Theory Siegel Weil Formula Kdil iterated Deriv const mul  d4cb8f885eeb
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Kdil iterated Deriv const mul  d4cb8f885eeb construction uses the P2 M Positivity Theory Siegel Weil Formula Kdil iterated Deriv const mul  d4cb8f885eeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/LocAlg.lean#L159-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/LocAlg.lean#L159-L163

import Definitions.hex_fa.hex_48.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_WeightFactorEqAutomorphy
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_a0.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussI
import Definitions.hex_4d.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocAlg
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil
open PositivityTheory.Rg.Sw.Glob (aC ptZ jC gC actZ jF IsSiegel gZf)
open Matrix
variable {n : ℕ}

theorem P2M_PositivityTheory_SiegelWeilFormula_Kdil_iteratedDeriv_const_mul__d4cb8f885eeb (f : ℂ → ℂ) (c : ℂ) :
    ∀ r : ℕ, iteratedDeriv r (fun z => c * f z) = fun z => c * iteratedDeriv r f z := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Kdil».«iteratedDeriv_const_mul'» := P2M_PositivityTheory_SiegelWeilFormula_Kdil_iteratedDeriv_const_mul__d4cb8f885eeb
