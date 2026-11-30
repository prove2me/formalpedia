-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jetLogG_eq_entLog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:53:35.211374+00:00
-- url     : https://prove2.me/submissions/fe8af0d0-312c-4786-89a4-f7034f36eb71

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution (l d N0 N1 : ℕ) [Fact l.Prime] [NeZero d] (v : ZV d N0 N1) :
    Formalism.BasicNotions.jetLogG l d (β := Fin N0 × Fin N1) v = entLog (K := ℂ_[l]) l v := by
  funext m
  have hdeg : Formalism.BasicNotions.JetTdeg m = m.degree := rfl
  show (∑ e ∈ Finset.range (Formalism.BasicNotions.JetTdeg m + 1), _) = ∑ e ∈ Finset.range (m.degree + 1), _
  rw [hdeg]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : m = Finsupp.single (v.1 - 2 * (e : ZMod d), v.2.1, v.2.2) ((l ^ 2) ^ e)
  · rw [if_pos (by exact h), if_pos h]
  · rw [if_neg (by exact h), if_neg h]
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
