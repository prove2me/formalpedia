-- Prove2me | Theorems.hex_2e.hex_81.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_psi_monomial
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.psi_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:18:13.371527+00:00
-- url     : https://prove2.me/theorems/2e81aac7-8469-5c19-9e5e-2ce7198b4455
-- title:
--   One Letter Jet Kernel: psi monomial
-- statement:
--   The One Letter Jet Kernel construction uses the psi monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L270-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L270-L299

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
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.psi_monomial (μ : product_zeroth_first_parts.XZ Lt N0 N1 →₀ ℕ) (c : ℤ) :
    psi N0 N1 l (MvPolynomial.monomial μ c) =
      MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp μ).2
        (MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp μ).1 (c : ℂ_[l])) := by sorry
