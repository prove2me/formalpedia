-- Prove2me | Theorems.hex_48.hex_91.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_tieB_of
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.tieB_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:18:21.244134+00:00
-- url     : https://prove2.me/theorems/4891b438-be63-5af7-8a71-4f7f3e722925
-- title:
--   One Letter Jet Kernel: tie B of
-- statement:
--   The One Letter Jet Kernel construction uses the tie B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/UniformBoundAllData.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/UniformBoundAllData.lean#L10-L24

import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.tieB_of (hB4 : ∀ (l : ℕ) [Fact l.Prime] (d : ℕ) [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l]),
      product_zeroth_first_parts.B3 l d be → product_zeroth_first_parts.B4 l d be →
      (Integral (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de1 be))) ∧
        MvPowerSeries.constantCoeff (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de1 be))) = 1) ∧
      (Integral (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de2 be))) ∧
        MvPowerSeries.constantCoeff (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de2 be))) = 1)) :
    TieB := by sorry
