-- Prove2me | Theorems.hex_0d.hex_31.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_pderiv_mon_succ
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.pderiv_mon_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:49:19.271124+00:00
-- url     : https://prove2.me/theorems/0d313b41-74d6-55f4-bfad-2e84e4754f0c
-- title:
--   Tr: pderiv mon succ
-- statement:
--   The Tr construction uses the pderiv mon succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L18-L20

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {σ R : Type*} [CommSemiring R]

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.pderiv_mon_succ (i : σ) (s : σ →₀ ℕ) (q : R) :
    pderiv i (monomial (s + Finsupp.single i 1) q) = monomial s ((s i + 1) • q) := by sorry
