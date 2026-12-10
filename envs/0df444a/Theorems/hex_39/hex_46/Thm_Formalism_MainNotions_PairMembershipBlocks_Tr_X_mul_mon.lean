-- Prove2me | Theorems.hex_39.hex_46.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_X_mul_mon
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.X_mul_mon
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:47:22.157937+00:00
-- url     : https://prove2.me/theorems/3946099a-c3cb-5e5b-a12a-2a3f82d09e8d
-- title:
--   Tr: X mul mon
-- statement:
--   The Tr construction uses the X mul mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L15-L16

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

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.X_mul_mon (i : σ) (s : σ →₀ ℕ) (q : R) : X i * monomial s q = monomial (s + Finsupp.single i 1) q := by sorry
