-- Prove2me | Theorems.hex_03.hex_ff.Thm_Formalism_MainNotions_PairMembershipBlocks_planeCoeff_monomial
-- name    : Formalism.MainNotions.PairMembershipBlocks.planeCoeff_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:10:20.956597+00:00
-- url     : https://prove2.me/theorems/03ff011b-9288-5dd6-9b1b-fea16ca03009
-- title:
--   Pair Membership Blocks: plane Coeff monomial
-- statement:
--   The Pair Membership Blocks construction uses the plane Coeff monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlaneCoeffMonomial.lean#L22-L27

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {σ τ Kf : Type} [Field Kf]

theorem Formalism.MainNotions.PairMembershipBlocks.planeCoeff_monomial (nu : τ →₀ ℕ) (mo : σ →₀ ℕ) (q : MvPolynomial τ Kf) :
    planeCoeff nu (monomial mo q) = monomial mo (q.coeff nu) := by sorry
