-- Prove2me | Theorems.hex_06.hex_b1.Thm_UpperTheory_Esk_HyperbolicTermsContribution_enorm_uT_le
-- name    : UpperTheory.Esk.HyperbolicTermsContribution.enorm_uT_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:05:07.537201+00:00
-- url     : https://prove2.me/theorems/06b12c50-f2f9-401b-b429-5f164ab319fc
-- title:
--   Hyperbolic Terms Contribution: enorm u T le
-- statement:
--   The Hyperbolic Terms Contribution construction uses the enorm u T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFhyp.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFhyp.lean#L49-L52

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_4b.hex_a1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFhyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicTermsContribution
open UpperTheory.Esk
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι]

theorem UpperTheory.Esk.HyperbolicTermsContribution.enorm_uT_le (D : Dat F I Gf) (k : I → ℕ) (a : ι → Gf) (T : ℝ) (γ : PG F) (y : D.Y) :
    ‖uT D k a T γ y‖ₑ ≤ ‖(D.LamF T γ).indicator (D.kk k a γ) y‖ₑ := by sorry
