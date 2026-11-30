-- Prove2me | Theorems.hex_27.hex_5b.Thm_UpperTheory_Esk_HyperbolicTermsContribution_fhyp
-- name    : UpperTheory.Esk.HyperbolicTermsContribution.fhyp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:05:13.439532+00:00
-- url     : https://prove2.me/theorems/275bbd65-4249-4ab4-805e-3c3435e88a63
-- title:
--   Hyperbolic Terms Contribution: fhyp
-- statement:
--   The Hyperbolic Terms Contribution construction uses the fhyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFhyp.lean#L61-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFhyp.lean#L61-L205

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
open Classical

theorem UpperTheory.Esk.HyperbolicTermsContribution.fhyp (hC4 : C4) (hE0a : E0a) (hE0c : KernelTermsInvariantBounded) (hE0d : E0d) (hE2 : E2) (hE3 : E3) (hEcut : Ecut)
    (hFsum : Fsum) (hF5 : F5) (hF6 : F6) (D : Dat F I Gf) (k : I → ℕ) (a : ι → Gf) (hyp : D.Hyp k a)
    (b : D.Y → ℝ) (hb : IsCut (PG F) b)
    (hint : Integrable (fun y => b y • ∑' γ : PG F, if IsEll γ then 0 else D.kk k a γ y) D.μY) :
    ∫ y, b y • (∑' γ : PG F, if IsEll γ then 0 else D.kk k a γ y) ∂D.μY = 0 := by sorry
