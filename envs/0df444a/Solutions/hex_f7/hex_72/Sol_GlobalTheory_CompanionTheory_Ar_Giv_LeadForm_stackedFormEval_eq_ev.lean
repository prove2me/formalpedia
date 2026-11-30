-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.stackedFormEval_eq_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:33.102147+00:00
-- url     : https://prove2.me/submissions/d4bf78ce-e065-4885-8a8d-b53c74d9a915

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
theorem _root_.solution {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}
    [Fintype T] (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F')) :
    stackedFormEval b b' = ev (fun t => ∑ j, C ((b' t : Fin i → K) j) * X j)
      (fun t => ∑ j, C ((b t : Fin i → K) j) * X j) := by
  refine MvPolynomial.ringHom_ext (by simp [ev, stackedFormEval]) ?_
  rintro ⟨⟨⟩ | ⟨⟩, t⟩ <;> simp [ev, stackedFormEval]
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
