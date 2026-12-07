-- Prove2me | solution 2 for GlobalTheory.T.admittedStatements_of_localBoundsConclusion_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:57:34.977886+00:00
-- url     : https://prove2.me/submissions/27a78a43-6022-4ec3-bb60-9d296778d9dc

import Mathlib
import Definitions.hex_71.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmittedStatementsOfLocalBoundsConclusion
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_57.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmittedStatementsOfLocalBoundsConclusionStatement
import Theorems.hex_d0.hex_19.Thm_GlobalTheory_NLink_admittedStatements_of_localBoundsConclusion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (X : KillingConditions.HubData D) (C : ℝ), Concl L P X C → ∃ tb : TwistedPlaces.Tab L, TwistedPlaces.AdmT L tb C P := by
  first | exact @GlobalTheory.NLink.admittedStatements_of_localBoundsConclusion | exact GlobalTheory.NLink.admittedStatements_of_localBoundsConclusion | (intros; apply GlobalTheory.NLink.admittedStatements_of_localBoundsConclusion <;> assumption)
end _root_.GlobalTheory.T
