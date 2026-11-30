-- Prove2me | solution 1 for GlobalTheory.T.ddc_boundary_potential_eq_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:35:57.181908+00:00
-- url     : https://prove2.me/submissions/d1a5e962-d008-4b9f-8ae8-efc3ed323744

import Mathlib
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBoundaryPotentialEqForm
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_b6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBoundaryPotentialEqFormStatement
import Theorems.hex_f6.hex_26.Thm_GlobalTheory_LeviChern_ddcAt_rComp_eq_formAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsBoundary A L s D → ∀ (i : Fin m) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)), IsCompatChart A ψ → ∀ z ∈ ψ.target, ψ.symm z ∉ D i → ∀ w, ddcAt ψ (rComp L s i) z w = formAt ψ (L i) z w := by
  first | exact @GlobalTheory.LeviChern.ddcAt_rComp_eq_formAt | exact GlobalTheory.LeviChern.ddcAt_rComp_eq_formAt | (intros; apply GlobalTheory.LeviChern.ddcAt_rComp_eq_formAt <;> assumption)
end _root_.GlobalTheory.T
