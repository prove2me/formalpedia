-- Prove2me | solution 1 for GlobalTheory.NLink.Adm4Tab.le_supZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:14.199592+00:00
-- url     : https://prove2.me/submissions/a0f083dd-d15d-48f8-ba57-8306ffedfbbf

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_47.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherMore
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTableOfLocalBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLink GlobalTheory.NLink.Adm4Tab
namespace GlobalTheory.NLink.Adm4Tab
theorem _root_.solution {D : D7} (i : D.nd.Loc) (f : D.nd.X i → ℝ) {π : D.nd.X i} (hπ : π ∈ D.nd.Zgood i) :
    f π ≤ KillingConditions.supZ i f := by
  unfold KillingConditions.supZ
  rw [dif_pos ⟨π, hπ⟩]
  exact Finset.le_sup' f hπ
end GlobalTheory.NLink.Adm4Tab
