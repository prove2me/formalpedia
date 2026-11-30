-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.weight_content_swap_invariant
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:45:34.080418+00:00
-- url     : https://prove2.me/submissions/3774a7f0-a10b-4982-934c-19a97154b7f5

import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {R P : Type*} [DecidableEq R] [DecidableEq P]
theorem _root_.solution {n : ℕ} (g : Fin n → R × P) (σ : Equiv.Perm (Fin n)) :
    beta (cont (fun s => ((g (σ s)).1, (g s).2))) = beta (cont g)  := by
  funext x
  unfold Formalism.CohomologicalDescent.Symmetrization.beta Formalism.CohomologicalDescent.Symmetrization.cont
  have cnt : ∀ (p : R × P → Prop) [DecidablePred p] (f : Fin n → R × P),
      Multiset.countP p (Finset.univ.val.map f) = ∑ s, if p (f s) then 1 else 0 := by
    intro p _ f
    rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter]
  rcases x with α | b
  · simp only [Sum.elim_inl, Subtype.coe_mk, cnt]
  · simp only [Sum.elim_inr, Subtype.coe_mk, cnt]
    congr 2
    exact Equiv.sum_comp σ (fun s => if (g s).1 = b then 1 else 0)

