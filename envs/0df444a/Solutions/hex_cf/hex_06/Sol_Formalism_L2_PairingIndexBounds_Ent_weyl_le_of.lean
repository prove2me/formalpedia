-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.weyl_le_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:23:06.867794+00:00
-- url     : https://prove2.me/submissions/c8778f35-de34-4f4a-80f4-73f10c6265e7

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_a9.hex_df.Thm_Formalism_L2_PairingIndexBounds_Ent_rowDiv_span
import Theorems.hex_ee.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Ent_rowDiv_diag
import Theorems.hex_84.hex_a0.Thm_Formalism_L2_PairingIndexBounds_Ent_g_applyWord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (ν : Fin n → ℕ) (hν : Antitone ν)
    (S : Set (MvPolynomial (Fin n × Fin n) R)) (h0 : hw R le_rfl ν ∈ Submodule.span R S)
    (hS : ∀ a b : Fin n, a ≠ b → ∀ k, ∀ f ∈ S, rowDiv R a b k f ∈ Submodule.span R S) :
    weyl R n n le_rfl ν ≤ Submodule.span R S := by
  have hw' : ∀ w : List (Fin n × Fin n × ℕ), applyWord R w (hw R le_rfl ν) ∈ Submodule.span R S := by
    intro w
    induction w with
    | nil => exact h0
    | cons x w ih =>
      show rowDiv R x.1 x.2.1 x.2.2 (applyWord R w (hw R le_rfl ν)) ∈ _
      by_cases hab : x.1 = x.2.1
      · obtain ⟨z, hz⟩ := g_applyWord (ht := fun b => if b = x.1 then (1 : ℤ) else 0) R le_rfl ν hν w
        rw [← hab, rowDiv_diag x.1 x.2.2 _ z hz]
        exact Submodule.smul_of_tower_mem _ _ ih
      · exact rowDiv_span x.1 x.2.1 x.2.2 S (hS _ _ hab _) _ ih
  exact Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact hw' w)
end Formalism.L2.PairingIndexBounds.Ent
