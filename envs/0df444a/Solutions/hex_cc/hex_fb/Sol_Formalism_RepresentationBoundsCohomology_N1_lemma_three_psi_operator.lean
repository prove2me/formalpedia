-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.lemma_three_psi_operator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:11.670002+00:00
-- url     : https://prove2.me/submissions/8d55a0af-6913-4fd3-bb4d-a7a6970cf50c

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
import Theorems.hex_a2.hex_39.Thm_Formalism_LIFT_comp_mem
import Theorems.hex_da.hex_ec.Thm_Formalism_LIFT_xHKills_proof


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : ProductBasisPsiOperator := by
  intro ℓ _ A _ φA ε X Q H c ι pr aa hpr hε hU hX hQ hc i
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hinj : Function.Injective φA := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 : (0 : A) = ∑ j : Fin ℓ, ε ^ (j : ℕ) *
        φA ((fun j : Fin ℓ => if (j : ℕ) = 0 then a else 0) j) := by
      rw [Fintype.sum_eq_single ⟨0, hℓ⟩]
      · simp [ha]
      · intro j hj
        have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        simp [this]
    have h2 : (0 : A) = ∑ j : Fin ℓ, ε ^ (j : ℕ) * φA ((0 : Fin ℓ → A) j) := by simp
    have h3 := congrFun ((hU 0).unique h1 h2) ⟨0, hℓ⟩
    simpa using h3
  have hbb : ∀ a ∈ (⨅ i, aa i), Q ^ H * a ∈ Ideal.map φA (⨅ i, aa i) := by
    intro a ha
    obtain ⟨e, he⟩ := (hU (Q ^ H * a)).exists
    have hmem : ∀ j, e j ∈ (⨅ i, aa i) := by
      intro j
      rw [Ideal.mem_iInf]
      intro i'
      obtain ⟨i, rfl⟩ := hpr i'
      exact LIFT.comp_mem φA ε (aa (pr i)) hℓ hε hU (hQ i a ((Ideal.mem_iInf.1 ha) i)) e he j
    rw [he]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hmem j))
  have := LIFT.xHKills_proof ℓ A φA ε X Q H c (⨅ i, aa i) hinj hε hU hX hbb (Ideal.mem_iInf.2 hc)
  exact Ideal.mem_iInf.1 this i
end Formalism.RepresentationBoundsCohomology.N1
