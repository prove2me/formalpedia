-- Prove2me | solution 1 for GlobalTheory.Published.PoitouTate.Model.exists_pow_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:07.662245+00:00
-- url     : https://prove2.me/submissions/e233b469-795c-4fdf-96cb-2058518af99b

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model
namespace GlobalTheory.Published.PoitouTate.Model
theorem _root_.solution {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    (σ : K →ₐ[k] K) (x : K) (hx : IsIntegral k x) : ∃ i, σ x = x ^ (Fintype.card k ^ i) := by
  let L := IntermediateField.adjoin k ({x} : Set K)
  haveI : FiniteDimensional k L := IntermediateField.adjoin.finiteDimensional hx
  haveI : Finite L := Module.finite_of_finite k
  haveI : IsGalois k L := inferInstance
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).2
    (σ.restrictNormal' L)
  refine ⟨i.1, ?_⟩
  have e := σ.restrictNormal_commutes L ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩
  have e2 : σ.restrictNormal L ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ =
      (σ.restrictNormal' L) ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ := rfl
  rw [e2, ← hi] at e
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow] at e
  exact e.symm
end GlobalTheory.Published.PoitouTate.Model
