-- Prove2me | solution 1 for GlobalTheory.SelLeftExact.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:28:31.023055+00:00
-- url     : https://prove2.me/submissions/6dbef1dc-b582-4814-ab70-ae80a22c8122

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_SelLeftExact_mk_eq_zero_iff
import Theorems.hex_f3.hex_4d.Thm_ReciprocityTheory_Gal_coboundaries_le_cocycles
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact
variable {R Γ M' M M'' : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [AddCommGroup M''] [Module R M''] [TopologicalSpace M''] [DiscreteTopology M'']
  (ρ' : Representation R Γ M') (ρ : Representation R Γ M) (ρ'' : Representation R Γ M'')
namespace GlobalTheory.SelLeftExact
theorem _root_.solution (u : M' →ₗ[R] M) (hu : ∀ g m, u (ρ' g m) = ρ g (u m)) (hinj : Function.Injective u)
    (w : M →ₗ[R] M'') (hw : ∀ g m, w (ρ g m) = ρ'' g (w m)) (hex : ∀ m, w m = 0 → ∃ m', u m' = m)
    (hc : ContAction ρ) (h0 : ∀ m : M'', (∀ g, ∃ m', ρ'' g m - m = w m') → ∃ m', m = w m')
    (y : H1 ρ) (hy : mapH1 ρ ρ'' w continuous_of_discreteTopology hw y = 0) :
    ∃ x, mapH1 ρ' ρ u continuous_of_discreteTopology hu x = y := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨m, hm⟩ := (mk_eq_zero_iff ρ'' (cocycles1MapOfEquivariant ρ ρ'' w continuous_of_discreteTopology hw z)).1 hy
  obtain ⟨m, rfl⟩ := h0 m fun g => ⟨z.1 g, (hm g).symm⟩
  let b : Z1 ρ := ⟨d0 ρ m, coboundaries_le_cocycles ρ hc ⟨m, rfl⟩⟩
  have hb : (Submodule.Quotient.mk b : H1 ρ) = 0 := (mk_eq_zero_iff ρ b).2 ⟨m, fun _ => rfl⟩
  have h1 : ∀ g, u (Function.invFun u ((z - b).1 g)) = (z - b).1 g := fun g => by
    refine Function.invFun_eq (hex _ ?_)
    change w (z.1 g - (ρ g m - m)) = 0
    rw [map_sub, map_sub, hw, sub_eq_zero]
    exact hm g
  let z' : Z1 ρ' := ⟨fun g => Function.invFun u ((z - b).1 g),
    (continuous_of_discreteTopology (f := Function.invFun u)).comp (z - b).2.1, fun g h => hinj (by
      rw [map_add, hu, h1, h1, h1]
      exact (z - b).2.2 g h)⟩
  refine ⟨Submodule.Quotient.mk z', ?_⟩
  have e : cocycles1MapOfEquivariant ρ' ρ u continuous_of_discreteTopology hu z' = z - b := Subtype.ext (funext h1)
  change Submodule.Quotient.mk (cocycles1MapOfEquivariant ρ' ρ u continuous_of_discreteTopology hu z') = _
  rw [e, Submodule.Quotient.mk_sub, hb, sub_zero]
end GlobalTheory.SelLeftExact
