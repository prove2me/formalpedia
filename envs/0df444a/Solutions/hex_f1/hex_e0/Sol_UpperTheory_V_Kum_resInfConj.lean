-- Prove2me | solution 1 for UpperTheory.V.Kum.resInfConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:39:05.532976+00:00
-- url     : https://prove2.me/submissions/5be022be-ffad-4322-a978-7fe32480f2d6

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_20.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfConj
import Theorems.hex_7a.hex_19.Thm_UpperTheory_V_Kum_resInf_mk
import Theorems.hex_a2.hex_e9.Thm_UpperTheory_V_conjGS_toGS
import Theorems.hex_64.hex_92.Thm_UpperTheory_V_conjGal_apply
import Theorems.hex_49.hex_b0.Thm_UpperTheory_V_exists_cocycle_h1TwistConjByLift_mk_eq_mk
import Theorems.hex_01.hex_97.Thm_UpperTheory_V_galois_action_cohomology_eq_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
namespace UpperTheory.V.Kum
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (D : LData F Ω l) (e : ℤ) (τ : F ≃+* F) (σ : Ω ≃+* Ω), IsLift τ σ → ∀ (x : H1 (qzTw D e)) (u u' : Uinf F Ω l), (∀ y, u'.1 (σ y) = σ (u.1 y)) → resInf D e (galoisActionOnCohomology D e τ x) u' = twScal l σ e • resInf D e x u := by
  intro F Ω _ _ _ _ _ l _ D e τ σ h x u u' hu
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z₁, e₁, f₁⟩ := exists_cocycle_h1TwistConjByLift_mk_eq_mk D e h z
  have hc : conjGal h u'.1 = u.1 :=
    AlgEquiv.ext fun y => by rw [conjGal_apply, hu, RingEquiv.symm_apply_apply]
  rw [galois_action_cohomology_eq_conj D e h, e₁, resInf_mk, resInf_mk, f₁, conjGS_toGS, hc]
end UpperTheory.V.Kum
