-- Prove2me | solution 1 for GlobalTheory.CrysConst.eq_of_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:12.031743+00:00
-- url     : https://prove2.me/submissions/b51f2efd-7a34-498d-9ff5-2f81da1a3c9f

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_cb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystalCoordinatesConstantCoeffEq
import Theorems.hex_3e.hex_4f.Thm_GlobalTheory_CrysConst_semi_ext
import Theorems.hex_a3.hex_d5.Thm_GlobalTheory_CrysConst_semi_lift
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysConst
namespace GlobalTheory.CrysConst
theorem _root_.solution {l : ℕ} {R C : Type} [CommRing R] [CommRing C] (E : FCrys l R) {P PP S : Obj l R}
    (p₀ p₁ : GlobalTheory.Prism.Hom P PP) (δ : GlobalTheory.Prism.Hom PP S) (hδ : δ.comp p₀ = δ.comp p₁) (k : S.A →+* C)
    (F G : E.M PP →+ C) (hF : ∀ (r : PP.A) y, F (r • y) = k (δ.f r) * F y)
    (hG : ∀ (r : PP.A) y, G (r • y) = k (δ.f r) * G y)
    (hx : ∀ x, F (E.tr p₀ x) = G (E.tr p₁ x)) (y : E.M PP) : F y = G y := by
  obtain ⟨μ, hμ, hμx⟩ := semi_lift (E.tr_bc (δ.comp p₀)) k (F.comp (E.tr p₀).toAddMonoidHom) (fun r x => by
    change F (E.tr p₀ (r • x)) = k (δ.f (p₀.f r)) * F (E.tr p₀ x)
    rw [LinearMap.map_smulₛₗ, hF])
  have hν : ∀ (r : PP.A) y, (μ.comp (E.tr δ).toAddMonoidHom) (r • y) =
      (k.comp δ.f) r * (μ.comp (E.tr δ).toAddMonoidHom) y := fun r y => by
    change μ (E.tr δ (r • y)) = k (δ.f r) * μ (E.tr δ y)
    rw [LinearMap.map_smulₛₗ, hμ]
  have h0 := semi_ext (E.tr_bc p₀) (k.comp δ.f) F _ hF hν (fun x => by
    change _ = μ (E.tr δ (E.tr p₀ x))
    rw [← E.tr_comp, hμx]; rfl) y
  have h1 := semi_ext (E.tr_bc p₁) (k.comp δ.f) G _ hG hν (fun x => by
    change _ = μ (E.tr δ (E.tr p₁ x))
    rw [← E.tr_comp, ← hx]
    have : ∀ q : GlobalTheory.Prism.Hom P S, δ.comp p₀ = q → μ (E.tr q x) = F (E.tr p₀ x) := by
      rintro _ rfl
      exact hμx x
    exact (this _ hδ).symm) y
  exact h0.trans h1.symm
end GlobalTheory.CrysConst
