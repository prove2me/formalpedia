-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Stab.finite_classSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:06:22.406014+00:00
-- url     : https://prove2.me/submissions/f911fd6c-2ed6-42a6-9be5-899ed5896163

import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_8a.hex_46.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab
import Theorems.hex_eb.hex_11.Thm_Formalism_MainNotions_Gaps_CC_Stab_gmap_mul
import Theorems.hex_d1.hex_03.Thm_Formalism_MainNotions_Gaps_CC_Stab_gmap_inv
import Theorems.hex_b0.hex_b0.Thm_Formalism_MainNotions_Gaps_CC_Stab_mk_eq_of_isom
import Theorems.hex_fe.hex_c7.Thm_Formalism_HermitianLatticesTheory_massBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Stab
open Formalism.UG Formalism.UG.CS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable [StarRing E] (σ : E →ₐ[F] E) (hσ : ∀ e, σ e = star e)
  (h : (n → E) →ₗ⋆[E] (n → E) →ₗ[E] E)
variable (hsymm : h.IsSymm) (hpos : ∀ x : n → E, x ≠ 0 → 0 < Algebra.trace ℚ E (h x x))
  (Λ : Submodule (𝓞 E) (n → E)) (hΛ : Submodule.IsLattice E Λ)
  (hIn : ∀ g ∈ UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F), globLat g Λ ∈ Formalism.HermitianLatticesTheory.genus h Λ)
  (hSurj : ∀ M ∈ Formalism.HermitianLatticesTheory.genus h Λ, ∃ g ∈ UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F), globLat g Λ = M)
include hσ hsymm hpos hΛ hIn
namespace Formalism.MainNotions.Gaps.CC.Stab
theorem _root_.solution : Finite (ClassSet (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ)) := by
  obtain ⟨⟨s0, hs0⟩, -, -⟩ := Formalism.HermitianLatticesTheory.massBasic E (n → E) h hsymm hpos Λ hΛ
  have hex : ∀ c : ClassSet (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ), ∃ N : s0, ∃ u ∈ Formalism.HermitianLatticesTheory.isom h,
      Formalism.HermitianLatticesTheory.gmap u N.1 = globLat ((Quotient.out c : UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F)) :
        GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ := by
    intro c
    obtain ⟨N, ⟨hN, u, hu, huN⟩, -⟩ := hs0.2 _ (hIn _ (Quotient.out c).2)
    exact ⟨⟨N, hN⟩, u, hu, huN⟩
  choose f hf using hex
  refine Finite.of_injective f ?_
  intro c c' hcc
  obtain ⟨u, hu, huN⟩ := hf c
  obtain ⟨u', hu', huN'⟩ := hf c'
  rw [← DoubleCoset.out_eq' _ _ c, ← DoubleCoset.out_eq' _ _ c']
  refine mk_eq_of_isom σ hσ h Λ hΛ _ _ (u * u'⁻¹) (mul_mem hu (inv_mem hu')) ?_
  rw [gmap_mul, gmap_inv huN', ← hcc, huN]
end Formalism.MainNotions.Gaps.CC.Stab
