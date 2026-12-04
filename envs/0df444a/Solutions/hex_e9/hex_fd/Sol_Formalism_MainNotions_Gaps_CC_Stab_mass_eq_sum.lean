-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Stab.mass_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:23.601433+00:00
-- url     : https://prove2.me/submissions/e147374d-8e4e-4e20-9c73-8fa1dad1cdbe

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
import Theorems.hex_de.hex_9f.Thm_Formalism_MainNotions_Gaps_CC_Stab_card_stabAt
import Theorems.hex_c3.hex_50.Thm_Formalism_MainNotions_Gaps_CC_Stab_finite_classSet
import Theorems.hex_37.hex_b4.Thm_Formalism_MainNotions_Gaps_CC_Stab_glob_injective
import Theorems.hex_9d.hex_28.Thm_Formalism_MainNotions_Gaps_CC_Stab_isClassReps_glob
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
include hσ hsymm hpos hΛ hIn hSurj
namespace Formalism.MainNotions.Gaps.CC.Stab
theorem _root_.solution
    (s : ClassSet (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) → UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F))
    (hs : ∀ c, DoubleCoset.mk (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) (s c) = c) :
    Formalism.HermitianLatticesTheory.mass h Λ = ∑ᶠ c : ClassSet (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ),
      ((Nat.card (stabAt (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) (s c)) : ℕ) : ℝ)⁻¹ := by
  classical
  have := finite_classSet σ hσ h hsymm hpos Λ hΛ hIn
  have := Fintype.ofFinite (ClassSet (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ))
  obtain ⟨-, hm, -⟩ := Formalism.HermitianLatticesTheory.massBasic E (n → E) h hsymm hpos Λ hΛ
  rw [hm _ (isClassReps_glob σ hσ h Λ hΛ hIn hSurj s hs),
    Finset.sum_image (fun a _ b _ hab => glob_injective σ hσ h Λ hΛ s hs hab),
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun c _ => by rw [card_stabAt σ hσ h Λ hΛ]
end Formalism.MainNotions.Gaps.CC.Stab
