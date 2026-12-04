-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Stab.finite_stabAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:32:01.636169+00:00
-- url     : https://prove2.me/submissions/36240308-53eb-4a37-bc30-6b376d83fc6e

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
import Theorems.hex_90.hex_84.Thm_Formalism_HermitianLatticesTheory_autFinite
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds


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
include hσ hsymm hpos hΛ
namespace Formalism.MainNotions.Gaps.CC.Stab
theorem _root_.solution (g : UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F)) :
    Finite (stabAt (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) g) := by
  have hL := Formalism.UG.P.global_lattice_isLattice_holds F E n Λ (Module.Finite.iff_fg.2 hΛ.fg) hΛ.span_eq_top
    (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
  have hf : Finite (Formalism.ThetaLiftIndependence.autL h (globLat (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ)) :=
    (Formalism.HermitianLatticesTheory.autFinite E (n → E) h hsymm hpos _ hL).to_subtype
  exact Finite.of_equiv _ (stabEquiv σ hσ h Λ hΛ g).symm
end Formalism.MainNotions.Gaps.CC.Stab
