-- Prove2me | solution 1 for GlobalTheory.T.hodge_component_matches_model_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:32:14.080126+00:00
-- url     : https://prove2.me/submissions/23b87fdc-2d1e-423e-b5b9-df153537a394

import Mathlib
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentMatchesModelComponent
import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentMatchesModelComponentStatement
import Theorems.hex_42.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_exists_isTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) [NumberField c.F] (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (U : Set (Xo.XF c)) (Z : CptOver Y U) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y), genPt 𝔐.ξ₀ = genPt (Z.ξ₀ ≫ Y.j) → ∃ (i : Z.Ω →+* Ω) (j : Z.V →+ 𝔐.Li), CptIn.IsTie Z 𝔐 i j := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.CptIn.exists_isTie | exact GlobalTheory.CompanionTheory.Ar.Flat.CptIn.exists_isTie | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.CptIn.exists_isTie <;> assumption)
end _root_.GlobalTheory.T
