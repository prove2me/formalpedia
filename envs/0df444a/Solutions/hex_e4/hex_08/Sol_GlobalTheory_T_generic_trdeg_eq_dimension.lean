-- Prove2me | solution 1 for GlobalTheory.T.generic_trdeg_eq_dimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:36:22.059842+00:00
-- url     : https://prove2.me/submissions/64f41e39-ca83-4fdb-bf6c-0807aa3fc772

import Mathlib
import Definitions.hex_2e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTrdegEqDimension
import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_cb.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTrdegEqDimensionStatement
import Theorems.hex_54.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_CptTrdeg_trdeg_eq_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (Ω₀ : Type) [Field Ω₀] (ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ Y.X) (Ω : Type) [Field Ω] (x : Sp Ω ⟶ Xo.XF c) (i : Ω₀ →+* Ω), Function.Injective β → IsCptGen ξ₀ → x ≫ Y.j = Spec.map (CommRingCat.ofHom i) ≫ ξ₀ → Algebra.trdeg ℤ Ω₀ = ((D.dim : ℕ) : Cardinal) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.CptTrdeg.trdeg_eq_dim | exact GlobalTheory.CompanionTheory.Ar.CptTrdeg.trdeg_eq_dim | (intros; apply GlobalTheory.CompanionTheory.Ar.CptTrdeg.trdeg_eq_dim <;> assumption)
end _root_.GlobalTheory.T
