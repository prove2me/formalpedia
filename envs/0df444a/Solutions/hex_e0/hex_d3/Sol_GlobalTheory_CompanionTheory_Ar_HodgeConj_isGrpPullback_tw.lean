-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeConj.isGrpPullback_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:17:39.811978+00:00
-- url     : https://prove2.me/submissions/c07796db-5b2d-4d72-9a03-fe5628274593

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
namespace GlobalTheory.CompanionTheory.Ar.HodgeConj
theorem _root_.solution {X : Scheme.{0}} {G : Over X} [GrpObj G] {A : Over (Sp ℂ)} [GrpObj A]
    {z : Sp ℂ ⟶ X} {φ : A.left ⟶ G.left} (h : IsGrpPullback A G z φ) :
    IsGrpPullback (tw A) G (cc ≫ z) φ := by
  refine ⟨?_, fun T x y x₀ y₀ hx hy => ?_⟩
  · exact h.1.of_iso (Iso.refl _) (Iso.refl _) ccIso (Iso.refl _) (by simp) (by simp [ccIso]) (by simp)
      (by simp [ccIso, cc_cc_assoc'])
  · let e : Over.mk ((tw T).hom ≫ z) ⟶ Over.mk (T.hom ≫ cc ≫ z) := Over.homMk (𝟙 _) (by simp)
    have h1 := h.2 (tw T) (twEquiv A T x) (twEquiv A T y) (e ≫ x₀) (e ≫ y₀)
      (by simpa [e] using hx) (by simpa [e] using hy)
    rw [← comp_mul, ← twEquiv_mul] at h1
    simpa [e] using h1
end GlobalTheory.CompanionTheory.Ar.HodgeConj
