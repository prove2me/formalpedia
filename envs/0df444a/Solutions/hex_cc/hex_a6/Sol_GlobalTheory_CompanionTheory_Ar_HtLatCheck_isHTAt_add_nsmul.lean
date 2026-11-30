-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatCheck.isHTAt_add_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:17:49.27971+00:00
-- url     : https://prove2.me/submissions/98ff7dba-fabc-4269-a442-73a8c14eff3d

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
variable (M : LieModel G ξ E) (L : LB G.left) (n : ℕ) {O : Type} [CommRing O] (ρ : O →+* Module.End Ω E)
  (σ : O →+* Ω)
namespace GlobalTheory.CompanionTheory.Ar.HtLatCheck
theorem _root_.solution {x : Over.mk ξ ⟶ G} {q : Cpt ξ} {w w' : Module.Dual Ω E}
    (hw : M.IsHTAt L n x q w) (hw' : w' ∈ M.omLat q) : M.IsHTAt L n x q (w + n • w') := by
  obtain ⟨h1, W, f, hW, hv, hd⟩ := hw
  refine ⟨(M.omLat q).add_mem h1 ((M.omLat q).toAddSubmonoid.nsmul_mem hw' n), W, f, hW, hv, fun e v he h => ?_⟩
  obtain ⟨r, hr, hre⟩ := hd e v he h
  refine ⟨r + w' e, (regAt ξ q).add_mem hr (hw' e (Submodule.subset_span ⟨v, he⟩)), ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul, hre]; ring
end GlobalTheory.CompanionTheory.Ar.HtLatCheck
