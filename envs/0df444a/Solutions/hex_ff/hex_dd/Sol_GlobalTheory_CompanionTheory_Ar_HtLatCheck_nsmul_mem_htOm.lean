-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatCheck.nsmul_mem_htOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:55:13.244267+00:00
-- url     : https://prove2.me/submissions/e1575f87-d541-4719-a9eb-6ec8787a3979

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Theorems.hex_cc.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_HtLatCheck_isHTAt_add_nsmul
import Theorems.hex_12.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_HtLatCheck_isHTAt_one_zero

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
theorem _root_.solution (q : Cpt ξ)
    (h1 : ∀ (k : Type) [Field k] [IsAlgClosed k] (i : Ω →+* k) (g : Over.mk (spMap i ≫ ξ) ⟶ G) (c : kˣ),
      Out.WeilIs G L n 1 g (unitOn c) → c = 1) {w : Module.Dual Ω E} (hw : w ∈ M.omLat q) :
    n • w ∈ M.htOm L n q :=
  Submodule.subset_span ⟨1, one_pow _, by
    simpa using isHTAt_add_nsmul M L n (isHTAt_one_zero M L n q h1) hw⟩
end GlobalTheory.CompanionTheory.Ar.HtLatCheck
