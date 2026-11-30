-- Prove2me | Theorems.hex_0d.hex_cd.Thm_GlobalTheory_Published_GrothendieckMessing_Canonical_crysToDR_bijective
-- name    : GlobalTheory.Published.GrothendieckMessing.Canonical.crysToDR_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:48:37.937123+00:00
-- url     : https://prove2.me/theorems/0dcd6298-a381-53ab-af4e-8b524bbbfb65
-- title:
--   Canonical: crys To DR bijective
-- statement:
--   The Canonical construction uses the crys To DR bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CanonicalOfAbelianDeRham.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CanonicalOfAbelianDeRham.lean#L72-L75

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Theorems.hex_b9.hex_82.Thm_GlobalTheory_Published_AbelianDeRham_Rigid_crysToDR_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.GrothendieckMessing
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I}
  {π : R →+* R₀} {g g' : ℕ} {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀] [GrpObj B₀]
  {A A' B : Over (Sp R)} [GrpObj A] [GrpObj A'] [GrpObj B]
  {i : A₀.left ⟶ A.left} {i' : A₀.left ⟶ A'.left} {j : B₀.left ⟶ B.left}

theorem GlobalTheory.Published.GrothendieckMessing.Canonical.crysToDR_bijective (H : Canonical κ π) (h : IsGrpPullback A₀ A (spMap π) i)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) :
    Function.Bijective (crysToDR κ h) := by sorry
