-- Prove2me | solution 1 for GlobalTheory.KeyBasis.exists_good_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:20:02.243261+00:00
-- url     : https://prove2.me/submissions/3a9b5824-c7da-4144-943b-cf3250cda79e

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Theorems.hex_e8.hex_93.Thm_GlobalTheory_KeyBasis_exists_universal_basis
import Theorems.hex_65.hex_0b.Thm_GlobalTheory_KeyBasis_transfer
import Theorems.hex_71.hex_60.Thm_GlobalTheory_KeyBasis_pw_trans
import Theorems.hex_64.hex_b6.Thm_GlobalTheory_KeyBasis_exists_pw
import Theorems.hex_90.hex_98.Thm_GlobalTheory_KeyBasis_exists_powerSection_of_chartFunctions
import Theorems.hex_e9.hex_75.Thm_GlobalTheory_KeyBasis_exists_up
import Theorems.hex_df.hex_5d.Thm_GlobalTheory_KeyBasis_via_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_db.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_pw
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_ef.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pw_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyBasis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
namespace GlobalTheory.KeyBasis
theorem _root_.solution (hS : Out.SecBaseChangeSt) (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : KeyIn R) (l : ℕ) (hl : 1 ≤ l) : ∃ b : Fin (l ^ x.P.g) → RR x l, IsBasis x b ∧
      ∀ (R' : Type) [CommRing R'] (f : R →+* R') (x' : KeyIn R') φ w (b' : Fin (l ^ x.P.g) → RR x' l),
        KeyVia x' x f φ w → (∀ k, SecVia x' x φ w (b' k) (b k)) → IsBasis x' b' := by
  obtain ⟨β, hβ⟩ := exists_universal_basis hS R x.P l hl
  choose b hb using fun k => exists_pw (β k)
  refine ⟨b, fun a => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_powerSection_of_chartFunctions a
    have H := hβ R (𝟙 _) _ (𝟙 _) x.P.A.hom (IsPullback.of_vert_isIso ⟨by simp⟩) s
    refine (existsUnique_congr fun c => ?_).1 H
    exact transfer x.P.isLB x.P.isLB (𝟙 _) x.P.A.hom β (fun k => (b k).f) a.f
      (fun Z r z j i => gm r z (x.P.L.U j ⊓ x.P.L.U i) (x.P.L.g j i) ^ (l : ℤ))
      (fun k Z r z j i hj hi => by
        rw [Category.comp_id]
        exact (hb k Z r z j hj).trans (pw_trans (b k) r z hj hi)) s
      (fun Z r z j i hj hi => (hs Z r z j hj).trans (pw_trans a r z hj hi)) c
  · rintro R' _ f x' φ w b' ⟨he, hg, F, ⟨hP, -⟩, hw, -⟩ hb' a
    obtain ⟨s, hs⟩ := exists_up x.P.isLB x'.P.isLB hw a
    have H := hβ R' (spMap f) _ φ x'.P.A.hom hP.flip s
    refine (existsUnique_congr fun c => ?_).1 H
    exact transfer x.P.isLB x'.P.isLB φ x'.P.A.hom β (fun k => (b' k).f) a.f
      (fun Z r z j i => gw w r z j i ^ l)
      (fun k Z r z j i hj hi => (hb k Z (r ≫ φ) z j hj).trans (via_val (w := w) (hb' k) r z hj hi)) s hs c
end GlobalTheory.KeyBasis
