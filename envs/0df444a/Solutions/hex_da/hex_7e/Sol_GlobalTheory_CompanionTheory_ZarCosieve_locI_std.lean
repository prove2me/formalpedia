-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZarCosieve.locI_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:45:42.275289+00:00
-- url     : https://prove2.me/submissions/b7b32de9-9111-4561-a78f-fc949776b374

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Theorems.hex_a5.hex_33.Thm_GlobalTheory_CompanionTheory_ZarCosieve_pdPow_locT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZarCosieve
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
variable {Q' : ObjectProperty (Thick (nlFun γ p X q κ))}
namespace GlobalTheory.CompanionTheory.ZarCosieve
theorem _root_.solution (r : Option ℤ) (c : R) : LocI (stdI Q' r c) := by
  intro T g hq
  have e : Ideal.map (algebraMap T.obj.B (Localization.Away g)) (Ideal.span {T.obj.i c}) =
      Ideal.span {(locT T.obj g).i c} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  cases r with
  | none =>
    change (⊥ : Ideal (Localization.Away g)) ⊔ Ideal.span {(locT T.obj g).i c} =
      Ideal.map (algebraMap T.obj.B (Localization.Away g)) ((⊥ : Ideal T.obj.B) ⊔ Ideal.span {T.obj.i c})
    rw [Ideal.map_sup, Ideal.map_bot, e]
    rfl
  | some r =>
    change (locT T.obj g).pdPow r.toNat ⊔ Ideal.span {(locT T.obj g).i c} =
      Ideal.map (algebraMap T.obj.B (Localization.Away g)) (T.obj.pdPow r.toNat ⊔ Ideal.span {T.obj.i c})
    rw [Ideal.map_sup, e, pdPow_locT]
end GlobalTheory.CompanionTheory.ZarCosieve
