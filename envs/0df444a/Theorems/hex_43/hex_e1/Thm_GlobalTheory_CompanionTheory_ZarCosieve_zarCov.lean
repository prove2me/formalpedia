-- Prove2me | Theorems.hex_43.hex_e1.Thm_GlobalTheory_CompanionTheory_ZarCosieve_zarCov
-- name    : GlobalTheory.CompanionTheory.ZarCosieve.zarCov
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:47:31.495149+00:00
-- url     : https://prove2.me/theorems/43e1582f-a276-5300-adf6-402c1f209dd9
-- title:
--   Zar Cosieve: zar Cov
-- statement:
--   The Zar Cosieve construction uses the zar Cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CohomologyRestrictionBetweenStableFamilies.lean#L274-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CohomologyRestrictionBetweenStableFamilies.lean#L274-L310

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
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

theorem GlobalTheory.CompanionTheory.ZarCosieve.zarCov (Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))) (hQ : Used Q₀) (𝒱 : Set X.Opens)
    (h' : Q' ≤ St Q₀ {sSup 𝒱})
    (hc : ∀ T T' : Thick (nlFun γ p X q κ), (T ⟶ T') → Q' T → Q₀ T' → Q' T')
    (F : Q'.FullSubcategory ⥤ ModuleCat.{0} R)
    (hF : ∀ (T : Q'.FullSubcategory) {m : ℕ} (f : Fin m → T.obj.B), Ideal.span (Set.range f) = ⊤ →
      ∀ hq : ∀ S : Finset (Fin m), Q' (locT T.obj (∏ k ∈ S, f k)),
      Nonempty (B.LocMod F T (fun S => lc T _ (hq S)) (fun S => lch T _ (hq S)))) :
    B.ZarCov F fun T => St Q₀ 𝒱 T.obj := by sorry
