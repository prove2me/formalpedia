-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZarCosieve.Q_locT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:46:39.656156+00:00
-- url     : https://prove2.me/submissions/cf8731b4-dfd8-48fc-bd08-2187a0b43e27

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Theorems.hex_a5.hex_33.Thm_GlobalTheory_CompanionTheory_ZarCosieve_pdPow_locT
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_20.hex_1f.Thm_P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
namespace GlobalTheory.CompanionTheory.ZarCosieve
theorem _root_.solution {Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))} (hQ : Used Q₀) (T : Thick (nlFun γ p X q κ))
    (hT : Q₀ T) (a : T.B) : Q₀ (locT T a) := by
  rcases hQ with ⟨hp, l, s, rfl⟩ | ⟨hp, rfl | rfl⟩
  · have key : ∀ (r : ℕ) (x : Localization.Away a), (l : Localization.Away a) * x ∈
        (T.pdPow r).map (algebraMap T.B (Localization.Away a)) →
        x ∈ (T.pdPow r).map (algebraMap T.B (Localization.Away a)) := by
      intro r x hx
      obtain ⟨⟨y, s'⟩, hy⟩ := IsLocalization.surj (Submonoid.powers a) x
      have h1 : algebraMap T.B (Localization.Away a) ((l : T.B) * y) ∈
          (T.pdPow r).map (algebraMap T.B (Localization.Away a)) := by
        rw [map_mul, map_natCast, ← hy, ← mul_assoc]
        exact Ideal.mul_mem_right _ _ hx
      obtain ⟨m, hm, hm'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers a) _ _ _).1 h1
      have h2 : m * y ∈ T.pdPow r := hT.2 r _ (by rw [mul_left_comm]; exact hm')
      have h3 := Ideal.mem_map_of_mem (algebraMap T.B (Localization.Away a)) h2
      rw [map_mul, ← hy, ← mul_assoc, mul_comm _ x, mul_assoc] at h3
      have hu : IsUnit (algebraMap T.B (Localization.Away a) m * algebraMap T.B (Localization.Away a) s') :=
        (IsLocalization.map_units _ ⟨m, hm⟩).mul (IsLocalization.map_units _ s')
      exact (Ideal.mul_unit_mem_iff_mem _ hu).1 h3
    refine ⟨by rw [pdPow_locT, hT.1, Ideal.map_bot], fun r x hx => ?_⟩
    rw [pdPow_locT] at hx ⊢
    exact key r x hx
  · trivial
  · change ((algebraMap T.B (Localization.Away a)).comp T.i).Flat
    have h1 : (algebraMap T.B (Localization.Away a)).Flat :=
      RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ (Submonoid.powers a))
    exact RingHom.Flat.comp hT h1
end GlobalTheory.CompanionTheory.ZarCosieve
