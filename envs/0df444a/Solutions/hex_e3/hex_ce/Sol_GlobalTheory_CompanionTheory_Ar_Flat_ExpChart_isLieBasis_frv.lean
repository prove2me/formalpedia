-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.isLieBasis_frv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:34.667168+00:00
-- url     : https://prove2.me/submissions/34d369be-616d-48d1-8b6f-aa816394d6ad

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Theorems.hex_9a.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_frv_left
import Theorems.hex_d2.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_frv_prod
import Theorems.hex_3c.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_one_over_left
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
theorem _root_.solution (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) :
    IsLieBasis (fun a => frv M (Pi.single a 1)) := by
  have comb : ∀ (c : Fin g → R) (w : epsR R ⟶ G),
      IsLieComb c (fun a => frv M (Pi.single a 1)) w ↔ w = frv M c := by
    intro c w
    have hs : ∀ i, (frv M (c i • Pi.single i 1)).left = spMap (epsScaleR (c i)) ≫ (frv M (Pi.single i 1)).left := by
      intro i
      rw [frv_left, frv_left, M.smul]
      rfl
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : u = fun i => frv M (c i • Pi.single i 1) := by
        funext i
        apply Over.OverMorphism.ext
        rw [hu i, hs i]
      rw [this, frv_prod]
    · rintro rfl
      exact ⟨_, hs, (frv_prod M c).symm⟩
  refine ⟨fun i => ?_, fun w hw => ?_⟩
  · show spMap _ ≫ (frv M _).left = _
    rw [frv_left, ← one_over_left]
    exact M.tan _
  · obtain ⟨e, he⟩ := M.onto (epsIsoInv R ≫ w) (by
      show Spec.map _ ≫ (epsIsoInv R ≫ w).left = _
      rw [one_over_left]
      have hw' : spMap (TrivSqZeroExt.fstHom R R R).toRingHom ≫ w.left = η[G].left := hw
      simpa [epsIsoInv] using hw')
    have hwe : w = frv M e := by
      apply Over.OverMorphism.ext
      rw [frv_left, he]
      simp [epsIsoInv]
    refine ⟨e, (comb e w).2 hwe, fun c hc => ?_⟩
    have h2 := (comb c w).1 hc
    apply M.inj
    apply Over.OverMorphism.ext
    rw [← frv_left, ← frv_left, ← h2, hwe]
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
