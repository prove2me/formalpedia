-- Prove2me | solution 1 for GlobalTheory.LevelCompare.covering_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:44.766941+00:00
-- url     : https://prove2.me/submissions/56c95c83-33ef-473a-85b9-335441117e89

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_cd.hex_39.Thm_GlobalTheory_LevelCompare_exists_matches
import Theorems.hex_4a.hex_7d.Thm_GlobalTheory_LevelCompare_exists_sim
import Theorems.hex_7f.hex_2c.Thm_GlobalTheory_LevelCompare_Matches_trivAt_iff
import Theorems.hex_19.hex_11.Thm_GlobalTheory_LevelCompare_Matches_inGam_iff
import Theorems.hex_28.hex_d2.Thm_GlobalTheory_LevelCompare_Matches_levAut_iff
import Theorems.hex_c2.hex_93.Thm_GlobalTheory_LevelCompare_eq_id_of_trivAt
import Theorems.hex_2d.hex_eb.Thm_GlobalTheory_LevelCompare_changes_comp
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_LevelCompare_changes_unique
import Theorems.hex_c4.hex_19.Thm_GlobalTheory_LevelCompare_eq_lowerCoeff
import Theorems.hex_f7.hex_60.Thm_GlobalTheory_LevelCompare_comp_endF_eq_iff
import Theorems.hex_ee.hex_58.Thm_P2M_GlobalTheory_LevelCompare_levelMapF_snd__9c6b626babc0
import Theorems.hex_fc.hex_6c.Thm_GlobalTheory_LevelCompare_snd_eq
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {l l₂ : Level H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution (hpq : 1 ≤ D.p + D.q) (h : l.Dvd l₂) {Xo : Moduli D l} {Xo₂ : Moduli D l₂} {r : Xo₂.X ⟶ Xo.X}
    (hr : IsOver h Xo Xo₂ r) :
    ((∀ g : Sim D, g.InGam l l₂ → ∃ ρ : Xo₂.X ≅ Xo₂.X, Xo₂.LevAut g ρ ∧ ρ.hom ≫ r = r) ∧
      ∀ (c : Coeff l) (c₂ : Coeff l₂) (hc : c.F = c₂.F), ∃ rF : Xo₂.XF c₂ ⟶ Xo.XF c,
        rF ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r ∧
        rF ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (IntermediateField.inclusion hc.le).toRingHom ∧
        IsFinite rF ∧ Etale rF ∧ Surjective rF ∧
        ∀ (k : Type) [Field k] [IsAlgClosed k] (y y' : Sp k ⟶ Xo₂.XF c₂), y ≫ rF = y' ≫ rF →
          (∃ (g : Sim D) (ρ : Xo₂.X ≅ Xo₂.X), g.InGam l l₂ ∧ Xo₂.LevAut g ρ ∧ ρ.hom ≫ r = r ∧
            y' ≫ pullback.fst _ _ = y ≫ pullback.fst _ _ ≫ ρ.hom) ∧
          ∀ (g : Sim D) (ρ : Xo₂.X ≅ Xo₂.X), g.InGam l l₂ → Xo₂.LevAut g ρ →
            y ≫ pullback.fst _ _ ≫ ρ.hom = y ≫ pullback.fst _ _ → g.TrivAt l₂) ↔
    IsLevelCovering h hr := by
  have hsim : ∀ u : relGroup D l l₂, ∃ g : Sim D, Matches g u.1 ∧ g.InGam l l₂ := fun ⟨u, hu⟩ => by
    obtain ⟨k, ν, -, k'⟩ := hu.1
    obtain ⟨g, hg⟩ := exists_sim (ν := ν) ⟨k, k'⟩
    exact ⟨g, hg, (hg.inGam_iff hpq l l₂).2 hu⟩
  have hhat : ∀ g : Sim D, g.InGam l l₂ → ∃ u : relGroup D l l₂, Matches g u.1 := fun g hg => by
    obtain ⟨u, -, hu, -⟩ := exists_matches hpq g
    exact ⟨⟨u, (hu.inGam_iff hpq l l₂).1 hg⟩, hu⟩
  have uniq : ∀ (ρ : relGroup D l l₂ → (Xo₂.X ≅ Xo₂.X)), (∀ u, (ρ u).hom ≫ Xo₂.s = Xo₂.s) →
      (∀ u, ChangesLevelBy Xo₂ u.1 (ρ u).hom) → ∀ (u : relGroup D l l₂) (f : Xo₂.X ⟶ Xo₂.X), f ≫ Xo₂.s = Xo₂.s →
      ChangesLevelBy Xo₂ u.1 f → (ρ u).hom = f := fun ρ h₁ h₂ u f hf k =>
    changes_unique Xo₂ u.2.1.1 (ρ u⁻¹) (h₁ u) hf (h₁ _) (h₂ u) k (h₂ u⁻¹)
  constructor
  · rintro ⟨hact, hcov⟩
    have hex : ∀ u : relGroup D l l₂, ∃ ρ : Xo₂.X ≅ Xo₂.X,
        (ρ.hom ≫ Xo₂.s = Xo₂.s ∧ ChangesLevelBy Xo₂ u.1 ρ.hom) ∧ ρ.hom ≫ r = r := fun u => by
      obtain ⟨g, hg, hg'⟩ := hsim u
      obtain ⟨ρ, k, k'⟩ := hact g hg'
      exact ⟨ρ, (hg.levAut_iff Xo₂ ρ).1 k, k'⟩
    choose ρ hρ hρr using hex
    have hu := uniq ρ (fun u => (hρ u).1) fun u => (hρ u).2
    refine ⟨ρ, fun u => (hρ u).1, Iso.ext (eq_id_of_trivAt Xo₂ (one_mem _) (hρ 1).1 (hρ 1).2), fun u u' => Iso.ext
      (hu _ _ (by rw [Iso.trans_hom, Category.assoc, (hρ u').1, (hρ u).1])
        (changes_comp Xo₂ u.2.1.1 (hρ u).2 (hρ u').2)), fun u => (hρ u).2, hρr, fun c => ?_⟩
    obtain ⟨rF, e₁, e₂, k₁, k₂, k₃, k₄⟩ := hcov (lowerCoeff h c) c rfl
    obtain rfl : rF = levelMapF h hr c := pullback.hom_ext (e₁.trans (pullback.lift_fst _ _ _).symm)
      (e₂.trans (levelMapF_snd' h hr c _).symm)
    refine ⟨k₁, k₂, k₃, fun k _ _ x => ⟨fun y hy => ?_, fun u => ?_⟩⟩
    · obtain ⟨g, σ, hg, hσ, -, e⟩ := (k₄ k x y hy.symm).1
      obtain ⟨u, hgu⟩ := hhat g hg
      obtain ⟨a₁, a₂⟩ := (hgu.levAut_iff Xo₂ σ).1 hσ
      exact ⟨u, (comp_endF_eq_iff _ c (snd_eq h hr c hy)).2 (by rw [hu u _ a₁ a₂]; exact e)⟩
    · rw [comp_endF_eq_iff _ c rfl]
      obtain ⟨g, hg, hg'⟩ := hsim u
      refine ⟨fun e => (hg.trivAt_iff l₂).1 ((k₄ k x x rfl).2 g (ρ u) hg' ((hg.levAut_iff Xo₂ _).2 (hρ u)) e.symm),
        fun e => ?_⟩
      rw [eq_id_of_trivAt Xo₂ e (hρ u).1 (hρ u).2, Category.comp_id]
  · rintro ⟨ρ, hρ, -, -, hch, hρr, hcov⟩
    refine ⟨fun g hg => ?_, fun c c₂ hc => ?_⟩
    · obtain ⟨u, hu⟩ := hhat g hg
      exact ⟨ρ u, (hu.levAut_iff Xo₂ _).2 ⟨hρ u, hch u⟩, hρr u⟩
    obtain rfl := eq_lowerCoeff h hc
    obtain ⟨k₁, k₂, k₃, k₄⟩ := hcov c₂
    refine ⟨levelMapF h hr c₂, pullback.lift_fst _ _ _, ?_, k₁, k₂, k₃, fun k _ _ x y hy => ⟨?_, ?_⟩⟩
    · exact levelMapF_snd' h hr c₂ _
    · obtain ⟨u, e⟩ := (k₄ k x).1 y hy.symm
      obtain ⟨g, hg, hg'⟩ := hsim u
      exact ⟨g, ρ u, hg', (hg.levAut_iff Xo₂ _).2 ⟨hρ u, hch u⟩, hρr u,
        (comp_endF_eq_iff _ c₂ (snd_eq h hr c₂ hy.symm)).1 e⟩
    · intro g σ hg hσ e
      obtain ⟨u, hu⟩ := hhat g hg
      obtain ⟨a₁, a₂⟩ := (hu.levAut_iff Xo₂ σ).1 hσ
      refine (hu.trivAt_iff l₂).2 (((k₄ k x).2 u).1 ((comp_endF_eq_iff _ c₂ rfl).2 ?_))
      rw [uniq ρ hρ hch u _ a₁ a₂]
      exact e.symm
end GlobalTheory.LevelCompare
