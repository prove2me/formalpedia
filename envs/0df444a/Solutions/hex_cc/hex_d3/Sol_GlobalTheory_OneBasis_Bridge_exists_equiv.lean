-- Prove2me | solution 1 for GlobalTheory.OneBasis.Bridge.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:49:36.605484+00:00
-- url     : https://prove2.me/submissions/45341e04-44ad-4b7f-ac7d-d6b0c2c95503

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSection
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_ConstFam_exists_sec_up
import Theorems.hex_ed.hex_6f.Thm_GlobalTheory_ConstFam_sval_pullThrough
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_07.hex_f5.Thm_P2M_GlobalTheory_FieldBaseChange_sval_zero__c17798940263
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Bridge
open GlobalTheory.ConstFam GlobalTheory.FieldBaseChange
variable {X X' X₁ X₂ Y Y' : Scheme.{0}}
variable {L : LB X} {L' : LB X'} {F : X' ⟶ X} {w : LB.Iso L' (L.pull F)}
namespace GlobalTheory.OneBasis.Bridge
theorem _root_.solution (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) (e : Y ≅ X') {R : Type} [CommRing R]
    (π' : X' ⟶ Spec (CommRingCat.of R)) (π : Y ⟶ Spec (CommRingCat.of R)) (hπ : e.inv ≫ π = π') (p : Y ⟶ X)
    (hp : p = e.hom ≫ F) (k : ℤ) :
    ∃ θ : SecOver π (LB.LinComb L (fun _ : Fin 1 => p) (fun _ => k)) ≃ₗ[R]
        SecOver π' (LB.LinComb L' (fun _ : Fin 1 => 𝟙 X') (fun _ => k)),
      ∀ t (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) J J', Good L z J → Good L' z J' →
        sval t (r ≫ e.inv) z J = (wVal w z J J' r ^ k).val * sval (θ t) r z J' := by
  subst hp
  have hψ : ∀ _ : Fin 1, 𝟙 X' ≫ F = e.inv ≫ e.hom ≫ F := fun _ => by rw [e.inv_hom_id_assoc, Category.id_comp]
  have hid : e.inv ≫ π = π' ≫ Spec.map (CommRingCat.ofHom (RingHom.id R)) := by
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, hπ]
  let θ := pullThrough (φ := fun _ : Fin 1 => e.hom ≫ F) (φ' := fun _ : Fin 1 => 𝟙 X') hw hL hL' hψ (fun _ => k) hid
  have hθ : ∀ t (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) J J', Good L z J → Good L' z J' →
      sval t (r ≫ e.inv) z J = (wVal w z J J' r ^ k).val * sval (θ t) r z J' := fun t Z r z J J' hJ hJ' => by
    have := sval_pullThrough (φ := fun _ : Fin 1 => e.hom ≫ F) (φ' := fun _ : Fin 1 => 𝟙 X') hw hL hL' hψ hid t r hJ hJ'
    rwa [Fin.prod_univ_one, Category.comp_id] at this
  refine ⟨LinearEquiv.ofBijective θ ⟨?_, fun a => ?_⟩, hθ⟩
  · refine (injective_iff_map_eq_zero θ).2 fun t ht => sec_ext' hL fun y J hJ => ?_
    obtain ⟨J', hJ'⟩ := exists_good' hL' y
    have := hθ t _ e.hom y J J' hJ hJ'
    rw [e.hom_inv_id, ht, sval_zero' hJ', mul_zero] at this
    rw [this, sval_zero' hJ]
  · have hq : e.hom ≫ π' = (e.hom ≫ π') ≫ Spec.map (CommRingCat.ofHom (RingHom.id R)) := by
      rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    have hφ : ∀ _ : Fin 1, e.hom = e.hom ≫ 𝟙 X' := fun _ => (Category.comp_id _).symm
    obtain ⟨t, ht⟩ := exists_sec_up (φ' := fun _ : Fin 1 => e.hom) ((isGen_iff w).1 hw) hL hL'
      (pullOver L' (fun _ => k) hq hφ a)
    have H : SecThrough w (fun _ : Fin 1 => e.hom) (fun _ => e.hom ≫ F) (fun _ => k)
        (pullOver L' (fun _ => k) hq hφ a) t (𝟙 _) := fun Z r z p q hp hq => by
      rw [Category.comp_id]
      exact ht Z r z p q (Set.mem_iInter.2 hp) (Set.mem_iInter.2 hq)
    refine ⟨t, sec_ext' hL' fun y J' hJ' => ?_⟩
    obtain ⟨J, hJ⟩ := exists_good' hL y
    have a₁ := H.sval (fun _ => (Category.id_comp _).symm) e.inv hJ hJ'
    have a₂ := hθ t _ (𝟙 _) y J J' hJ hJ'
    rw [Fin.prod_univ_one, sval_pullOver hq hφ a _ hJ', e.inv_hom_id, Category.comp_id] at a₁
    rw [Category.id_comp] at a₂
    exact (Units.mul_right_inj _).1 (a₂.symm.trans a₁)
end GlobalTheory.OneBasis.Bridge
