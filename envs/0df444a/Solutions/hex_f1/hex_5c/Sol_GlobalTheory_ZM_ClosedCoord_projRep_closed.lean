-- Prove2me | solution 1 for GlobalTheory.ZM.ClosedCoord.projRep_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:01.31114+00:00
-- url     : https://prove2.me/submissions/cf4777c9-9e45-4f76-a0f1-b5fe3a2b943a

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_52.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjectiveCoordinateRepresentationClosedSubsch
import Theorems.hex_dd.hex_5c.Thm_GlobalTheory_ZM_ClosedCoord_spMap_comp_eq
import Theorems.hex_2e.hex_73.Thm_GlobalTheory_ZM_ClosedCoord_exists_ideal_factor
import Theorems.hex_d7.hex_f3.Thm_GlobalTheory_ZM_ClosedCoord_eq_zero_of_away
import Theorems.hex_be.hex_ef.Thm_GlobalTheory_ZM_ClosedCoord_away_of_vanishing
import Theorems.hex_4f.hex_f5.Thm_GlobalTheory_ZM_Coord_secCoord_bc_scale_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.ClosedCoord
open MvPolynomial
namespace GlobalTheory.ZM.ClosedCoord
theorem _root_.solution : ∀ (R σ : Type) [CommRing R] [Finite σ] (I : Ideal (MvPolynomial σ R)) (Z Y : Scheme.{0}) (s : Z ⟶ Sp R) (M : LB Z) (th : σ → M.Sec) (i : Y ⟶ Z) (N : LB Y) (ty : σ → N.Sec), ProjRep I s M th → IsClosedImmersion i → N.IsLB → (∀ (R' : Type) [CommRing R'] (y : Sp R' ⟶ Y) (v : σ → R'), SecCoord N ty y v ↔ SecCoord M th (y ≫ i) v) → ProjRep (idealOf (i ≫ s) N ty (𝟙 Y)) (i ≫ s) N ty := by
  intro R σ _ _ I Z Y s M th i N ty ⟨hM, hloc, hpts⟩ hi hN hc
  have mem : ∀ F, F ∈ idealOf (i ≫ s) N ty (𝟙 Y) ↔ ∀ (R' : Type) [CommRing R'] (β : R →+* R') (y : Sp R' ⟶ Y)
      (v : σ → R'), y ≫ i ≫ s = spMap β → SecCoord M th (y ≫ i) v → eval₂ β v F = 0 := by
    intro F
    simp only [idealOf, Ideal.mem_iInf, RingHom.mem_ker, coe_eval₂Hom, Category.comp_id, hc, and_imp]
  have hbc : ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (x : Sp A ⟶ Z) (v : σ → A),
      SecCoord M th x v → SecCoord M th (spMap φ ≫ x) (fun j => φ (v j)) :=
    fun A B _ _ φ x v h => (GlobalTheory.ZM.Coord.secCoord_bc_scale_unique Z M σ th A x v hM h).1 B φ
  have huniq : ∀ (A : Type) [CommRing A] (β : R →+* A) (v : σ → A) (x x' : Sp A ⟶ Z), x ≫ s = spMap β →
      SecCoord M th x v → x' ≫ s = spMap β → SecCoord M th x' v → x = x' := by
    intro A _ β v x x' h1 h2 h3 h4
    obtain ⟨h5, h6⟩ := hloc A β x v h1 h2
    exact (hpts A β v h5 h6).unique ⟨h1, h2⟩ ⟨h3, h4⟩
  refine ⟨hN, fun R' _ β y v h1 h2 => ?_, fun R' _ β v hv hI => ?_⟩
  · rw [hc] at h2
    exact ⟨(hloc R' β (y ≫ i) v (by simpa using h1) h2).1, fun F hF => (mem F).1 hF R' β y v h1 h2⟩
  have hIv : ∀ F ∈ I, eval₂ β v F = 0 := fun F hF => hI F ((mem F).2 fun A _ β' y w h1 h2 =>
    (hloc A β' (y ≫ i) w (by simpa using h1) h2).2 F hF)
  obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := hpts R' β v hv hIv
  have key := away_of_vanishing (R := R) (σ := σ)
    (fun A _ β' w => ∃ y : Sp A ⟶ Y, y ≫ i ≫ s = spMap β' ∧ SecCoord M th (y ≫ i) w)
    (by
      rintro A B _ _ φ β' w ⟨y, h1, h2⟩
      refine ⟨spMap φ ≫ y, by rw [Category.assoc, h1, spMap_comp_eq], ?_⟩
      rw [Category.assoc]; exact hbc _ _ φ _ _ h2)
    (by
      rintro A _ u β' w ⟨y, h1, h2⟩
      exact ⟨y, h1, (GlobalTheory.ZM.Coord.secCoord_bc_scale_unique Z M σ th A _ w hM h2).2.1 u⟩)
    (by
      rintro A _ β' w ⟨y, h1, h2⟩
      exact (hloc A β' (y ≫ i) w (by simpa using h1) h2).1)
    (by
      intro a
      have hq : ∀ F, eval₂ ((Ideal.Quotient.mk (I ⊔ Ideal.span {X a - 1})).comp C)
          (fun j => Ideal.Quotient.mk _ (X j)) F = Ideal.Quotient.mk (I ⊔ Ideal.span {X a - 1}) F := by
        intro F
        have := (eval₂_comp_left (Ideal.Quotient.mk (I ⊔ Ideal.span {X a - 1})) C X F).symm
        rw [eval₂_eta] at this
        exact this
      have ha : X a - 1 ∈ I ⊔ Ideal.span {X a - 1} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      obtain ⟨xa, ⟨hxa1, hxa2⟩, -⟩ := hpts (MvPolynomial σ R ⧸ (I ⊔ Ideal.span {X a - 1}))
        ((Ideal.Quotient.mk _).comp C) (fun j => Ideal.Quotient.mk _ (X j))
        (by
          rw [Ideal.eq_top_iff_one]
          refine Ideal.subset_span ⟨a, ?_⟩
          rw [← map_one (Ideal.Quotient.mk (I ⊔ Ideal.span {X a - 1}))]
          exact Ideal.Quotient.eq.2 ha)
        (fun F hF => by rw [hq]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left hF))
      obtain ⟨J, hJ⟩ := exists_ideal_factor i xa
      have hle : ∀ F ∈ I ⊔ Ideal.span {X a - 1}, F ∈ J.comap (Ideal.Quotient.mk (I ⊔ Ideal.span {X a - 1})) := by
        intro F hF
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hF]; exact J.zero_mem
      refine ⟨J.comap (Ideal.Quotient.mk _), hle _ ha, fun A _ β' w hw => ?_⟩
      have main : ∀ h : ∀ F ∈ I ⊔ Ideal.span {X a - 1}, eval₂Hom β' w F = 0,
          (spMap (Ideal.Quotient.lift _ _ h) ≫ xa) ≫ s = spMap β' ∧
            SecCoord M th (spMap (Ideal.Quotient.lift _ _ h) ≫ xa) w := by
        intro h
        refine ⟨?_, ?_⟩
        · rw [Category.assoc, hxa1, spMap_comp_eq]
          congr 1
          ext r
          simp
        · have := hbc _ _ (Ideal.Quotient.lift _ _ h) _ _ hxa2
          simpa using this
      constructor
      · rintro ⟨y, h1, h2⟩ F hF
        have h : ∀ F ∈ I ⊔ Ideal.span {X a - 1}, eval₂Hom β' w F = 0 := by
          intro F hF
          have hle' : I ⊔ Ideal.span {X a - 1} ≤ RingHom.ker (eval₂Hom β' w) := by
            refine sup_le (fun F hF => (hloc A β' (y ≫ i) w (by simpa using h1) h2).2 F hF) ?_
            rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
            simp [hw]
          exact hle' hF
        have e := huniq A β' w _ _ (by simpa using h1) h2 (main h).1 (main h).2
        exact (hJ A _).1 ⟨y, e⟩ _ hF
      · intro hF
        have h : ∀ F ∈ I ⊔ Ideal.span {X a - 1}, eval₂Hom β' w F = 0 := fun F h => hF F (hle F h)
        obtain ⟨y, hy⟩ := (hJ A (Ideal.Quotient.lift _ _ h)).2 (by
          intro f hf
          obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective f
          exact hF F hf)
        exact ⟨y, by rw [← Category.assoc, hy]; exact (main h).1, by rw [hy]; exact (main h).2⟩)
    R' β v (fun F hF => hI F ((mem F).2 fun A _ β' y w h1 h2 => hF A β' w ⟨y, h1, h2⟩))
  obtain ⟨J, hJ⟩ := exists_ideal_factor i x
  obtain ⟨y, hy⟩ := (hJ R' (RingHom.id R')).2 (by
    intro f hf
    refine eq_zero_of_away v hv f fun a => ?_
    obtain ⟨y, h1, h2⟩ := key a
    refine (hJ _ (algebraMap R' _)).1 ⟨y, ?_⟩ f hf
    refine huniq _ _ _ _ _ (by simpa using h1) h2 ?_ (hbc _ _ _ _ _ hx2)
    rw [Category.assoc, hx1, spMap_comp_eq])
  have hid : spMap (RingHom.id R') = 𝟙 (Sp R') := Spec.map_id _
  rw [hid, Category.id_comp] at hy
  refine ⟨y, ⟨by rw [← Category.assoc, hy, hx1], by rw [hc, hy]; exact hx2⟩, ?_⟩
  rintro y' ⟨h1, h2⟩
  rw [hc] at h2
  rw [← cancel_mono i, hy]
  exact huniq _ _ _ _ _ (by simpa using h1) h2 hx1 hx2
end GlobalTheory.ZM.ClosedCoord
