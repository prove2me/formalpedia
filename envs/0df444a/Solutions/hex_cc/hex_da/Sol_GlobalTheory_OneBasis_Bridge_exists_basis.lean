-- Prove2me | solution 1 for GlobalTheory.OneBasis.Bridge.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:55:56.061425+00:00
-- url     : https://prove2.me/submissions/cc62d82e-fe97-46d4-85c1-68b1b26b0f8e

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSection
import Theorems.hex_cc.hex_d3.Thm_GlobalTheory_OneBasis_Bridge_exists_equiv
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_dc.hex_f9.Thm_P2M_GlobalTheory_FieldBaseChange_sval_sum__11871ebd81a9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Bridge
open GlobalTheory.ConstFam GlobalTheory.FieldBaseChange
variable {Z : Scheme.{0}} {G₀ : Over Z} {L₀ : LB G₀.left} {R : Type} [CommRing R]
  {G : Over (Spec (CommRingCat.of R))} {L : LB G.left} {χ : Sp R ⟶ Z} {Φ : G.left ⟶ G₀.left}
namespace GlobalTheory.OneBasis.Bridge
theorem _root_.solution (hL₀ : L₀.IsLB) (hL : L.IsLB) (H : IsPullback Φ G.hom G₀.hom χ) {ω : LB.Iso L (L₀.pull Φ)}
    (hω : ω.IsGen) {k n : ℕ} (σ : Fin n → H0 L k) (hσ : IsBasisH σ) :
    ∃ (g : G.left ⟶ (Over.mk χ ⊗ G₀).left) (b : Fin n → LB.Sec (LPow G₀ L₀ (k : ℤ) (Over.mk χ))),
      g ≫ (fst (Over.mk χ) G₀).left = G.hom ∧ g ≫ (snd (Over.mk χ) G₀).left = Φ ∧ BasisAlong G₀ L₀ k (𝟙 _) b ∧
      ∀ i (Y : Scheme.{0}) (r : Y ⟶ G.left) (z : Y) J J', Good L₀ z J → Good L z J' →
        sval (L := L₀) (φ := fun _ : Fin 1 => (snd (Over.mk χ) G₀).left) (ε := fun _ => (k : ℤ)) (b i) (r ≫ g) z J =
          (wVal ω z J J' r).val ^ k * sval (σ i) r z J' := by
  let e : G.left ≅ (Over.mk χ ⊗ G₀).left := H.flip.isoPullback
  have e₁ : e.hom ≫ (fst (Over.mk χ) G₀).left = G.hom := H.flip.isoPullback_hom_fst
  have e₂ : e.hom ≫ (snd (Over.mk χ) G₀).left = Φ := H.flip.isoPullback_hom_snd
  obtain ⟨θ, hθ⟩ := exists_equiv hω hL₀ hL e.symm G.hom (fst (Over.mk χ) G₀).left e₁ (snd (Over.mk χ) G₀).left
    (by rw [← e₂]; exact (e.inv_hom_id_assoc _).symm) (k : ℤ)
  refine ⟨e.hom, fun i => θ.symm (σ i), e₁, e₂, fun s => ?_, fun i Y r z J J' hJ hJ' => ?_⟩
  · have k₁ : ∀ (s' : SecOver G.hom (LB.LinComb L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => (k : ℤ)))) (c : Fin n → R),
        (∀ j, s'.f j = ∑ i, resTop _ (scal G.hom (c i)) * (σ i).f j) ↔
          s' = ∑ i, c i • (show SecOver G.hom _ from σ i) := fun s' c => by
      have : ∀ j, LB.Sec.f (∑ i, c i • (show SecOver G.hom _ from σ i) : SecOver G.hom _) j =
          ∑ i, resTop _ (scal G.hom (c i)) * (σ i).f j := fun j =>
        map_sum (chartLin G.hom _ j) _ _
      exact ⟨fun h => SecOver.ext _ _ fun j => (h j).trans (this j).symm, fun h j => h ▸ this j⟩
    have k₂ : ∀ c : Fin n → R, Lin G₀ L₀ k (𝟙 (Over.mk χ)) (fun i => θ.symm (σ i)) (fun i => fnR (c i)) s ↔
        θ s = ∑ i, c i • (show SecOver G.hom _ from σ i) := fun c => by
      have v : ∀ z J, Good L₀ z J → sval (L := L₀) (φ := fun _ : Fin 1 => (snd (Over.mk χ) G₀).left)
          (ε := fun _ => (k : ℤ)) (∑ i, c i • θ.symm (σ i) : SecOver (fst (Over.mk χ) G₀).left _) (𝟙 _) z J =
          ∑ i, gs (fst (Over.mk χ) G₀).left z ⊤ (fnR (c i)) * sval (L := L₀)
            (φ := fun _ : Fin 1 => (snd (Over.mk χ) G₀).left) (ε := fun _ => (k : ℤ)) (θ.symm (σ i))
            ((𝟙 (Over.mk χ)) ▷ G₀).left z J := fun z J hJ => by
        rw [sval_sum' hJ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sval_smul' hJ, Category.id_comp, id_whiskerRight, Over.id_left]
        rfl
      have u : θ.symm (∑ i, c i • (show SecOver G.hom _ from σ i)) = ∑ i, c i • θ.symm (σ i) :=
        (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
      refine Iff.trans ?_ (θ.eq_symm_apply (y := s))
      rw [u]
      exact ⟨fun h => sec_ext' hL₀ fun z J hJ => (h z J hJ).trans (v z J hJ).symm,
        fun h z J hJ => (congrArg (fun q => sval (L := L₀) (φ := fun _ : Fin 1 => (snd (Over.mk χ) G₀).left)
          (ε := fun _ => (k : ℤ)) q (𝟙 _) z J) h).trans (v z J hJ)⟩
    obtain ⟨c, hc, hu⟩ := hσ (θ s)
    refine ⟨fun i => fnR (c i), (k₂ c).2 ((k₁ _ c).1 hc), fun c' hc' => ?_⟩
    obtain ⟨c'', rfl⟩ : ∃ c'' : Fin n → R, c' = fun i => fnR (c'' i) :=
      ⟨fun i => (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (c' i), funext fun i =>
        (congrArg (fun q => q.hom (c' i)) (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id).symm⟩
    rw [hu c'' ((k₁ _ c'').2 ((k₂ c'').1 hc'))]
  · have := hθ (θ.symm (σ i)) Y r z J J' hJ hJ'
    rw [zpow_natCast, Units.val_pow_eq_pow_val] at this
    exact this.trans (congrArg (fun q => _ * sval q r z J') (θ.apply_symm_apply (σ i)))
end GlobalTheory.OneBasis.Bridge
