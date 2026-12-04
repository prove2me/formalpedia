-- Prove2me | solution 1 for UpperTheory.Gal.G3.jCorrUniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:31:04.641764+00:00
-- url     : https://prove2.me/submissions/ab41bf56-7be0-41d6-8a9b-52f9c4aeb504

import Definitions.hex_ed.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitDesc
import Definitions.hex_d2.hex_77.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_JCorrUniq
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et GlobalTheory.GalV UpperTheory.Gal.G3
universe u v
private theorem htot_subsingleton (l : ℕ) [Fact l.Prime] (E : Spc)
    (h : ∀ n : ℤ, Subsingleton (Hl l E n 0)) : Subsingleton (Htot l E) := by
  have hq : ∀ n : ℤ, Subsingleton (HQ l E n 0) := fun n => by
    have := h n
    refine ⟨fun a b => ?_⟩
    have z : ∀ c : HQ l E n 0, c = 0 := fun c => by
      induction c using TensorProduct.induction_on with
      | zero => rfl
      | tmul q y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
      | add c d hc hd => rw [hc, hd, add_zero]
    rw [z a, z b]
  exact ⟨fun a b => DFinsupp.ext fun n => (hq n).elim _ _⟩
private theorem op_eq (l : ℕ) [Fact l.Prime] (k : Type) [Field k] {Z Y Z' : Scheme.{0}} (p : Z ⟶ sp k)
    (s : Y ⟶ Z) (t : Y ⟶ Z') (hT : (et l (sp k)).Good)
    (tr : (et l (sp k)).H (s ≫ p) →ₗ[ℚ_[l]] (et l (sp k)).H p) (htr : (et l (sp k)).IsTr p (s ≫ p) s tr)
    (A : Htot l (sch.obj Z') →ₗ[ℚ_[l]] Htot l (sch.obj Z)) (hA : IsCorrOp l s t A)
    (x : Htot l (sch.obj Z')) : A x = tr (pullTot l (sch.map t) x) := by
  obtain ⟨W, c, G, _, _, a, J, _, σ, hgal, hsp, hx⟩ := hA
  have hσ : ∀ j, σ j ≫ s ≫ p = c ≫ p := fun j => by
    rw [← Category.assoc, hsp.choose j]
  have hinj := hT.inj p (c ≫ p) c rfl G a hgal
  apply hinj
  have e := htr W (c ≫ p) c rfl J σ hσ hsp (pullTot l (sch.map t) x)
  refine Eq.trans ?_ e.symm
  refine (hx x).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Functor.map_comp, pullTot_comp]
  rfl
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et GlobalTheory.GalV UpperTheory.Gal.G3
universe u v
namespace UpperTheory.Gal.G3
theorem _root_.solution :
    EtGood → SplitDesc → CharVan → CorrUniq := by
  intro hG hD hV l _ k _ Z Y Z' p s t A A' hA hA'
  by_cases hl : (l : k) = 0
  · have := htot_subsingleton l (sch.obj Z) fun n => hV l k hl p n 0
    exact LinearMap.ext fun x => Subsingleton.elim _ _
  · have hu : IsUnit (l : Γ(sp k, ⊤)) := by
      have h : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (l : k)) := (IsUnit.mk0 _ hl).map _
      rwa [map_natCast] at h
    have hT := hG l (sp k) hu
    obtain ⟨W, c, G, _, _, a, J, _, σ, hgal, hsp, -⟩ := id hA
    obtain ⟨hf, he, hs, -, -, -⟩ := hgal
    obtain ⟨_, _⟩ := @hD Z Y W s c hf he hs J _ σ hsp
    obtain ⟨tr, htr⟩ := hT.tr p (s ≫ p) s rfl
    exact LinearMap.ext fun x => (op_eq l k p s t hT tr htr A hA x).trans (op_eq l k p s t hT tr htr A' hA' x).symm
end UpperTheory.Gal.G3
