-- Prove2me | solution 1 for GlobalTheory.Segre.Embeds.box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:28:51.910123+00:00
-- url     : https://prove2.me/submissions/8b1be691-a844-485d-9b06-44385b6de1e3

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineAndGeneratedOfWideProduct
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Theorems.hex_49.hex_b9.Thm_GlobalTheory_Segre_IsWideProduct_affineOpen
import Theorems.hex_ce.hex_62.Thm_GlobalTheory_Segre_gs_finprod
import Theorems.hex_8c.hex_21.Thm_GlobalTheory_Segre_mem_nonzeroLocus_pull
import Theorems.hex_63.hex_0f.Thm_GlobalTheory_Segre_exists_boxSec
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Segre
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {B Y Y' : Scheme.{0}}
variable {j : ℕ} {P : LB Y} {P' : LB Y'} {ρ : Fin j → (Y' ⟶ Y)} {idx : P'.ι → Fin j → P.ι}
namespace GlobalTheory.Segre
namespace Embeds
theorem _root_.solution [IsAffine B] {π : Y ⟶ B} {π' : Y' ⟶ B}
    (hw : IsWideProduct π' (fun _ => π) ρ) (hc : ∀ y : Y', ∃ k, y ∈ P'.U k)
    (le : ∀ k i, P'.U k ≤ ρ i ⁻¹ᵁ P.U (idx k i))
    (hg : ∀ (y : Y') k k', y ∈ P'.U k → y ∈ P'.U k' →
      gm (𝟙 Y') y _ (P'.g k k') = ∏ i, gm (ρ i) y _ (P.g (idx k i) (idx k' i)))
    {I : Type} {s : I → LB.Sec P} (h : Embeds π P s) :
    ∃ t : (Fin j → I) → LB.Sec P', Embeds π' P' t := by
  classical
  choose t ht using fun a : Fin j → I => exists_boxSec le hg (fun i => s (a i))
  have loc : ∀ a (y : Y'), y ∈ nonzeroLocus (t a) ↔ ∀ i, ρ i y ∈ nonzeroLocus (s (a i)) := by
    intro a y
    obtain ⟨k, hk⟩ := hc y
    refine (mem_nonzeroLocus_pull (t a) (𝟙 Y') y hk).trans ?_
    rw [ht a k y hk, IsUnit.prod_univ_iff]
    exact forall_congr' fun i => (mem_nonzeroLocus_pull _ _ _ (le k i hk)).symm
  refine ⟨t, top_le_iff.1 fun y _ => ?_, fun a => ?_⟩
  · choose a ha using fun i => Opens.mem_iSup.1
      (show ρ i y ∈ ⨆ n, nonzeroLocus (s n) by rw [h.1]; trivial)
    exact Opens.mem_iSup.2 ⟨a, (loc a y).2 ha⟩
  have le' : ∀ i, nonzeroLocus (t a) ≤ ρ i ⁻¹ᵁ nonzeroLocus (s (a i)) :=
    fun i y hy => (loc a y).1 hy i
  choose haff r hr hsurj using h.2
  obtain ⟨k₁, k₂⟩ := hw.affineOpen ⊤ (fun i => nonzeroLocus (s (a i))) (nonzeroLocus (t a))
    (fun _ => le_top) le_top le' (fun y _ hy => (loc a y).2 hy) (isAffineOpen_top _)
    (fun i => haff _)
  have hr' : ∀ n m k {Z : Scheme.{0}} (q : Z ⟶ Y) (z : Z), q z ∈ nonzeroLocus (s n) → q z ∈ P.U k →
      gs q z _ ((s m).f k) = gs q z _ (r n m) * gs q z _ ((s n).f k) := by
    intro n m k Z q z h₁ h₂
    have hm : q z ∈ nonzeroLocus (s n) ⊓ P.U k := ⟨h₁, h₂⟩
    have e := congrArg (gs q z _) (hr n m k)
    rwa [gs_res _ z _ hm, gs_mul _ z _ hm, gs_res _ z _ hm, gs_res _ z _ hm] at e
  have r1 : ∀ n, r n n = 1 := fun n => fn_ext fun y hy => by
    obtain ⟨k, hk, u⟩ := (mem_nonzeroLocus _ y).1 hy
    have e := hr' n n k (𝟙 Y) y hy hk
    rw [gs_eq (𝟙 Y) y _ hy 1, map_one, map_one]
    exact u.mul_right_cancel (e.symm.trans (_root_.one_mul _).symm)
  refine ⟨k₁, fun b => ∏ i, ((ρ i).appLE _ _ (le' i)).hom (r (a i) (b i)),
    fun b k => fn_ext fun y hy => ?_, ?_⟩
  · rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy, ht b k y hy.2,
      ht a k y hy.2, gs_finprod _ y _ hy.1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gs_appLE _ _ _ _ _ y hy.1, Category.id_comp]
    exact hr' _ _ _ _ _ (le' i hy.1) (le k i hy.2)
  · rw [← RingHom.range_eq_top]
    refine k₂ _ (fun c => ⟨MvPolynomial.C c, MvPolynomial.eval₂Hom_C _ _ _⟩) fun i x => ?_
    obtain ⟨p, rfl⟩ := hsurj _ x
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      obtain rfl : ρ i ≫ π = π' := hw.1 i
      exact (congrArg (fun q => q.hom c)
        (Scheme.Hom.appLE_comp_appLE (ρ i) π ⊤ _ _ le_top (le' i))).symm
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p m hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ⟨MvPolynomial.X (Function.update a i m), ?_⟩
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', Finset.prod_eq_single i]
      · rw [Function.update_self]
      · intro l _ hl
        rw [Function.update_of_ne hl, r1, map_one]
      · simp
end Embeds
end GlobalTheory.Segre
