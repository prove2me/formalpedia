-- Prove2me | solution 1 for GlobalTheory.NilCoord.nilpotent_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:41:51.412313+00:00
-- url     : https://prove2.me/submissions/b29ff1ca-dbae-4113-a4b9-ff75b3b61677

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_bd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NilpotentCoordinates
import Theorems.hex_35.hex_80.Thm_GlobalTheory_NilCoord_ext_of_nil
import Theorems.hex_96.hex_de.Thm_GlobalTheory_NilCoord_exists_of_nil
import Theorems.hex_17.hex_36.Thm_GlobalTheory_NilCoord_exists_etale_chart
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_c7.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_le_preimage_of_nil
import Theorems.hex_33.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_eps
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_injective
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NilCoord
namespace GlobalTheory.NilCoord
theorem _root_.solution :
  (∀ {R₀ : Type} [CommRing R₀] (G : Over (Spec (CommRingCat.of R₀))) [GrpObj G] [IsCommMonObj G] [IsLocalRing R₀] (g : ℕ), SmoothOfRelativeDimension g G.hom →
    ∃ x : ∀ (S : Type) [CommRing S] [Algebra R₀ S], (Fin g → S) → (sp (R₀ := R₀) S ⟶ G),
      (∀ (S : Type) [CommRing S] [Algebra R₀ S], x S 0 = 1) ∧
      (∀ (S : Type) [CommRing S] [Algebra R₀ S] (S' : Type) [CommRing S'] [Algebra R₀ S'] (φ : S →ₐ[R₀] S') (a : Fin g → S),
        (∀ i, IsNilpotent (a i)) → spMap φ ≫ x S a = x S' (fun i => φ (a i))) ∧
      (∀ (S : Type) [CommRing S] [Algebra R₀ S] (a b : Fin g → S), (∀ i, IsNilpotent (a i)) → (∀ i, IsNilpotent (b i)) → x S a = x S b → a = b) ∧
      (∀ (S : Type) [CommRing S] [Algebra R₀ S] (S' : Type) [CommRing S'] [Algebra R₀ S'] (ρ : S →ₐ[R₀] S'), Function.Surjective ρ →
        (∀ a ∈ RingHom.ker ρ, IsNilpotent a) → ∀ z : sp (R₀ := R₀) S ⟶ G, spMap ρ ≫ z = 1 →
        ∃ a : Fin g → S, (∀ i, a i ∈ RingHom.ker ρ) ∧ z = x S a)) := by
  intro R₀ _ G _ _ _ g hG
  classical
  obtain ⟨C, π, hπ⟩ := exists_etale_chart G g hG
  have key : ∀ (S : Type) [CommRing S] [Algebra R₀ S] (a : Fin g → S),
      ∃ φ : Γ(G.left, C.U) →ₐ[R₀] S, (∀ i, IsNilpotent (a i)) →
        (∀ b, IsNilpotent (φ b - algebraMap R₀ S (eps C b))) ∧
        ∀ j, φ (π (MvPolynomial.X j)) = algebraMap R₀ S (eps C (π (MvPolynomial.X j))) + a j := by
    intro S _ _ a
    by_cases ha : ∀ i, IsNilpotent (a i)
    · obtain ⟨φ, h⟩ := exists_of_nil π hπ ((Algebra.ofId R₀ S).comp (eps C)) a ha
      exact ⟨φ, fun _ => h⟩
    · exact ⟨(Algebra.ofId R₀ S).comp (eps C), fun h => absurd h ha⟩
  choose F hF using key
  have uniq : ∀ (S : Type) [CommRing S] [Algebra R₀ S] (a : Fin g → S) (φ : Γ(G.left, C.U) →ₐ[R₀] S),
      (∀ i, IsNilpotent (a i)) → (∀ b, IsNilpotent (φ b - algebraMap R₀ S (eps C b))) →
      (∀ j, φ (π (MvPolynomial.X j)) = algebraMap R₀ S (eps C (π (MvPolynomial.X j))) + a j) →
      φ = F S a := by
    intro S _ _ a φ ha h1 h2
    refine ext_of_nil π hπ _ _ (fun b => ?_) (fun j => ?_)
    · have := (Commute.all _ _).isNilpotent_sub (h1 b) ((hF S a ha).1 b)
      rwa [sub_sub_sub_cancel_right] at this
    · rw [h2, (hF S a ha).2]
  refine ⟨fun S _ _ a => pt C (F S a), ?_, ?_, ?_, ?_⟩
  · intro S _ _
    show pt C (F S 0) = 1
    rw [← uniq S 0 ((Algebra.ofId R₀ S).comp (eps C)) (fun _ => IsNilpotent.zero)
      (fun b => by simp [Algebra.ofId_apply]) (fun j => by simp [Algebra.ofId_apply]), pt_eps]
  · intro S _ _ S' _ _ φ a ha
    show spMap φ ≫ pt C (F S a) = pt C (F S' _)
    rw [spMap_pt]
    congr 1
    refine uniq S' _ _ (fun i => (ha i).map φ) (fun b => ?_) (fun j => ?_)
    · have := ((hF S a ha).1 b).map φ
      rwa [map_sub, AlgHom.commutes] at this
    · rw [AlgHom.comp_apply, (hF S a ha).2, map_add, AlgHom.commutes]
  · intro S _ _ a b ha hb h
    have h1 : F S a = F S b := pt_injective C h
    funext j
    have h2 := (hF S a ha).2 j
    rw [h1, (hF S b hb).2 j] at h2
    exact (add_left_cancel h2).symm
  · intro S _ _ S' _ _ ρ hρ hn z hz
    rw [← pt_eps C S'] at hz
    obtain ⟨φ, rfl⟩ := exists_pt C z (le_preimage_of_nil C ρ hρ hn z _ hz)
    rw [spMap_pt] at hz
    have h1 := pt_injective C hz
    have h2 : ∀ b, φ b - algebraMap R₀ S (eps C b) ∈ RingHom.ker ρ := by
      intro b
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero]
      exact AlgHom.congr_fun h1 b
    refine ⟨fun j => φ (π (MvPolynomial.X j)) - algebraMap R₀ S (eps C (π (MvPolynomial.X j))),
      fun j => h2 _, ?_⟩
    show pt C φ = pt C (F S _)
    congr 1
    exact uniq S _ φ (fun j => hn _ (h2 _)) (fun b => hn _ (h2 b)) (fun j => by rw [add_sub_cancel])
end GlobalTheory.NilCoord
