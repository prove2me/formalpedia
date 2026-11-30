-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.exists_sec_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:19:13.489637+00:00
-- url     : https://prove2.me/submissions/d3264234-7da3-4a8f-a021-9bcc45f9feb6

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {X X' Y Y' : Scheme.{0}}
namespace GlobalTheory.GeomPointSections
theorem _root_.solution {M : LB Y} {N : LB Y'} (hM : M.IsLB) (hN : N.IsLB) (k : Y ⟶ Y')
    (c : ∀ (Z : Scheme.{0}) (_ : Z ⟶ Y) (z : Z), M.ι → N.ι → (Z.presheaf.stalk z)ˣ)
    (hc : ∀ p q, ∃ u : Γ(Y, M.U p ⊓ k ⁻¹ᵁ N.U q)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z),
      r z ∈ M.U p → k (r z) ∈ N.U q → gm r z _ u = c Z r z p q)
    (htr : ∀ (y : Y) p p' q q', y ∈ M.U p → y ∈ M.U p' → k y ∈ N.U q → k y ∈ N.U q' →
      c Y (𝟙 Y) y p q = gm (𝟙 Y) y (M.U p ⊓ M.U p') (M.g p p') *
        (gm (𝟙 Y ≫ k) y (N.U q ⊓ N.U q') (N.g q q'))⁻¹ * c Y (𝟙 Y) y p' q')
    (s : LB.Sec N) : ∃ s' : LB.Sec M, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p q,
      r z ∈ M.U p → k (r z) ∈ N.U q →
      gs r z _ (s'.f p) = (c Z r z p q).val * gs (r ≫ k) z _ (s.f q) := by
  choose u hu using hc
  have glue : ∀ p, ∃ a : Γ(Y, M.U p), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) q,
      r z ∈ M.U p → k (r z) ∈ N.U q → gs r z _ a = (c Z r z p q).val * gs (r ≫ k) z _ (s.f q) := by
    intro p
    obtain ⟨v, hv⟩ : ∃ v : ∀ q, Γ(Y, M.U p ⊓ k ⁻¹ᵁ N.U q), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) q,
        r z ∈ M.U p ⊓ k ⁻¹ᵁ N.U q → gs r z _ (v q) = (c Z r z p q).val * gs (r ≫ k) z _ (s.f q) :=
      ⟨fun q => (u p q).val * (Y.presheaf.map (homOfLE inf_le_right).op).hom ((k.app _).hom (s.f q)),
        fun Z r z q hz => (gs_mul r z _ hz _ _).trans (congrArg₂ (· * ·) ((gs_unit r z _ hz _).trans
          (congrArg Units.val (hu p q Z r z hz.1 hz.2)))
          ((gs_res r z _ hz _).trans (gs_pull r k z _ hz.2 _)))⟩
    obtain ⟨a, ha, -⟩ := Y.sheaf.existsUnique_gluing' (fun q => M.U p ⊓ k ⁻¹ᵁ N.U q) (M.U p)
      (fun j => homOfLE inf_le_left) (fun y hy => by
        obtain ⟨j, hj⟩ := exists_chart hN (k y)
        exact Opens.mem_iSup.2 ⟨j, hy, hj⟩) v
      (fun j j' => fn_ext (V := (M.U p ⊓ k ⁻¹ᵁ N.U j) ⊓ (M.U p ⊓ k ⁻¹ᵁ N.U j')) fun y hy => by
        refine (gs_res (𝟙 Y) y inf_le_left hy _).trans (Eq.trans ?_ (gs_res (𝟙 Y) y inf_le_right hy _).symm)
        rw [hv _ _ y j hy.1, hv _ _ y j' hy.2, gs_compat s (𝟙 Y ≫ k) y hy.1.2 hy.2.2,
          htr y p p j j' hy.1.1 hy.1.1 hy.1.2 hy.2.2, gm_self hM (𝟙 Y) y hy.1.1, _root_.one_mul,
          ← _root_.mul_assoc, ← Units.val_mul, mul_right_comm, inv_mul_cancel, _root_.one_mul])
    refine ⟨a, fun Z r z j h₁ h₂ => ?_⟩
    have hz : r z ∈ M.U p ⊓ k ⁻¹ᵁ N.U j := ⟨h₁, h₂⟩
    exact (gs_res r z inf_le_left hz a).symm.trans ((congrArg (gs r z _) (ha j)).trans (hv Z r z j hz))
  choose a ha using glue
  refine ⟨⟨a, fun p p' => fn_ext fun y hy => ?_⟩, fun Z r z p q h₁ h₂ => ha p Z r z q h₁ h₂⟩
  obtain ⟨j, hj⟩ := exists_chart hN (k y)
  rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_unit _ y _ hy, ha p _ _ y j hy.1 hj,
    ha p' _ _ y j hy.2 hj, htr y p p' j j hy.1 hy.2 hj hj, gm_self hN (𝟙 Y ≫ k) y hj, inv_one, _root_.mul_one,
    Units.val_mul, _root_.mul_assoc]
end GlobalTheory.GeomPointSections
