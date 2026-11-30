-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.Fam.move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:45:07.806776+00:00
-- url     : https://prove2.me/submissions/f6923809-d07f-4f99-83ed-0af948047f71

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {X Y Z : Scheme.{0}} {I I' : Type}
variable {W : I → X.Opens} {W' : I' → X.Opens} {c c₁ : ∀ y : X, I → I → (X.presheaf.stalk y)ˣ}
  {c' : ∀ y : X, I' → I' → (X.presheaf.stalk y)ˣ}
namespace GlobalTheory.ZH.TwSec
namespace Fam
theorem _root_.solution {a : ∀ i, Γ(X, W i)} (ha : Fam W c a) (cov : ∀ y, ∃ i, y ∈ W i)
    (one : ∀ y i, y ∈ W' i → c' y i i = 1)
    (h : Cob (fun p : I' × I => W' p.1 ⊓ W p.2) (fun y p q => c' y p.1 q.1 * (c y p.2 q.2)⁻¹)) :
    ∃ b : ∀ i, Γ(X, W' i), Fam W' c' b ∧ ∀ y i j, y ∈ W' i → y ∈ W j →
      ∃ u : (X.presheaf.stalk y)ˣ, gs (𝟙 X) y (W' i) (b i) = u.val * gs (𝟙 X) y (W j) (a j) := by
  obtain ⟨u, hu⟩ := h
  let v : ∀ i j, Γ(X, W' i ⊓ W j) := fun i j => (u (i, j)).val * resG X inf_le_right (a j)
  have hv : ∀ y i j, y ∈ W' i ⊓ W j → gs (𝟙 X) y _ (v i j) =
      (gm (𝟙 X) y (W' i ⊓ W j) (u (i, j))).val * gs (𝟙 X) y (W j) (a j) := fun y i j hy =>
    (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) (gs_unit _ y _ hy _) (gs_res _ y _ hy _))
  have rel : ∀ y i j i' j', y ∈ W' i ⊓ W j → y ∈ W' i' ⊓ W j' →
      gs (𝟙 X) y _ (v i j) = (c' y i i').val * gs (𝟙 X) y _ (v i' j') := fun y i j i' j' h h' => by
    have e := hu y (i, j) (i', j') h h'
    dsimp only at e
    rw [hv y i j h, hv y i' j' h', e, ha y j j' h.2 h'.2, ← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul,
      ← Units.val_mul, mul_right_comm, inv_mul_cancel_right]
  have glue : ∀ i, ∃ b : Γ(X, W' i), ∀ j y, y ∈ W' i ⊓ W j → gs (𝟙 X) y (W' i) b = gs (𝟙 X) y _ (v i j) := by
    intro i
    obtain ⟨b, hb, -⟩ := X.sheaf.existsUnique_gluing' (fun j => W' i ⊓ W j) (W' i) (fun _ => homOfLE inf_le_left)
      (fun y hy => by
        obtain ⟨j, hj⟩ := cov y
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, hy, hj⟩) (v i)
      (fun j j' => fn_ext (V := W' i ⊓ W j ⊓ (W' i ⊓ W j')) fun y hy => by
        refine (gs_res (𝟙 X) y inf_le_left hy _).trans (Eq.trans ?_ (gs_res (𝟙 X) y inf_le_right hy _).symm)
        rw [rel y i j i j' hy.1 hy.2, one y i hy.1.1, Units.val_one, _root_.one_mul])
    exact ⟨b, fun j y hy => (gs_res (𝟙 X) y inf_le_left hy b).symm.trans (congrArg (gs (𝟙 X) y _) (hb j))⟩
  choose b hb using glue
  refine ⟨b, fun y i i' hi hi' => ?_, fun y i j hi hj => ⟨_, (hb i j y ⟨hi, hj⟩).trans (hv y i j ⟨hi, hj⟩)⟩⟩
  obtain ⟨j, hj⟩ := cov y
  rw [hb i j y ⟨hi, hj⟩, hb i' j y ⟨hi', hj⟩, rel y i j i' j ⟨hi, hj⟩ ⟨hi', hj⟩]
end Fam
end GlobalTheory.ZH.TwSec
