-- Prove2me | solution 1 for GlobalTheory.FrameFinite.exists_gen_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:18:18.064154+00:00
-- url     : https://prove2.me/submissions/f9856722-0419-4c1f-bbc0-9dc760ac8558

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
import Theorems.hex_00.hex_69.Thm_P2M_GlobalTheory_FrameFinite_pa___bijective_1a146d92cb58
import Theorems.hex_b7.hex_42.Thm_GlobalTheory_FrameFinite_gm_eq_of_pa
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis
namespace GlobalTheory.FrameFinite
theorem _root_.solution {X Z : Scheme.{0}} {A : LB Z} (hA : A.IsLB) (q : X ⟶ Z)
    (R : ∀ (T : Scheme.{0}) (_ : T ⟶ X) (_ : A.ι), Γ(T, ⊤) → Prop)
    (ex : ∀ (T : Scheme.{0}) [IsAffine T] (r : T ⟶ X) (i : A.ι), (∀ t, q (r t) ∈ A.U i) → ∃ d, IsUnit d ∧ R T r i d)
    (re : ∀ (T T' : Scheme.{0}) (s : T' ⟶ T) (r : T ⟶ X) i d, R T r i d → R T' (s ≫ r) i (pa s (le_pre_top _) d))
    (cmp : ∀ (T : Scheme.{0}) [IsAffine T] (r : T ⟶ X) i j d d' (h : ⊤ ≤ (r ≫ q) ⁻¹ᵁ (A.U i ⊓ A.U j)),
      R T r i d → R T r j d' → d = pa (r ≫ q) h (A.g i j).val * d') :
    ∃ t : (A.pull q).Gen, t.IsGen := by
  have ex' : ∀ (i : A.ι) (V : {V : X.Opens // IsAffineOpen V ∧ V ≤ (A.pull q).U fun _ => i}),
      ∃ u : Γ(X, V.1)ˣ, R V.1 V.1.ι i (pa V.1.ι (top_le le_rfl) u.val) := fun i V => by
    have : IsAffine V.1 := V.2.1
    obtain ⟨d, hd, hR⟩ := ex V.1 V.1.ι i fun t => mem_pull.1 (V.2.2 t.2)
    obtain ⟨u, rfl⟩ := (pa_ι_bijective V.1).2 d
    obtain ⟨u, rfl⟩ := (MulEquiv.isUnit_map (f := RingEquiv.ofBijective _ (pa_ι_bijective V.1))).1 hd
    exact ⟨u, hR⟩
  choose u hu using ex'
  have key : ∀ i V j V' x, x ∈ V.1 → x ∈ V'.1 →
      gm (𝟙 X) x _ (u i V) = gm (𝟙 X ≫ q) x _ (A.g i j) * gm (𝟙 X) x _ (u j V') := by
    intro i V j V' x hx hx'
    obtain ⟨W, hW, hxW, hle⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := V.1 ⊓ V'.1) ⟨hx, hx'⟩
    have : IsAffine W := hW
    have l₁ : W ≤ V.1 := fun y hy => (hle hy).1
    have l₂ : W ≤ V'.1 := fun y hy => (hle hy).2
    have l₃ : W ≤ q ⁻¹ᵁ (A.U i ⊓ A.U j) := fun y hy => ⟨mem_pull.1 (V.2.2 (l₁ hy)), mem_pull.1 (V'.2.2 (l₂ hy))⟩
    have r₁ := re _ _ (X.homOfLE l₁) _ _ _ (hu i V)
    have r₂ := re _ _ (X.homOfLE l₂) _ _ _ (hu j V')
    rw [pa_pa _ _ _ _ _ (X.homOfLE_ι l₁) (top_le l₁), X.homOfLE_ι] at r₁
    rw [pa_pa _ _ _ _ _ (X.homOfLE_ι l₂) (top_le l₂), X.homOfLE_ι] at r₂
    exact gm_eq_of_pa q l₁ l₂ l₃ _ _ _ (top_le l₃) (cmp _ _ _ _ _ _ _ r₁ r₂) x hxW
  have cov : ∀ i x, x ∈ (A.pull q).U (fun _ => i) →
      ∃ V : {V : X.Opens // IsAffineOpen V ∧ V ≤ (A.pull q).U fun _ => i}, x ∈ V.1 := fun i x hx => by
    obtain ⟨W, hW, hxW, hle⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) hx
    exact ⟨⟨W, hW, hle⟩, hxW⟩
  have gl : ∀ i, ∃ s : Γ(X, (A.pull q).U fun _ => i)ˣ, ∀ V, res V.2.2 s = u i V := fun i =>
    glue_unit _ (fun V : {V : X.Opens // IsAffineOpen V ∧ V ≤ (A.pull q).U fun _ => i} => V.1) (fun V => V.2.2)
      (fun x hx => TopologicalSpace.Opens.mem_iSup.2 (cov i x hx)) (u i) (fun V V' x hx => by
        rw [key i V i V' x hx.1 hx.2, gm_self hA (𝟙 X ≫ q) x (mem_pull.1 (V.2.2 hx.1)), _root_.one_mul])
  choose s hs using gl
  refine ⟨⟨fun J => s (J PUnit.unit)⟩, fun J J' => unit_ext fun x hx => ?_⟩
  obtain ⟨V, hV⟩ := cov (J PUnit.unit) x hx.1
  obtain ⟨V', hV'⟩ := cov (J' PUnit.unit) x hx.2
  have := key _ V _ V' x hV hV'
  rw [← hs, ← hs, gm_res (𝟙 X) x _ hV, gm_res (𝟙 X) x _ hV', ← gm_pull_g A q (𝟙 X) x J J' hx.1 hx.2] at this
  exact (gm_res (𝟙 X) x _ hx _).trans (this.trans
    ((map_mul _ _ _).trans (congrArg _ (gm_res (𝟙 X) x _ hx _))).symm)
end GlobalTheory.FrameFinite
