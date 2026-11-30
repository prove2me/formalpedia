-- Prove2me | solution 1 for GlobalTheory.LevelExpansion.exists_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:39.13134+00:00
-- url     : https://prove2.me/submissions/48d249d7-eda1-413b-a0d4-489321638f8d

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Theorems.hex_02.hex_ad.Thm_GlobalTheory_LevelExpansion_act_mem
import Theorems.hex_e5.hex_10.Thm_GlobalTheory_LevelExpansion_wtAt_of_isWt
import Theorems.hex_f9.hex_f5.Thm_GlobalTheory_LevelExpansion_eq_zero_of_wtAt
import Theorems.hex_6c.hex_a8.Thm_GlobalTheory_LevelExpansion_trF_act
import Theorems.hex_b5.hex_ff.Thm_P2M_GlobalTheory_LevelExpansion_act___c9a1b15cf001
import Theorems.hex_ff.hex_99.Thm_GlobalTheory_LevelExpansion_le_wchart
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_LevelExpansion_glue_sec
import Theorems.hex_0f.hex_a7.Thm_GlobalTheory_LinDescent_glue_sec
import Theorems.hex_d1.hex_1d.Thm_GlobalTheory_LinDescent_gs_sub
import Theorems.hex_e6.hex_9a.Thm_GlobalTheory_LinDescent_gs_zero
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ac.hex_58.Thm_GlobalTheory_functions_graded_by_weights
import Theorems.hex_ae.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_fsum
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.LevelExpansion
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G B : Over S} [GrpObj G] [GrpObj B]
  {q : G ⟶ B} {i : splitTorus S X ⟶ G}
variable {Y : Scheme.{0}} {L : LB Y} {K : Type} [Fintype K] {φ : K → (B.left ⟶ Y)} {ε : K → ℤ}
namespace GlobalTheory.LevelExpansion
theorem _root_.solution [IsMonHom q] [IsMonHom i] [IsAffineHom q.left] [CompactSpace B.left]
    (hi : IsPullback i (toUnit _) q η[B]) (hL : L.IsLB) (σ : LB.Sec (LB.LinComb L (fun k => q.left ≫ φ k) ε)) :
    ∃ (s : Finset X) (τ : X → LB.Sec (LB.LinComb L (fun k => q.left ≫ φ k) ε)), (∀ α ∉ s, ∀ j, (τ α).f j = 0) ∧
      (∀ α (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ G) (z : Z.left) (J), Good L z J →
        sval (τ α) ((t ≫ i) * y).left z J = gs t.left z ⊤ (charUnit S X α).val * sval (τ α) y.left z J) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good L z J → sval σ r z J = ∑ α ∈ s, sval (τ α) r z J := by
  classical
  have ex : ∀ b : B.left, ∃ (j : K → L.ι) (V : B.left.Opens), IsAffineOpen V ∧ b ∈ V ∧ V ≤ LB.wchart L φ j := fun b => by
    choose j hj using fun k => exists_chart hL (φ k b)
    obtain ⟨V, hV, h₁, h₂⟩ := exists_isAffineOpen_mem_and_subset (x := b) (U := LB.wchart L φ j) (Set.mem_iInter.2 hj)
    exact ⟨j, V, hV, h₁, h₂⟩
  choose c V hV hb hle using ex
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun b => (V b : Set B.left)) (fun b => (V b).isOpen)
    (fun b _ => Set.mem_iUnion.2 ⟨b, hb b⟩)
  have hO : ∀ b, q.left ⁻¹ᵁ V b ≤ LB.wchart L (fun k => q.left ≫ φ k) (c b) := fun b y hy => le_wchart _ (hle b hy)
  have cov : ∀ x : G.left, ∃ b : F, x ∈ q.left ⁻¹ᵁ V b := fun x => by
    obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ (q.left x)))
    exact ⟨⟨b, hb⟩, hx⟩
  choose a ha ha' using fun b => (functions_graded_by_weights S G X i ‹_› (q.left ⁻¹ᵁ V b) ((hV b).preimage q.left)
    (fun w hw => act_mem hi _ _ w hw)).1 (LinDescent.rs (hO b) (σ.f (c b)))
  replace ha := fun b χ => wtAt_of_isWt hi (ha b χ)
  let s : Finset X := F.biUnion fun b => (a b).support
  have hs : ∀ b : F, (a b).support ⊆ s := fun b => Finset.subset_biUnion_of_mem (fun b => (a b).support) b.2
  have h0 : ∀ (b : F) χ, χ ∉ s → a b χ = 0 := fun b χ h => Finsupp.notMem_support_iff.1 fun h' => h (hs b h')
  have hsum : ∀ (b : F) (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z), r z ∈ q.left ⁻¹ᵁ V b →
      ∑ χ ∈ s, gs r z _ (a b χ) = gs r z (LB.wchart L (fun k => q.left ≫ φ k) (c b)) (σ.f (c b)) := fun b Z r z hz => by
    rw [← DVR.gs_fsum r z _ hz, ← Finsupp.sum_of_support_subset (a b) (hs b) (fun _ x => x) (fun _ _ => rfl), ← ha']
    exact gs_res r z _ hz _
  have compat : ∀ α (b b' : F) (x : G.left), x ∈ q.left ⁻¹ᵁ V b → x ∈ q.left ⁻¹ᵁ V b' →
      gs (𝟙 _) x _ (a b α) = (trF (fun k => q.left ≫ φ k) ε (𝟙 _) x (c b) (c b')).val * gs (𝟙 _) x _ (a b' α) := by
    intro α b b' x hx hx'
    by_cases hα : α ∈ s
    swap
    · rw [h0 b α hα, h0 b' α hα, LinDescent.gs_zero (𝟙 _) x _ hx, LinDescent.gs_zero (𝟙 _) x _ hx', mul_zero]
    have l₁ : q.left ⁻¹ᵁ (V b ⊓ V b') ≤ q.left ⁻¹ᵁ V b := fun _ h => h.1
    have l₂ : q.left ⁻¹ᵁ (V b ⊓ V b') ≤ q.left ⁻¹ᵁ V b' := fun _ h => h.2
    have l₃ := le_inf (l₁.trans (hO b)) (l₂.trans (hO b'))
    obtain ⟨h, hh⟩ : ∃ h : X → Γ(G.left, q.left ⁻¹ᵁ (V b ⊓ V b')), ∀ χ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z),
        r z ∈ q.left ⁻¹ᵁ (V b ⊓ V b') → gs r z _ (h χ) =
          gs r z _ (a b χ) - (trF (fun k => q.left ≫ φ k) ε r z (c b) (c b')).val * gs r z _ (a b' χ) :=
      ⟨fun χ => LinDescent.rs l₁ (a b χ) -
        LinDescent.rs l₃ ((LB.LinComb L (fun k => q.left ≫ φ k) ε).g (c b) (c b')).val * LinDescent.rs l₂ (a b' χ),
        fun χ Z r z hz => (LinDescent.gs_sub r z _ hz _ _).trans (congrArg₂ (· - ·) (gs_res r z _ hz _)
          ((gs_mul r z _ hz _ _).trans (congrArg₂ (· * ·) ((gs_res r z _ hz _).trans ((gs_unit r z _ (l₃ hz) _).trans
            (congrArg Units.val (gm_linComb L _ ε r z _ _ (l₃ hz).1 (l₃ hz).2)))) (gs_res r z _ hz _))))⟩
    have H := eq_zero_of_wtAt hi s h (fun χ Z t y z hz => by
      rw [hh χ _ _ z (act_mem hi t y z hz), hh χ _ _ z hz, ha b χ Z t y z hz.1, ha b' χ Z t y z hz.2, trF_act hi]
      ring) (fn_ext fun y hy => by
      rw [DVR.gs_fsum (𝟙 _) y _ hy, LinDescent.gs_zero (𝟙 _) y _ hy,
        Finset.sum_congr rfl fun χ _ => hh χ _ (𝟙 _) y hy, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum b _ (𝟙 _) y hy.1, hsum b' _ (𝟙 _) y hy.2, sec_trans σ (𝟙 _) y (l₃ hy).1 (l₃ hy).2, sub_self]) α hα
    have E := hh α _ (𝟙 _) x ⟨hx, hx'⟩
    rw [H, LinDescent.gs_zero (𝟙 _) x _ (show x ∈ q.left ⁻¹ᵁ (V b ⊓ V b') from ⟨hx, hx'⟩)] at E
    exact sub_eq_zero.1 E.symm
  choose τ hτ using fun α => glue_sec hL (fun k => q.left ≫ φ k) ε (fun b : F => q.left ⁻¹ᵁ V b) (fun b => c b)
    (fun b => hO b) cov (fun b => a b α) (compat α)
  refine ⟨s, τ, fun α hα j => fn_ext fun y hy => ?_, fun α Z t y z J hJ => ?_, fun Z r z J hJ => ?_⟩
  · obtain ⟨b, hb⟩ := cov y
    refine (hτ α _ (𝟙 _) y j b hy hb).trans ?_
    rw [h0 b α hα, LinDescent.gs_zero (𝟙 _) y _ hb, mul_zero]
    exact (LinDescent.gs_zero (𝟙 _) y _ hy).symm
  · obtain ⟨b, hb⟩ := cov (y.left z)
    refine (hτ α _ _ z _ b (hJ.mem _ _) (act_mem hi t y z hb)).trans
      (Eq.trans ?_ (congrArg _ (hτ α _ _ z _ b (hJ.mem _ _) hb)).symm)
    rw [ha b α Z t y z hb, trF_act hi, mul_left_comm]
    simp only [act_φ hi]
  · obtain ⟨b, hb⟩ := cov (r z)
    refine (sec_trans σ r z (hJ.mem _ r) (hO b hb)).trans ?_
    rw [← hsum b Z r z hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => (hτ α Z r z _ b (hJ.mem _ r) hb).symm
end GlobalTheory.LevelExpansion
