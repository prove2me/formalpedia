-- Prove2me | solution 1 for GlobalTheory.AffineCover.isAffineOpen_nonzeroLocus_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:47.060746+00:00
-- url     : https://prove2.me/submissions/a3e3d1d4-b012-4baf-93bf-1ede56b39a09

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Theorems.hex_90.hex_df.Thm_GlobalTheory_AffineCover_exists_quotient
import Theorems.hex_9b.hex_b0.Thm_GlobalTheory_AffineCover_gs_sum_mul
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_e6.hex_6f.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_inf
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineCover
variable {Y : Scheme.{0}} {M : LB Y}
namespace GlobalTheory.AffineCover
theorem _root_.solution (hM : M.IsLB) {I : Type} [Fintype I] (c : I → Γ(Y, ⊤)) (s : I → M.Sec)
    (hs : ∀ i, IsAffineOpen (nonzeroLocus (s i))) (t : M.Sec)
    (ht : ∀ k, t.f k = ∑ i, resG Y le_top (c i) * (s i).f k) : IsAffineOpen (nonzeroLocus t) := by
  choose r hr using fun i => exists_quotient (s i) t
  refine isAffineOpen_of_isAffineOpen_basicOpen _ (Set.range r) ?_ ?_
  · have e : ∑ i, resG Y le_top (c i) * r i = 1 := fn_ext fun y hy => by
      obtain ⟨k, hk⟩ := exists_chart hM y
      have u := (mem_nonzeroLocus_iff_isUnit t hk).1 hy
      refine u.mul_right_cancel ?_
      rw [gs_sum_mul _ _ y hy, gs_eq _ y _ hy 1, map_one, map_one, _root_.one_mul, Finset.sum_mul]
      simp only [_root_.mul_assoc, ← hr _ y k hy hk]
      rw [ht k, gs_sum_mul _ _ y hk]
    rw [Ideal.eq_top_iff_one, ← e]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have e : Y.basicOpen (r i) = nonzeroLocus t ⊓ nonzeroLocus (s i) := by
      ext y
      obtain ⟨k, hk⟩ := exists_chart hM y
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hy : y ∈ nonzeroLocus t := Y.basicOpen_le _ h
        refine ⟨hy, (mem_nonzeroLocus_iff_isUnit _ hk).2 ?_⟩
        rw [hr i y k hy hk]
        exact ((LBGerm.isUnit_gs_iff (𝟙 Y) y _ hy _).2 h).mul ((mem_nonzeroLocus_iff_isUnit t hk).1 hy)
      · have u := (mem_nonzeroLocus_iff_isUnit _ hk).1 h.2
        rw [hr i y k h.1 hk] at u
        exact (LBGerm.isUnit_gs_iff (𝟙 Y) y _ h.1 _).1 (isUnit_of_mul_isUnit_left u)
    rw [e]
    exact isAffineOpen_nonzeroLocus_inf hM t (hs i)
end GlobalTheory.AffineCover
