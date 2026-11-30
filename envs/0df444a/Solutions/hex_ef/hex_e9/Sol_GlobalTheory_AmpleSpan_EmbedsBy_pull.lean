-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.EmbedsBy.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:02:48.875607+00:00
-- url     : https://prove2.me/submissions/b6927781-dc7b-4951-996e-664acd6c84c8

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_AmpleSpan_isRatio_of_gs
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
namespace GlobalTheory.AmpleSpan
namespace EmbedsBy
theorem _root_.solution {f : X ⟶ Y} {f' : X' ⟶ Y'} {ψ : X' ⟶ X} {g : Y' ⟶ Y} [IsAffine Y]
    [IsAffine Y'] (sq : IsPullback ψ f' f g) {H : LB X} {H' : LB X'} {ι : Type}
    {s : ι → LB.Sec H} (hs : EmbedsBy f s) {s' : ι → LB.Sec H'}
    (hs' : ∀ y : X', ∃ j k, ψ y ∈ H.U j ∧ y ∈ H'.U k ∧ ∃ u : (X'.presheaf.stalk y)ˣ,
      ∀ i, gs ψ y _ ((s i).f j) = u * gs (𝟙 X') y _ ((s' i).f k)) : EmbedsBy f' s' := by
  have : IsAffineHom ψ := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  have loc : ∀ i, nonzeroLocus (s' i) = ψ ⁻¹ᵁ nonzeroLocus (s i) := fun i => by
    ext y
    obtain ⟨j, k, hj, hk, u, e⟩ := hs' y
    refine (mem_nonzeroLocus_iff_gs (s' i) (𝟙 X') y hk).trans
      (Iff.trans ?_ (mem_nonzeroLocus_iff_gs (s i) ψ y hj).symm)
    rw [e, Units.isUnit_units_mul]
  obtain ⟨hcov, hs⟩ := hs
  refine ⟨top_le_iff.1 fun y _ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show ψ y ∈ ⨆ i, nonzeroLocus (s i) by rw [hcov]; trivial)
    exact Opens.mem_iSup.2 ⟨i, by rw [loc]; exact hi⟩
  obtain ⟨haff, r, hr, hsurj⟩ := hs i
  refine ⟨by rw [loc]; exact haff.preimage ψ, fun j => (ψ.appLE _ _ (loc i).le).hom (r j),
    fun j => isRatio_of_gs fun y hy => ?_, ?_⟩
  · obtain ⟨l, k, hl, hk, u, e⟩ := hs' y
    refine ⟨k, hk, u.mul_right_inj.1 ?_⟩
    rw [← e, mul_left_comm, ← e, gs_appLE ψ _ _ _ (𝟙 _) y hy, Category.id_comp]
    exact (hr j).gs ψ y ((loc i).le hy) hl
  · have po := (isIso_pushoutSection_iff sq (US := ⊤) (UT := ⊤) (UX := nonzeroLocus (s i)) le_top
      le_top (UY := nonzeroLocus (s' i)) (by rw [loc]; simp)).1
      (isIso_pushoutSection_of_isAffineOpen sq _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) haff)
    rw [← RingHom.range_eq_top, ← top_le_iff,
      ← CommRingCat.closure_range_union_range_eq_top_of_isPushout po, Subring.closure_le]
    rintro _ (⟨d, rfl⟩ | ⟨c, rfl⟩)
    · obtain ⟨p, rfl⟩ := hsurj d
      refine ⟨MvPolynomial.map (g.appLE ⊤ ⊤ le_top).hom p, ?_⟩
      rw [MvPolynomial.eval₂Hom_map_hom]
      exact ((congrArg (fun q => MvPolynomial.eval₂Hom q _ p)
        (congrArg CommRingCat.Hom.hom po.w.symm)).trans (MvPolynomial.map_eval₂Hom _ _ _ p).symm)
    · exact ⟨MvPolynomial.C c, MvPolynomial.eval₂Hom_C _ _ _⟩
end EmbedsBy
end GlobalTheory.AmpleSpan
