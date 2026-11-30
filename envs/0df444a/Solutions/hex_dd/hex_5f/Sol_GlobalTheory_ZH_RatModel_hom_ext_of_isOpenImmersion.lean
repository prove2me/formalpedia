-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.hom_ext_of_isOpenImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:01:58.367026+00:00
-- url     : https://prove2.me/submissions/a6a61842-cd5c-4424-9108-3e2a7c6adfc3

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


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
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {W : Scheme.{0}} (q : W ⟶ M'.Z) [IsOpenImmersion q] {p : Sp Ω' ⟶ W}
    (hp : p ≫ q = M'.pt) {g h : W ⟶ M.Z} (hg : p ≫ g = spMap φ.toRingHom ≫ M.pt)
    (hh : p ≫ h = spMap φ.toRingHom ≫ M.pt) : g = h := by
  have := M.sep
  have : IsReduced W := isReduced_of_isOpenImmersion q
  have : IsDominant p := by
    refine ⟨q.isOpenEmbedding.isInducing.dense_iff.2 fun w => ?_⟩
    have e : q '' Set.range p = Set.range M'.pt := by
      rw [← hp, ← Set.range_comp]
      rfl
    rw [e]
    exact M'.pt.denseRange _
  refine ext_of_isDominant_of_isSeparated M.s (ext_of_isDominant p ?_) p (hg.trans hh.symm)
  rw [← Category.assoc, hg, ← Category.assoc, hh]
end GlobalTheory.ZH.RatModel
