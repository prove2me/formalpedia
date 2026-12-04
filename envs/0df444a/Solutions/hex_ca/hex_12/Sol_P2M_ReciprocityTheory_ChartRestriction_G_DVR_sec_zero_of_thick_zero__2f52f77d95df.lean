-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_DVR_sec_zero_of_thick_zero__2f52f77d95df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:39:09.466412+00:00
-- url     : https://prove2.me/submissions/2ca7b923-b29f-4470-be4b-f2b56ddfbd90

import Definitions.hex_7c.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsAtScale
import Definitions.hex_6c.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_MemPowOfThickZero
import Definitions.hex_bd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HrelPf
import Definitions.hex_f2.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SecZeroOfThickZero
import Theorems.hex_ad.hex_fd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_mem_pow_of_thick_zero__13735d126abf
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hLB : lemmaBSt.{0}) (G : Over (Spec (CommRingCat.of V))) [GrpObj G]
    [hG : IsSemiAbelian G] (N : LB G.left) (hN : N.IsLB) (x : LB.Sec N)
    (hx : ∀ e i, ((fstG (maximalIdeal V) e G).left.app (N.U i)).hom (x.f i) = 0) : ∀ i, x.f i = 0 := by
  haveI := hG.comm
  haveI := hG.smooth
  haveI := hG.separated
  haveI := hG.quasiCompact
  haveI := hG.geomConnected
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  refine hLB V G N hN x ϖ hϖ fun i e => ?_
  rcases e with _ | e
  · simp
  · exact mem_pow_of_thick_zero' G ϖ hϖ _ _ e (hx e i)
end ReciprocityTheory.ChartRestriction.G.DVR
