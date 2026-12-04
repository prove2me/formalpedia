-- Prove2me | solution 1 for GlobalTheory.ThetaExtend.eq_of_gs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:46:21.779345+00:00
-- url     : https://prove2.me/submissions/618a000e-266c-4d28-bbd7-b45aa9d1f2db

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIso
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_c9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoThrough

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
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
variable {X T Y : Scheme.{0}} [IsIntegral T] {f : Y ⟶ T} {y : Y}
namespace GlobalTheory.ThetaExtend
theorem _root_.solution (hg : ∀ V : T.Opens, (V : Set T).Nonempty → f y ∈ V) {W : T.Opens} (hW : f y ∈ W) {a b : Γ(T, W)}
    (h : gs f y W a = gs f y W b) : a = b := by
  rw [gs_eq f y W hW, gs_eq f y W hW, ← sub_eq_zero, ← map_sub, ← map_sub] at h
  by_contra h0
  have hne : ((T.basicOpen (a - b) : T.Opens) : Set T).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun e => h0 (sub_eq_zero.1 ((basicOpen_eq_bot_iff _).1 (SetLike.coe_injective e)))
  have h1 : y ∈ f ⁻¹ᵁ T.basicOpen (a - b) := hg _ hne
  rw [Scheme.preimage_basicOpen] at h1
  exact ((Y.mem_basicOpen _ y hW).1 h1).ne_zero h
end GlobalTheory.ThetaExtend
