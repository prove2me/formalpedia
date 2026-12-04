-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.wv_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:26.956341+00:00
-- url     : https://prove2.me/submissions/817ca7ab-cb01-46ed-b8be-31ce2068e8a0

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Theorems.hex_64.hex_26.Thm_GlobalTheory_ArcPts_Transfer_toStkA_wv
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R] [IsLocalRing R]
variable {w : LB.Iso L' (L.pull F)} {x : Sp R ⟶ X'}
namespace GlobalTheory.ArcPts.Transfer
theorem _root_.solution (hw : w.IsGen) (hL : L.IsLB) {j : L.ι} {k k' : L'.ι} (hj : F (x (cpt R)) ∈ L.U j)
    (hk : x (cpt R) ∈ L'.U k) (hk' : x (cpt R) ∈ L'.U k') :
    wv w x j k * valR x (L'.U k ⊓ L'.U k') (L'.g k k').val = wv w x j k' := by
  apply toStkA_injective
  rw [map_mul, toStkA_wv hj hk, toStkA_wv hj hk',
    toStkA_valR x (L'.U k ⊓ L'.U k') _ ((top_le_iff_cpt _ _).2 ⟨hk, hk'⟩),
    (isGen_iff w).1 hw _ x _ j j k k' hj hj hk hk', gm_self hL (x ≫ F) _ hj, one_mul, ← Units.val_mul,
    inv_mul_cancel_comm]
end GlobalTheory.ArcPts.Transfer
