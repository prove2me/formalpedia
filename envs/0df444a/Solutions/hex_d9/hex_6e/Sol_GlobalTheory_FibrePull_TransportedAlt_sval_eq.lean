-- Prove2me | solution 1 for GlobalTheory.FibrePull.TransportedAlt.sval_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:44:14.592454+00:00
-- url     : https://prove2.me/submissions/990a1af1-8747-4162-8d4d-8ff67f473878

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
import Theorems.hex_a4.hex_55.Thm_GlobalTheory_FibrePull_toStkA_wv
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_09.hex_6f.Thm_GlobalTheory_FormalValue_toStkA_valR_eq_gs
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibrePull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {A : Type} [CommRing A] [IsLocalRing A]
variable {w : LB.Iso L' (L.pull F)} {p' : Y' ⟶ X'} {p : Y ⟶ X} {h : Y' ⟶ Y} {n : ℕ}
namespace GlobalTheory.FibrePull
namespace TransportedAlt
theorem _root_.solution (hp : p' ≫ F = h ≫ p) {a : SecP L' p' n} {t : SecP L p n} (H : TransportedAlt w a t h) (r : Sp A ⟶ Y')
    {j : L.ι} {k : L'.ι} (hj : ⊤ ≤ ((r ≫ p') ≫ F) ⁻¹ᵁ L.U j) (hk : ⊤ ≤ (r ≫ p') ⁻¹ᵁ L'.U k) :
    ArcPts.sval t (r ≫ h) j = wv w (r ≫ p') j k ^ n * ArcPts.sval a r k := by
  have hj' : ⊤ ≤ ((r ≫ h) ≫ p) ⁻¹ᵁ L.U j := by rwa [Category.assoc, ← hp, ← Category.assoc]
  apply toStkA_injective
  have e := H _ r (cpt A) (fun _ => j) (fun _ => k) (fun _ => hj trivial) (fun _ => hk trivial)
  rw [Fin.prod_univ_one, zpow_natCast, Units.val_pow_eq_pow_val] at e
  rw [map_mul, map_pow, toStkA_wv w _ hj hk]
  exact (FormalValue.toStkA_valR_eq_gs (r ≫ h) (LB.wchart L (fun _ : Fin 1 => p) (fun _ => j)) _
    (fun _ hz => Set.mem_iInter.2 fun _ => hj' hz) _).trans (e.trans (congrArg _
      (FormalValue.toStkA_valR_eq_gs r (LB.wchart L' (fun _ : Fin 1 => p') (fun _ => k)) _
        (fun _ hz => Set.mem_iInter.2 fun _ => hk hz) _).symm))
end TransportedAlt
end GlobalTheory.FibrePull
