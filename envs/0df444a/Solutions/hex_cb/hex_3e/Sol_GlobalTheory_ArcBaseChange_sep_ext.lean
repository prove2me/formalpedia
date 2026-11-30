-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.sep_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:17:19.874822+00:00
-- url     : https://prove2.me/submissions/b7eca0a8-fb2f-4d47-aaf2-d89e0826ea0b

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
import Theorems.hex_df.hex_2b.Thm_GlobalTheory_ArcBaseChange_fib_snd
import Theorems.hex_d2.hex_6e.Thm_GlobalTheory_ArcBaseChange_chart_iff
import Theorems.hex_de.hex_ed.Thm_GlobalTheory_ArcBaseChange_sval_pullFib
import Theorems.hex_3d.hex_c6.Thm_GlobalTheory_ArcBaseChange_isExtension_pullFib
import Theorems.hex_82.hex_94.Thm_GlobalTheory_FieldBaseChange_IsCoord_natural
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_FieldBaseChange_IsExtension_eq_of_coord
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
variable {K F : Type} [Field K] [Field F] [Algebra K F] {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp K ⟶ S}
  {L : LB G.left}
namespace GlobalTheory.ArcBaseChange
theorem _root_.solution (hG : IsSemiAbelian G) (hL : L.IsLB) {m : ℕ} {V : Type} (x : V → (Over.mk y ⟶ G))
    (τ : V → L.ι → K) (τ' : V → L.ι → F)
    (h : ∀ s : SecP L (pullback.fst G.hom y) m, (∀ v, HasVal s (fib (x v)) (τ v) 0) → ∀ i, s.f i = 0)
    (s : SecP L (pullback.fst G.hom (spMap (algebraMap K F) ≫ y)) m)
    (hs : ∀ v, HasVal s (fib (toSmall y (algebraMap K F) ≫ x v)) (τ' v) 0) (i) : s.f i = 0 := by
  have hE := isExtension_pullFib (F := F) (y := y) hG hL m
  have e : (show SecM (pullback.snd G.hom (spMap (algebraMap K F) ≫ y)) L _ m from s) = 0 := by
    refine hE.eq_of_coord fun ℓ Λ hΛ => ?_
    rw [map_zero]
    refine SecOver.ext _ _ (h _ fun v j hj => ?_)
    have hj' := (chart_iff (algebraMap K F) L (x v) j).2 hj
    have := IsCoord.natural (a' := (algebraMap K F).toSemilinearMap) hE.span hΛ (Λ' := ℓ.toAddMonoidHom)
      (fun c v => by
        show ℓ (c * algebraMap K F v) = ℓ c * v
        rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm])
      (evalAt _ m _ (fib_snd (x v)) j hj) (evalAt _ m _ (fib_snd _) j hj')
      (fun t => sval_pullFib _ t (x v) j hj') s
    refine this.symm.trans ?_
    refine (congrArg ℓ (hs v j hj')).trans ?_
    rw [zero_mul, zero_mul, map_zero]
  exact congrArg (fun t : SecP L _ m => t.f i) e
end GlobalTheory.ArcBaseChange
