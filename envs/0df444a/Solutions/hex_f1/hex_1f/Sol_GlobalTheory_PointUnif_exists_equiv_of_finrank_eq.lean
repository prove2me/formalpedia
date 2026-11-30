-- Prove2me | solution 1 for GlobalTheory.PointUnif.exists_equiv_of_finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:18:12.90788+00:00
-- url     : https://prove2.me/submissions/3907f429-3113-492a-80d9-4f4565787169

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueTangentLift
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EpsPtScaleZero
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_bc.hex_49.Thm_GlobalTheory_EigenSplit_eigenEquiv_symm_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointUnif
open GlobalTheory.EigenSplit
namespace GlobalTheory.PointUnif
theorem _root_.solution {O K J V V' : Type} [CommRing O] [Field K] [Fintype J] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [Module.Finite K V] [Module.Finite K V'] {σ : J → O →+* K} (hs : IsSplitting σ)
    (ρ : O →+* Module.End K V) (ρ' : O →+* Module.End K V')
    (h : ∀ i, Module.finrank K (eigenSub ρ (σ i)) = Module.finrank K (eigenSub ρ' (σ i))) :
    ∃ e : V ≃ₗ[K] V', ∀ a x, e (ρ a x) = ρ' a (e x) := by
  classical
  let k : ∀ i, eigenSub ρ (σ i) ≃ₗ[K] eigenSub ρ' (σ i) := fun i => LinearEquiv.ofFinrankEq _ _ (h i)
  refine ⟨(eigenEquiv hs ρ).trans ((LinearEquiv.piCongrRight k).trans (eigenEquiv hs ρ').symm), fun a x => ?_⟩
  obtain ⟨v, rfl⟩ := (eigenEquiv hs ρ).symm.surjective x
  have key : ∀ {W : Type} [AddCommGroup W] [Module K W] (r : O →+* Module.End K W) (v : ∀ i, eigenSub r (σ i)),
      r a ((eigenEquiv hs r).symm v) = (eigenEquiv hs r).symm fun i => σ i a • v i := by
    intro W _ _ r v
    rw [eigenEquiv_symm_apply, eigenEquiv_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => mem_eigenSub.1 (v i).2 a
  rw [key]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [key]
  congr 1
  funext i
  simp
end GlobalTheory.PointUnif
