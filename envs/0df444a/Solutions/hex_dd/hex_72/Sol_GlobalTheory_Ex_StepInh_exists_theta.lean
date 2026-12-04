-- Prove2me | solution 1 for GlobalTheory.Ex.StepInh.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:54:18.016823+00:00
-- url     : https://prove2.me/submissions/0f621855-2605-4cb8-824e-8ac0d4f1f39d

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fb.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_fe.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidArc
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_3c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionTwistTsumNormGe
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumMapPowerSeriesMkFinsum
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsComplexCmAbelianObject
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MemOfIsIntegralElem
import Theorems.hex_07.hex_e5.Thm_GlobalTheory_Ex_StepInh_exists_sum
import Theorems.hex_57.hex_43.Thm_GlobalTheory_Ex_StepInh_halfSq_nonneg
import Theorems.hex_e9.hex_4e.Thm_GlobalTheory_Ex_StepInh_finite_halfSq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ToricData GlobalTheory.HostModel GlobalTheory.HostModel.ConjDual GlobalTheory.Ex.ValInh
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.Ex.StepInh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Geo.Tor.Level H}
  {k : Type} [Field k] {K : Type} [Field K] (i : PowerSeries k →+* K) {ζ r : ℕ → Kˣ}
  (hp : ∀ n, 0 < n → IsPrimitiveRoot (ζ n) n) (hr : ∀ n, 0 < n → (r n : K) ^ n = i PowerSeries.X)
include hp hr
namespace GlobalTheory.Ex.StepInh
theorem _root_.solution (m : ℕ) (x : HypLattice H) : ∃ v : K, 0 < m →
    (∀ S : ValuationSubring K, (∀ r, i r ∈ S) → v ∈ S) ∧
      ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] (gam : K →+* C),
        (∀ f, ‖gam (i f)‖ ≤ 1) → ‖gam (i PowerSeries.X)‖ < 1 → HasSum (fun χ => (thTerm l (Units.map gam.toMonoidHom (ζ (m ^ 2)))
          (Units.map gam.toMonoidHom (r (m ^ 2))) m x χ : C)) (gam v) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨0, fun h => absurd h (lt_irrefl _)⟩
  have hm2 := pow_pos hm 2
  obtain ⟨v, h₁, h₂⟩ := exists_sum i (r (m ^ 2)) hm2 (hr _ hm2) hm2
    (fun χ : 𝓞 E => (ζ (m ^ 2) ^ (m * toDual H x.2 χ - ((m ^ 2 - 1) / 2 : ℕ) * toDual H x.2 x.1) : Kˣ))
    (fun χ => by rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      (hp _ hm2).pow_eq_one, one_zpow, Units.val_one])
    (fun χ => (halfSq l (x.1 + m • χ)).toNat) fun t => (finite_halfSq l x.1 hm t).subset fun χ h => Int.toNat_le.1 h
  refine ⟨v, fun _ => ⟨h₁, fun C _ _ _ gam a b => (congrArg (HasSum · _) (funext fun χ => ?_)).mp (h₂ C gam a b)⟩⟩
  rw [thTerm, ← map_zpow, Units.val_mul, ← Int.toNat_of_nonneg (halfSq_nonneg l (x.1 + m • χ)), zpow_natCast,
    Int.toNat_natCast, Units.val_pow_eq_pow_val]
  rfl
end GlobalTheory.Ex.StepInh
