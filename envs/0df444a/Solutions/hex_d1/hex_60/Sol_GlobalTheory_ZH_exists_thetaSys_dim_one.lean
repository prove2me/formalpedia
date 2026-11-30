-- Prove2me | solution 1 for GlobalTheory.ZH.exists_thetaSys_dim_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:34:01.727876+00:00
-- url     : https://prove2.me/submissions/1947e86c-36f1-4364-a31c-b72abde3e6a1

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_b7.hex_ab.Thm_GlobalTheory_ZH_ThetaSys_exists_admissible_isEulerSystem
import Theorems.hex_c1.hex_45.Thm_GlobalTheory_ZH_hasTests_heisSys_one
import Theorems.hex_9b.hex_75.Thm_P2M_GlobalTheory_ZH_heisSys___ne_one_04d4f5c27b5f
import Theorems.hex_e5.hex_de.Thm_GlobalTheory_ZH_AwayBase_isUnit_natCast
import Theorems.hex_34.hex_0f.Thm_GlobalTheory_ZH_AwayBase_exists_isPrimitiveRoot
import Theorems.hex_e8.hex_1f.Thm_GlobalTheory_ZH_AwayBase_exists_point
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
namespace GlobalTheory.ZH
theorem _root_.solution {r N : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) (hodd : Odd N) :
    ∃ (o Ω : Type) (_ : CommRing o) (_ : Field Ω) (_ : Algebra o Ω) (_ : ArithBase o Ω) (S : ThetaSys o Ω),
      S.g = 1 ∧ S.N = N ∧ S.r = r ∧ Nat.card S.J = N ∧ (∃ a, S.ρ a ≠ 1) ∧ S.HasTests ∧
      ∃ (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), S.admitted M U₀ ∧ S.IsEE M U₀ EE ∧
        ∀ (p : ℕ) [Fact p.Prime], p.Coprime (r * N) →
          ∃ (z : M.Z) (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p),
            M.Cen U₀ z y ∧ S.At M y y₀ ∧ (∀ a, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) ∧ Nonempty (S.Test p y₀) := by
  haveI : NeZero (r * N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  obtain ⟨ζ, hζ⟩ := AwayBase.exists_isPrimitiveRoot (r * N) ((r * N) ^ 2)
  let S := heisSys (FractionRing (AwayBase (CyclotomicField ((r * N) ^ 2) ℚ) (r * N))) hN hr hζ
    (AwayBase.isUnit_natCast _ _) hodd 1 one_ne_zero
  obtain ⟨M, U, EE, h1, h2, h3⟩ := S.exists_admissible_isEulerSystem rfl (fun _ => by simp [S, heisSys])
    fun _ _ => by simp [S, heisSys]
  exact ⟨_, _, _, _, _, inferInstance, S, rfl, rfl, rfl, Nat.card_zmod N, ⟨_, heisSys_ρ_ne_one _ _ _ _ _ _ _ _⟩,
    hasTests_heisSys_one _ _ _ _ _ _, M, U, EE, h1, h2, fun p _ hp => h3 p (AwayBase.exists_point _ _ p hp)⟩
end GlobalTheory.ZH
