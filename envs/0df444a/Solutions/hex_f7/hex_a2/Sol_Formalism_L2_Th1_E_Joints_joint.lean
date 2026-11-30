-- Prove2me | solution 1 for Formalism.L2.Th1.E.Joints.joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:17:20.395167+00:00
-- url     : https://prove2.me/submissions/23d420ba-a81c-4e35-bf10-b3dd509c1534

import Definitions.hex_3a.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementX
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Theorems.hex_d9.hex_de.Thm_Formalism_L2_Th1_E_Joints_map_phFF
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_90.hex_c9.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_subst
import Theorems.hex_0a.hex_35.Thm_Formalism_L2_Th1_D_FAux_cc_phFF
import Theorems.hex_df.hex_c7.Thm_Formalism_L2_Th1_D_FAux_thetaS_map
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E Formalism.L2.Th1.E.Joints
open Formalism.L2.Th1.E
open Formalism.L2.Th1.D (phFF thetaS)
open Formalism.InvariantFactorPaths.G7 (lgF)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
namespace Formalism.L2.Th1.E.Joints
theorem _root_.solution (hV : VIntegral) (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (hl2 : l ≠ 2)
    (hW : IntCurve (curveL l L ι)) (g2 g3 s2 ε : MaximalUnramifiedExtension l) (h2 : (g2 : ℂ_[l]) = ι L.g₂)
    (h3 : (g3 : ℂ_[l]) = ι L.g₃) (hs2 : (s2 : ℂ_[l]) = ι (Formalism.L2.Th1.F.s2 L)) (hε : ‖ε‖ = 1)
    (hθ : ∀ n, ‖PowerSeries.coeff n (thetaS l g2 g3 ε)‖ ≤ 1)
    (ω₀ : ℂ) (hω : ω₀ ∈ L.lattice) (hω2 : ω₀ / 2 ∉ L.lattice)
    (s : ℂ) (N : ℕ) (hN : 0 < N) (hlN : ¬ l ∣ N) (hs : (N : ℂ) * s ∈ L.lattice) :
    ∃ V : PowerSeries ℂ_[l], IntS V ∧
      (Formalism.DworkPowerSeriesWeights.mvExp (-(PowerSeries.map (MaximalUnramifiedExtension l).subtype (phFF l g2 g3 s2 ε))) : PowerSeries ℂ_[l]) * V =
        (PowerSeries.map (ι : ℂ →+* ℂ_[l])
          (Formalism.L2.Th1.F.taylor0 (Formalism.L2.Th1.F.opU L s (Formalism.L2.Th1.F.th0 L (ω₀ / 2))))).subst
          (C (ε : ℂ_[l]) * lgF ℂ_[l] l) := by
  have hp : l.Prime := Fact.out
  have hθ' : ∀ n, ‖coeff n (thetaS l (ι L.g₂) (ι L.g₃) (ε : ℂ_[l]))‖ ≤ 1 := by
    intro n
    have := Formalism.L2.Th1.D.FAux.thetaS_map (MaximalUnramifiedExtension l).subtype hp.two_le g2 g3 ε
    have e : thetaS l (ι L.g₂) (ι L.g₃) (ε : ℂ_[l]) = PowerSeries.map (MaximalUnramifiedExtension l).subtype (thetaS l g2 g3 ε) := by
      rw [this, ← h2, ← h3]; rfl
    rw [e, PowerSeries.coeff_map]
    exact hθ n
  refine ⟨_, hV l L ι hl2 hW (ε : ℂ_[l]) hε hθ' ω₀ hω hω2 s N hN hlN hs, ?_⟩
  rw [map_phFF (MaximalUnramifiedExtension l).subtype hp.two_le]
  change (Formalism.L2.Th1.B.fExp (-(phFF l (g2 : ℂ_[l]) (g3 : ℂ_[l]) (s2 : ℂ_[l]) (ε : ℂ_[l])))) * _ = _
  rw [h2, h3, hs2, ← mul_assoc, ← Formalism.L2.Th1.B.fExp_add
    (by rw [map_neg]; exact neg_eq_zero.2 (Formalism.L2.Th1.D.FAux.cc_phFF hp.two_le _ _ _ _))
    (Formalism.L2.Th1.D.FAux.cc_phFF hp.two_le _ _ _ _), neg_add_cancel]
  have : Formalism.L2.Th1.B.fExp (0 : PowerSeries ℂ_[l]) = 1 := by
    have h := Formalism.L2.Th1.B.fExp_add (K := ℂ_[l]) (ι := Unit) (f := 0) (g := 0) (map_zero _) (map_zero _)
    rw [add_zero] at h
    have hc : MvPowerSeries.constantCoeff (Formalism.L2.Th1.B.fExp (0 : MvPowerSeries Unit ℂ_[l])) = 1 := by
      unfold Formalism.L2.Th1.B.fExp
      rw [PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (map_zero _))]
      rw [finsum_eq_single _ 0 (fun n hn => by simp [hn])]
      simp
    have hne : Formalism.L2.Th1.B.fExp (0 : MvPowerSeries Unit ℂ_[l]) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hc; exact zero_ne_one hc
    exact (mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm))
  rw [this, one_mul]
end Formalism.L2.Th1.E.Joints
