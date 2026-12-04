-- Prove2me | solution 1 for Formalism.L2.AlgTh.split_bound_of_xi_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:03:03.993527+00:00
-- url     : https://prove2.me/submissions/3be6fdec-84d7-4b88-9801-3942b6430032

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Theorems.hex_91.hex_f8.Thm_Formalism_L2_AlgTh_XiConnection_trace_eq
import Theorems.hex_b2.hex_2b.Thm_Formalism_L2_AlgTh_XiConnection_isQInt_conj
import Theorems.hex_c8.hex_25.Thm_Formalism_L2_AlgTh_XiConnection_not_dvd_trace
import Theorems.hex_1a.hex_b6.Thm_Formalism_L2_AlgTh_XiConnection_norm_qint_le
import Theorems.hex_e0.hex_03.Thm_Formalism_L2_AlgTh_XiConnection_dvd_of_norm_lt
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv
  dualLat linSubst relIdx)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open XiConnection
namespace Formalism.L2.AlgTh
theorem _root_.solution (h1 : XiEt) (h2 : XiConn) : SelfDualLatticeThetaPadicIntegrality := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hcm n _ _ h Λ hHerm hPos hLat hSD hSt θ hθ p _ hp2 hpd ι hIC hLN π hπ hππ
    Sa Sb hSa hSb Ψ hΨ κx _ r t N hr hN hpN hNt J _ v hv ν _ A hA
  have hp : p.Prime := Fact.out
  have hd7 : dK % 8 = 7 := hcm.2.2.1
  have hle : ‖ι (conj π)‖ ≤ 1 := norm_qint_le ι hd7 (isQInt_conj hπ)
  have hprod : ‖ι π‖ * ‖ι (conj π)‖ = ‖(p : ℂ_[p])‖ := by
    rw [← norm_mul, ← map_mul, hππ, map_natCast]
  rcases hle.lt_or_eq with hlt | heq
  · have hπle : ‖ι π‖ ≤ 1 := norm_qint_le ι hd7 hπ
    have hπ1 : ‖ι π‖ = 1 := by
      rcases hπle.lt_or_eq with hlt' | h'
      · exfalso
        obtain ⟨m, k, hmk⟩ := hπ
        have hT := not_dvd_trace hp hp2 hpd m k (hmk ▸ hππ)
        have htr := trace_eq dK m k
        rw [← hmk] at htr
        have h3 : ‖((2 * m + k : ℤ) : ℂ_[p])‖ < 1 := by
          rw [← map_intCast ι, ← htr, map_add]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt' hlt)
        exact hT (dvd_of_norm_lt _ h3)
      · exact h'
    have hpb : ‖ι (conj π)‖ = ‖(p : ℂ_[p])‖ := by rw [← hprod, hπ1, one_mul]
    exact h1 a₀ b₀ c₀ dK ha hdK lam hlam hcm n h Λ hHerm hPos hLat hSD hSt θ hθ p hp2 hpd ι hIC hLN π hπ hππ hlt
      Sa Sb hSa hSb Ψ hΨ κx r t N hr hN hpN hNt J v hv ν A (fun j x => (hA j x).trans hpb.le)
  · have hJ := h2 a₀ b₀ c₀ dK ha hdK lam hlam hcm n h Λ hHerm hPos hLat hSD hSt θ hθ p hp2 hpd ι hIC hLN π hπ hππ heq
      Sa Sb hSa hSb Ψ hΨ κx r t N hr hN hpN hNt J v hv ν A (fun j x => (hA j x).trans heq.le)
    intro κ
    rw [MvPowerSeries.coeff_C_mul, mul_left_comm, norm_mul]
    have hpn : ‖(p : ℂ_[p]) ^ Fintype.card n‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ p)
    calc _ ≤ 1 * 1 := mul_le_mul hpn (hJ κ) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
end Formalism.L2.AlgTh
