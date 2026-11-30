-- Prove2me | solution 1 for Formalism.L2.Th1.E.Joints.map_phFF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:16:12.924066+00:00
-- url     : https://prove2.me/submissions/a915b99d-1bb7-43a6-8cf0-3b07ff8a62cc

import Definitions.hex_3a.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementX
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Theorems.hex_f0.hex_1b.Thm_P2M_Formalism_L2_Th1_E_Joints_map_lgF__e341924aea8f
import Theorems.hex_40.hex_09.Thm_Formalism_L2_Th1_E_Joints_cc_lU
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_c7.hex_2f.Thm_Formalism_L2_Th1_A_seriesMap
import Theorems.hex_f8.hex_c3.Thm_Formalism_L2_Th1_B_Map_map_lU
import Theorems.hex_50.hex_43.Thm_Formalism_L2_Th1_B_Map_map_sigS
import Theorems.hex_88.hex_a3.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_wpReg_eq
import Theorems.hex_12.hex_d4.Thm_Formalism_L2_Th1_D_FAux_cc_arg
import Theorems.hex_43.hex_73.Thm_Formalism_L2_Th1_F_seriesMap
import Theorems.hex_dc.hex_43.Thm_P2M_Formalism_L2_Th1_B_Map_map_fLog__61ca95a60c85
import Theorems.hex_72.hex_7a.Thm_P2M_Formalism_L2_Th1_B_Map_map_psubst__d587dd5fe1df
import Theorems.hex_3b.hex_a4.Thm_P2M_Formalism_L2_Th1_D_BiextensionSums_map_lgF__08bf31594570


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E Formalism.L2.Th1.E.Joints
open Formalism.L2.Th1.E
open Formalism.L2.Th1.D (phFF thetaS)
open Formalism.InvariantFactorPaths.G7 (lgF)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
namespace Formalism.L2.Th1.E.Joints
theorem _root_.solution {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (φ : K →+* K')
    {l : ℕ} (hl : 2 ≤ l) (g2 g3 s2 ε : K) :
    PowerSeries.map φ (phFF l g2 g3 s2 ε) = phFF l (φ g2) (φ g3) (φ s2) (φ ε) := by
  unfold phFF
  rw [map_sub, map_add, map_neg, Formalism.L2.Th1.B.Map.map_psubst' φ (Formalism.L2.Th1.D.FAux.cc_arg hl ε),
    Formalism.L2.Th1.B.Map.map_sigS, Formalism.L2.Th1.D.CurveNormEndomorphisms.wpReg_eq,
    (Formalism.L2.Th1.F.seriesMap _ _ φ g2 g3 0 0).2.2.1, ← Formalism.L2.Th1.D.CurveNormEndomorphisms.wpReg_eq,
    map_mul, map_mul, map_pow, map_mul, PowerSeries.map_C, PowerSeries.map_C, map_lgF',
    Formalism.L2.Th1.B.Map.map_fLog' φ (cc_lU hl), Formalism.L2.Th1.B.Map.map_lU, map_lgF', map_div₀, map_ofNat]
end Formalism.L2.Th1.E.Joints
