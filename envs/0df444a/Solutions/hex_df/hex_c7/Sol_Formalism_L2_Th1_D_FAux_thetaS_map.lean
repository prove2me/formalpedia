-- Prove2me | solution 1 for Formalism.L2.Th1.D.FAux.thetaS_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:08.999582+00:00
-- url     : https://prove2.me/submissions/585e421a-5803-4b3a-a30d-32d96fd12b63

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_d3.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementF
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Theorems.hex_68.hex_ac.Thm_Formalism_L2_Th1_D_FAux_uSer_map
import Theorems.hex_12.hex_d4.Thm_Formalism_L2_Th1_D_FAux_cc_arg
import Theorems.hex_08.hex_b0.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_map_lgF
import Theorems.hex_5d.hex_7f.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_map_lgF
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_72.hex_7a.Thm_P2M_Formalism_L2_Th1_B_Map_map_psubst__d587dd5fe1df


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension cW wpNum wpDen uSer)
open Formalism.L2.Th1.D.FAux
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
variable [CharZero K] [CharZero K']
namespace Formalism.L2.Th1.D.FAux
theorem _root_.solution {l : ℕ} (hl : 2 ≤ l) (g2 g3 ε : K) :
    PowerSeries.map φ (thetaS l g2 g3 ε) = thetaS l (φ g2) (φ g3) (φ ε) := by
  unfold thetaS
  rw [Formalism.L2.Th1.B.Map.map_psubst' φ (cc_arg hl ε), uSer_map, map_mul, PowerSeries.map_C,
    Formalism.InvariantFactorPaths.G7.FormalGroupLaws.map_lgF]
end Formalism.L2.Th1.D.FAux
