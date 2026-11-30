-- Prove2me | solution 1 for GlobalTheory.LeastVar.dOp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:32.226285+00:00
-- url     : https://prove2.me/submissions/67037bf2-0c80-4d47-abc1-3bfb6d0f1d0f

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
import Theorems.hex_8a.hex_df.Thm_GlobalTheory_LeastVar_opN_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.LeastVar
namespace GlobalTheory.LeastVar
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) : dOp (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  show Real.log (opN (1 : Matrix (Fin n) (Fin n) ℂ)) = 0
  rw [opN_one hn, Real.log_one]
end GlobalTheory.LeastVar
