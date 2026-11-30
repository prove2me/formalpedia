-- Prove2me | Theorems.hex_10.hex_a8.Thm_GlobalTheory_BallVol_norm_inv_entry
-- name    : GlobalTheory.BallVol.norm_inv_entry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:27:29.099145+00:00
-- url     : https://prove2.me/theorems/10a8cb99-2a9f-5808-b9e1-a037733c8731
-- title:
--   Ball Vol: norm inv entry
-- statement:
--   The Ball Vol construction uses the norm inv entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarBallGrowthUnitaryJ.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarBallGrowthUnitaryJ.lean#L19-L28

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtInUJLeOfSignColumnsStatement
import Definitions.hex_cf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNetCardLeOfSubsetClosedBall
import Definitions.hex_a4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarBallGrowthUnitaryJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.BallVol

theorem GlobalTheory.BallVol.norm_inv_entry {n : ℕ} {ε : Fin n → Bool} (g : UJ ε) (i k : Fin n) :
    ‖uMat g⁻¹ i k‖ = ‖uMat g k i‖ := by sorry
