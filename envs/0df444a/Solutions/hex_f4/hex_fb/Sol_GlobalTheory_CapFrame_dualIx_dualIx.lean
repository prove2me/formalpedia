-- Prove2me | solution 1 for GlobalTheory.CapFrame.dualIx_dualIx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:51:22.28391+00:00
-- url     : https://prove2.me/submissions/c977f659-fd2c-4f49-89a6-c24b0ce80f1c

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_75.hex_03.Thm_GlobalTheory_CapFrame_dualIx_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace GlobalTheory.CapFrame
theorem _root_.solution (i : Fin (2 * r + k + 1)) : dualIx k r (dualIx k r i) = i := by
  have := i.isLt
  apply Fin.ext
  rw [dualIx_val, dualIx_val]
  split_ifs <;> omega
end GlobalTheory.CapFrame
