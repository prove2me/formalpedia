-- Prove2me | solution 1 for GlobalTheory.BesselFrame.blockW_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:50:07.392195+00:00
-- url     : https://prove2.me/submissions/058f9d3a-1692-42ca-8723-5acb5a589f09

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_48.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_FrameInvMulVecNegativeVector
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplement
import Theorems.hex_3f.hex_bc.Thm_PI_HwUniqW_Hpk_blockW_comm
import Theorems.hex_1b.hex_19.Thm_PI_HwUniqW_blockW_conjTranspose
import Theorems.hex_95.hex_17.Thm_PI_HwUniqW_blockW_mul
import Theorems.hex_c1.hex_49.Thm_PI_HwUniqW_blockW_one
import Theorems.hex_9f.hex_d7.Thm_PI_HwUniqW_mem_UJset_allPos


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
open GlobalTheory GlobalTheory.BesselFrame
open Formalism.FourierDecayAlt.P.SettingConstruction
open PI.UpqRep PI.HwUniqW
variable {k r : ℕ}
namespace GlobalTheory.BesselFrame
theorem _root_.solution {x : Matrix (Fin k) (Fin k) ℂ} (hx : x ∈ UJset (allPos k)) :
    blockW k r x ∈ UH (Hpk k r) := by
  show (blockW k r x)ᴴ * Hpk k r * blockW k r x = Hpk k r
  rw [blockW_conjTranspose, ← Hpk_blockW_comm, Matrix.mul_assoc, blockW_mul, mem_UJset_allPos.mp hx,
    blockW_one, Matrix.mul_one]
end GlobalTheory.BesselFrame
