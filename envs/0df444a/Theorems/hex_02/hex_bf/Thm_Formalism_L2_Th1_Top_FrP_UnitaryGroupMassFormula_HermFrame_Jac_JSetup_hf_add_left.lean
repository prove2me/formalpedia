-- Prove2me | Theorems.hex_02.hex_bf.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_Jac_JSetup_hf_add_left
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.hf_add_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:08:43.029184+00:00
-- url     : https://prove2.me/theorems/02bffe97-7913-4530-b544-0919c3144ced
-- title:
--   JSetup: hf add left
-- statement:
--   The JSetup construction uses the hf add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/ExistsUnitVec.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/ExistsUnitVec.lean#L49-L51

import Definitions.hex_47.hex_36.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_LocAbs
import Definitions.hex_d4.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_ExistsUnitVec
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
open Matrix
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac
open Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup
variable {K : Type*} [Field K] (S : JSetup K)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Jac.JSetup.hf_add_left (Γ : Matrix ι ι K) (x x' y : ι → K) : S.hf Γ (x + x') y = S.hf Γ x y + S.hf Γ x' y := by sorry
