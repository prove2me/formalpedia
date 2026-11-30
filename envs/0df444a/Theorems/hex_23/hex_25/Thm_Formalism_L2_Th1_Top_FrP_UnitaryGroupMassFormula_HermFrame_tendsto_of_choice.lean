-- Prove2me | Theorems.hex_23.hex_25.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_tendsto_of_choice
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.tendsto_of_choice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:09:33.282892+00:00
-- url     : https://prove2.me/theorems/23255dbd-5f59-48af-9e02-88703f2da648
-- title:
--   Herm Frame: tendsto of choice
-- statement:
--   The Herm Frame construction uses the tendsto of choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/MkLeOfDenseRange.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/MkLeOfDenseRange.lean#L8-L19

import Definitions.hex_58.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_IsUnitaryK
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Cardinal
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.tendsto_of_choice {X Y : Type} [MetricSpace X] (f : Y → X) (x : X) (u : ℕ → Y)
    (hu : ∀ k : ℕ, dist x (f (u k)) < 1 / ((k : ℝ) + 1)) :
    Filter.Tendsto (fun k => f (u k)) Filter.atTop (nhds x) := by sorry
