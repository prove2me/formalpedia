-- Prove2me | solution 1 for Formalism.L2.Th1.GD.CharacterSeparation.sqrt_norm_p_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:23:37.770911+00:00
-- url     : https://prove2.me/submissions/3a9a8882-7e8d-45b0-8fba-bd9bde4f961b

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_68.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_AgreeOnAdjoin
import Theorems.hex_a9.hex_1f.Thm_Formalism_L2_Th1_GD_CharacterSeparation_norm_p_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.GD.CharacterSeparation
namespace Formalism.L2.Th1.GD.CharacterSeparation
theorem _root_.solution (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ ^ (1 / 2 : ℝ) < 1 :=
  Real.rpow_lt_one (norm_nonneg _) (norm_p_lt p) (by norm_num)
end Formalism.L2.Th1.GD.CharacterSeparation
