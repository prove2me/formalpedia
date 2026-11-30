-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.intS_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:28:26.814515+00:00
-- url     : https://prove2.me/submissions/5d6f3267-f18c-4994-bddd-830a99156e79

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_6f.hex_12.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_one
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] {V : VF C} {τ : Type}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution {f : MvPowerSeries τ C} (hf : IntS V f) (n : ℕ) : IntS V (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact intS_one
  | succ n ih => rw [pow_succ]; exact intS_mul ih hf
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
