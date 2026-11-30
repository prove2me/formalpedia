-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.smulS_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:01:29.30301+00:00
-- url     : https://prove2.me/submissions/740def2c-d19d-480e-993b-5a294fc25fb4

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution {m : ℤ} {f : ℤ → V} (hf : LB m f) (K : ℕ) :
    smulS ((PowerSeries.X : PowerSeries LL) ^ K) f = fun k => f (k - K) := by
  funext k
  unfold smulS
  rw [finsum_eq_single _ K]
  · rw [PowerSeries.coeff_X_pow_self, one_smul]
  · intro j hj
    rw [PowerSeries.coeff_X_pow, if_neg hj, zero_smul]
end Formalism.MainNotions.N.Ln34.CrystallineExponents
