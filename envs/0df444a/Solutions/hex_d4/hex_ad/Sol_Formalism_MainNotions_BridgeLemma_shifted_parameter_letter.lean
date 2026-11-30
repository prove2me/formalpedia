-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.shifted_parameter_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:41:22.283923+00:00
-- url     : https://prove2.me/submissions/573e738a-a23d-4e9e-825d-cc76903bb77f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (u : D.what₂.Word) (τ : D.what₂.Tau) (l : ℕ) (h : l < D.R.k - 2) :
    uS D u τ ⟨l + 1, by omega⟩ =
      (((D.hc τ).v ⟨l, by omega⟩ : ℚ) : ℝ) - 1 / 2 - (if D.s.letter u ⟨l, h⟩ then (D.s.Del : ℝ) else 0) := by
  unfold uS
  rw [D.s.u_letter u τ l h, D.hcW_v]
  split_ifs <;> push_cast <;> ring
end Formalism.MainNotions.BridgeLemma
