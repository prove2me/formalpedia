-- Prove2me | Theorems.hex_40.hex_e8.Thm_Formalism_MainNotions_BridgeLemma_separating_interval
-- name    : Formalism.MainNotions.BridgeLemma.separating_interval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:03:55.057257+00:00
-- url     : https://prove2.me/theorems/40e85dca-d16e-56d7-89df-ad56f9def515
-- title:
--   Bridge Lemma: separating interval
-- statement:
--   The Bridge Lemma construction uses the separating interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L269-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L269-L276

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

theorem Formalism.MainNotions.BridgeLemma.separating_interval (u u' : D.what₂.Word) (τ : D.what₂.Tau) (l : ℕ) (h : l < D.R.k - 2)
    (hne : D.s.letter u ⟨l, h⟩ ≠ D.s.letter u' ⟨l, h⟩) (hDel : 5 ≤ (D.s.Del : ℝ)) :
    IsCutS (uS D u τ) (uS D u' τ)
      (Set.Icc (5 / 2 - vOne D τ (l + 1)) ((D.s.Del : ℝ) / 2 - vOne D τ (l + 1))) := by sorry
