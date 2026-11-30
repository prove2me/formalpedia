-- Prove2me | Theorems.hex_40.hex_b0.Thm_Formalism_MainNotions_AuxBlock8_Pf_excl_small_of_ge
-- name    : Formalism.MainNotions.AuxBlock8.Pf.excl_small_of_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:59:25.776404+00:00
-- url     : https://prove2.me/theorems/40b0da7e-8c6b-5ff9-a2e6-b58545e50597
-- title:
--   Pf: excl small of ge
-- statement:
--   The Pf construction uses the excl small of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L561-L567
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L561-L567

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.excl_small_of_ge (X : Inst D L) (a b : HH D → ℤ) (hW : InWin L a b) (p : ℕ) (hp : p.Prime)
    (hpX : L.sc.X' ≤ (p : ℝ)) (j : ℕ) (s : HH D) (hs : s ∈ D.host.TT) (e : ℕ) (hx : Excl D p s e) :
    (a s : ℝ) / (p : ℝ) ^ e ≤ fill X b j (partner D p s e) := by sorry
