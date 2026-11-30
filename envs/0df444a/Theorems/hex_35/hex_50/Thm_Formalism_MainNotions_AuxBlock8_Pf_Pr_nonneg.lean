-- Prove2me | Theorems.hex_35.hex_50.Thm_Formalism_MainNotions_AuxBlock8_Pf_Pr_nonneg
-- name    : Formalism.MainNotions.AuxBlock8.Pf.Pr_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:45:35.375489+00:00
-- url     : https://prove2.me/theorems/3550c143-d338-5492-b9a5-4108bf84e11d
-- title:
--   Pf: Pr nonneg
-- statement:
--   The Pf construction uses the Pr nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L185-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L185-L207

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

theorem Formalism.MainNotions.AuxBlock8.Pf.Pr_nonneg (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (b : HH D → ℤ)
    (p : ℕ) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (t0 : HH D) : 0 ≤ Pr X K b p j t0 := by sorry
