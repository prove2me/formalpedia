-- Prove2me | Theorems.hex_30.hex_37.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_hypothesis__ffd6c89908e4
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_hypothesis__ffd6c89908e4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:21.324836+00:00
-- url     : https://prove2.me/theorems/30378ba1-f291-5656-a3ed-c22a4c2d24b4
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf hypothesis  ffd6c89908e4: P2 M Formalism Main Notions Aux Block8 Pf hypothesis  ffd6c89908e4
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf hypothesis  ffd6c89908e4 construction uses the P2 M Formalism Main Notions Aux Block8 Pf hypothesis  ffd6c89908e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L581-L599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L581-L599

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

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_hypothesis__ffd6c89908e4 (X : Inst D L) (a b : HH D → ℤ) (hW : InWin L a b) (p : ℕ) (hp : p.Prime)
    (hpX : L.sc.X' ≤ (p : ℝ)) (hc0 : IsResidueClassZero D p) (hh : hP D p = 0) (j : ℕ) (s : HH D) (hs : s ∈ D.host.TT) :
    askP X a b p j s = 0 := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«hypothesis₂» := P2M_Formalism_MainNotions_AuxBlock8_Pf_hypothesis__ffd6c89908e4
