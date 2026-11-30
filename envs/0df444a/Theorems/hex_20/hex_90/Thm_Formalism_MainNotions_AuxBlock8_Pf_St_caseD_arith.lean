-- Prove2me | Theorems.hex_20.hex_90.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_caseD_arith
-- name    : Formalism.MainNotions.AuxBlock8.Pf.St.caseD_arith
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:46:08.28413+00:00
-- url     : https://prove2.me/theorems/2090e360-9e70-5d46-a758-f8592fb6a76d
-- title:
--   St: case D arith
-- statement:
--   The St construction uses the case D arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L497-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean#L497-L543

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.St.caseD_arith (N n nd r lx b' G u c c0 kQ S1 Dw C31 Pr2 tc C : ℝ)
    (hN : 1 ≤ N) (hn0 : 0 ≤ n) (_hnd0 : 0 ≤ nd) (hr : 1 ≤ r) (hlx : 1 ≤ lx) (hb : 1 ≤ b') (hnG : n ≤ N * G)
    (hnd : nd ≤ N * (C31 * lx)) (hGu : G * u ≤ b') (hc0' : 0 ≤ c) (hcu : c ≤ u) (hc03 : c0 ≤ 3 * b')
    (hc00 : 0 ≤ c0) (hkQ : kQ ≤ b') (hS1 : 0 ≤ S1) (hDw0 : 0 ≤ Dw) (hDw : Dw ≤ b') (hPr2 : 0 ≤ Pr2)
    (htc : 0 ≤ tc) (hC31 : 0 ≤ C31) (hC1 : tc * r ≤ C) (hC2 : 2 * Pr2 + 4 * tc + 160 * C31 + 7 ≤ C) :
    Pr2 * r * (N * b' + n * u) + (tc * r * N * (S1 + c0 + kQ) + 2 * r * n * c + 1) +
      (40 * nd * Dw + 2 * r * n * c + r * (40 * nd) * c0 + 1) + 1 ≤ N * (C * r * b' * lx + C * lx * S1) := by sorry
