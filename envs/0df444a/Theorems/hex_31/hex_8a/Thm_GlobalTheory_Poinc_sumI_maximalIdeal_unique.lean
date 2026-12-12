-- Prove2me | Theorems.hex_31.hex_8a.Thm_GlobalTheory_Poinc_sumI_maximalIdeal_unique
-- name    : GlobalTheory.Poinc.sumI_maximalIdeal_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:39:02.670742+00:00
-- url     : https://prove2.me/theorems/318a80e1-6a7e-516f-8c4f-babedb9c197a
-- title:
--   Poinc: sum I maximal Ideal unique
-- statement:
--   The Poinc construction uses the sum I maximal Ideal unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicSumMaximalIdealUniqueNoetherianLocal.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicSumMaximalIdealUniqueNoetherianLocal.lean#L8-L27

import Mathlib
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_df.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicSumMaximalIdealUniqueNoetherianLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.UT
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.sumI_maximalIdeal_unique :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (Ix : Type) (x : Ix → R) (s s' : R),
      SumI (maximalIdeal R) x s → SumI (maximalIdeal R) x s' → s = s' := by sorry
