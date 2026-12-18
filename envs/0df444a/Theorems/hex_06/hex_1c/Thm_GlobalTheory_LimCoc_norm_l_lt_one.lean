-- Prove2me | Theorems.hex_06.hex_1c.Thm_GlobalTheory_LimCoc_norm_l_lt_one
-- name    : GlobalTheory.LimCoc.norm_l_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:03:01.214896+00:00
-- url     : https://prove2.me/theorems/061c8b84-f74b-5ff1-b217-45a7ed77f972
-- title:
--   Lim Coc: norm l lt one
-- statement:
--   The Lim Coc construction uses the norm l lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCocycleOfPadicLimitOfApproxCocycles.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCocycleOfPadicLimitOfApproxCocycles.lean#L9-L15

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_23.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCocycleOfPadicLimitOfApproxCocycles
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory GlobalTheory.LimCoc

theorem GlobalTheory.LimCoc.norm_l_lt_one (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : Qbar l)‖ < 1 := by sorry
