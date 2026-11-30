-- Prove2me | Theorems.hex_19.hex_69.Thm_UpperTheory_Mu_tr_odd
-- name    : UpperTheory.Mu.tr_odd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:05:48.468056+00:00
-- url     : https://prove2.me/theorems/1969c74b-2355-4eb0-affb-1ddacc3c7e80
-- title:
--   Mu: tr odd
-- statement:
--   The Mu construction uses the tr odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RootsOfUnity/NuRecord.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RootsOfUnity/NuRecord.lean#L14-L20

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_63.hex_f9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuLe
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuQDUnit
import Definitions.hex_83.hex_5f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_SumFactorizationMulLogLe
import Definitions.hex_a1.hex_e1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WDvdQS
import Definitions.hex_97.hex_c9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_SplitNotDvd
import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions KStar.Tree
open UpperTheory UpperTheory.Mu

theorem UpperTheory.Mu.tr_odd (R : Ranks) : Odd (R.t * R.r) := by sorry
