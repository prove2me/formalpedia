-- Prove2me | Theorems.hex_31.hex_24.Thm_GlobalTheory_IntMatSep_nilp_eq_zero_of_commute_sep
-- name    : GlobalTheory.IntMatSep.nilp_eq_zero_of_commute_sep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:58:08.024033+00:00
-- url     : https://prove2.me/theorems/3124ce4f-db61-5e06-b5c2-5727619875cf
-- title:
--   Int Mat Sep: nilp eq zero of commute sep
-- statement:
--   The Int Mat Sep construction uses the nilp eq zero of commute sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemIntegralOfCommuteSeparableReduction.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemIntegralOfCommuteSeparableReduction.lean#L42-L51

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegralOfCommuteSeparableReduction
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.IntMatSep

theorem GlobalTheory.IntMatSep.nilp_eq_zero_of_commute_sep {K : Type} [Field K] {n : ℕ}
    {A N : Matrix (Fin n) (Fin n) K} (hA : A.charpoly.Separable) (hN : IsNilpotent N) (hc : Commute A N) :
    N = 0 := by sorry
