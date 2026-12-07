-- Prove2me | Theorems.hex_40.hex_98.Thm_GlobalTheory_T_exists_prime_notInert_place_of_mem
-- name    : GlobalTheory.T.exists_prime_notInert_place_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:05:41.51024+00:00
-- url     : https://prove2.me/theorems/4098d9c8-b3f4-5e21-a29e-87e598f5a473
-- title:
--   T: exists prime not Inert place of mem
-- statement:
--   The T construction uses the exists prime not Inert place of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeNotInertPlaceOfMemStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeNotInertPlaceOfMemStatement.lean#L12-L13

import Mathlib
import Definitions.hex_e3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNotInertPlaceOfMem
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_f7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNotInertPlaceOfMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_prime_notInert_place_of_mem : ∀ {D : D7} {T : Type} {L : LevCh D T} (P : Places L) (v : HeightOneSpectrum (𝓞 D.host.F)), v ∈ P.S0 → ∃ q : ℕ, q.Prime ∧ ¬ InertQ D q ∧ ((q : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal := by sorry
