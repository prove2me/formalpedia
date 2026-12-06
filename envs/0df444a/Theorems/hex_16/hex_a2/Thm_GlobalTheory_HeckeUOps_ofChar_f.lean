-- Prove2me | Theorems.hex_16.hex_a2.Thm_GlobalTheory_HeckeUOps_ofChar_f
-- name    : GlobalTheory.HeckeUOps.ofChar_f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:50.204718+00:00
-- url     : https://prove2.me/theorems/16a2f5b4-4470-52f9-8354-00605719e92a
-- title:
--   Hecke UOps: of Char f
-- statement:
--   The Hecke UOps construction uses the of Char f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PhaseNeZero.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PhaseNeZero.lean#L98-L99

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions IsDedekindDomain NumberField Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory GlobalTheory.HeckeUOps
variable {D : D7}

theorem GlobalTheory.HeckeUOps.ofChar_f (N : ℕ) (χ : HChar D.host.E) (n) (hu hi hc hn hp hr) (x) :
    (ofChar N χ n hu hi hc hn hp hr).f x = χ.1 (finIdl D x) := by sorry

attribute [defeq] GlobalTheory.HeckeUOps.ofChar_f
