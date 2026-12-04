-- Prove2me | Theorems.hex_3e.hex_4a.Thm_GlobalTheory_ColumnNormCompare_mem_tops_rec
-- name    : GlobalTheory.ColumnNormCompare.mem_tops_rec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:06:26.730684+00:00
-- url     : https://prove2.me/theorems/3e4a3f35-b3c1-5b49-9f64-de4437e9fa50
-- title:
--   Column Norm Compare: mem tops rec
-- statement:
--   The Column Norm Compare construction uses the mem tops rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightTieRec.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightTieRec.lean#L10-L30

import Mathlib
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_6f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightTieRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
open GlobalTheory GlobalTheory.ColumnNormCompare

theorem GlobalTheory.ColumnNormCompare.mem_tops_rec (D : D7) (z : Bool × Formalism.MainNotions.G.HH D) :
    tauPl D z ∈ topsOf D.host D.eTau ↔ z.1 = false ∧ z.2 ∈ D.host.TT := by sorry
