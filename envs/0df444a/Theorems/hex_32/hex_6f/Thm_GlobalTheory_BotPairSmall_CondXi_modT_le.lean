-- Prove2me | Theorems.hex_32.hex_6f.Thm_GlobalTheory_BotPairSmall_CondXi_modT_le
-- name    : GlobalTheory.BotPairSmall.CondXi.modT_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:30:16.553024+00:00
-- url     : https://prove2.me/theorems/326f867d-1dbf-5f91-baec-0b4e6c50abf9
-- title:
--   Cond Xi: mod T le
-- statement:
--   The Cond Xi construction uses the mod T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjSmulLeOfIsConjPl.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjSmulLeOfIsConjPl.lean#L20-L36

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_79.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridNuUnitTrivial
import Definitions.hex_0c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondESupConj
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulLeOfIsConjPl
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
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
noncomputable section
open GlobalTheory GlobalTheory.BotPairSmall GlobalTheory.BotPairSmall.CondXi
open GlobalTheory.Mem.Col2.SplitChar

theorem GlobalTheory.BotPairSmall.CondXi.modT_le {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (t : T)
    {PP : HeightOneSpectrum (𝓞 D.host.E)} (hq : PP ∈ L.Q t) : modT G t ≤ PP.asIdeal := by sorry
