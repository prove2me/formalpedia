-- Prove2me | Theorems.hex_29.hex_02.Thm_GlobalTheory_AdjBlock_heckePolyOf_eigOf
-- name    : GlobalTheory.AdjBlock.heckePolyOf_eigOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:44.854073+00:00
-- url     : https://prove2.me/theorems/29020d76-7633-5f15-8ce5-d96051f709aa
-- title:
--   Adj Block: hecke Poly Of eig Of
-- statement:
--   The Adj Block construction uses the hecke Poly Of eig Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapRangeAdjointLeBlockSum.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapRangeAdjointLeBlockSum.lean#L141-L148

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock

theorem GlobalTheory.AdjBlock.heckePolyOf_eigOf {n q : ℕ} (hq : 0 < q) {g : ℂ[X]} (hg : g.natDegree ≤ n) :
    Col.heckePolyOf n q (eigOf q g) = g := by sorry
