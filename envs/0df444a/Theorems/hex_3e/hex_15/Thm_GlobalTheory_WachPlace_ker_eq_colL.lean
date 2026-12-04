-- Prove2me | Theorems.hex_3e.hex_15.Thm_GlobalTheory_WachPlace_ker_eq_colL
-- name    : GlobalTheory.WachPlace.ker_eq_colL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:57:56.796158+00:00
-- url     : https://prove2.me/theorems/3e15ca0c-5b25-5e0a-872e-2bb064578142
-- title:
--   Wach Place: ker eq col L
-- statement:
--   The Wach Place construction uses the ker eq col L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L84-L94

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace
variable {F : Type} [Field F] {a b c : ℕ}

theorem GlobalTheory.WachPlace.ker_eq_colL {C : Mx F⟦X⟧ 1 (a + 1)} {E : Mx F⟦X⟧ (a + 1) a} (h : C * E = 0) (hE : lrank E = a)
    (hC : lrank C = 1) : LinearMap.ker (linL C) = colL E := by sorry
