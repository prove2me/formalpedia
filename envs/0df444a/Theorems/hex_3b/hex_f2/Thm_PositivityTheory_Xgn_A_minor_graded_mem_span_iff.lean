-- Prove2me | Theorems.hex_3b.hex_f2.Thm_PositivityTheory_Xgn_A_minor_graded_mem_span_iff
-- name    : PositivityTheory.Xgn.A_minor_graded.mem_span_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:42.587333+00:00
-- url     : https://prove2.me/theorems/3bf2ca48-feb6-5e30-b3be-f2f295330768
-- title:
--   A minor graded: mem span iff
-- statement:
--   The A minor graded construction uses the mem span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XMinorGraded.lean#L9-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XMinorGraded.lean#L9-L36

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_f5.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsUniformDenominator
import Definitions.hex_68.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XMinorGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_minor_graded

theorem PositivityTheory.Xgn.A_minor_graded.mem_span_iff {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}
    (w : Module.Basis (Fin N) Ω E) (i : Fin N) (v : E) :
    v ∈ Submodule.span Ω (Set.range fun b : Fin ((i : ℕ) + 1) => w (Fin.castLE i.2 b)) ↔
      ∀ j, i < j → w.repr v j = 0 := by sorry
