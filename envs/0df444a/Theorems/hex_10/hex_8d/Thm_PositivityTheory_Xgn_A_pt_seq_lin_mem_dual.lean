-- Prove2me | Theorems.hex_10.hex_8d.Thm_PositivityTheory_Xgn_A_pt_seq_lin_mem_dual
-- name    : PositivityTheory.Xgn.A_pt_seq_lin.mem_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:36:03.90232+00:00
-- url     : https://prove2.me/theorems/108d5fcd-3d6d-530a-817a-eb5bd2b2cba1
-- title:
--   A pt seq lin: mem dual
-- statement:
--   The A pt seq lin construction uses the mem dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPtSeqLin.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPtSeqLin.lean#L14-L16

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_01.hex_9e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPtSeqLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pt_seq_lin
variable {o C : Type} [CommRing o] [Field C] [Algebra o C]

theorem PositivityTheory.Xgn.A_pt_seq_lin.mem_dual (R : Subalgebra o C) {m : ℕ} (L : AddSubgroup (Fin m → C)) (v : Fin m → C) :
    v ∈ dotDual R L ↔ ∀ l ∈ L, l ⬝ᵥ v ∈ R := by sorry
