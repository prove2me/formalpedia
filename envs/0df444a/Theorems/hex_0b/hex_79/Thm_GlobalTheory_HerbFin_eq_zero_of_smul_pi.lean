-- Prove2me | Theorems.hex_0b.hex_79.Thm_GlobalTheory_HerbFin_eq_zero_of_smul_pi
-- name    : GlobalTheory.HerbFin.eq_zero_of_smul_pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:37:46.548557+00:00
-- url     : https://prove2.me/theorems/0b79851b-4ed2-4d62-9e45-f605fe4faf98
-- title:
--   Herb Fin: eq zero of smul pi
-- statement:
--   The Herb Fin construction uses the eq zero of smul pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEigenFiltrationPiecesAddValInt.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEigenFiltrationPiecesAddValInt.lean#L32-L37

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_8e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.HerbFin
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S]
  [DecidableEq S]

theorem GlobalTheory.HerbFin.eq_zero_of_smul_pi (a : S → Int0 v) {N : ℕ} {c : Int0 v} (hc : c ≠ 0)
    {y : Fin N → RS a} (h : c • y = 0) : y = 0 := by sorry
