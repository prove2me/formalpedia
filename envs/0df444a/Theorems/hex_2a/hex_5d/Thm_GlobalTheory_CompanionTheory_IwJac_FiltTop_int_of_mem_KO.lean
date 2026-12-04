-- Prove2me | Theorems.hex_2a.hex_5d.Thm_GlobalTheory_CompanionTheory_IwJac_FiltTop_int_of_mem_KO
-- name    : GlobalTheory.CompanionTheory.IwJac.FiltTop.int_of_mem_KO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:33:06.591644+00:00
-- url     : https://prove2.me/theorems/2a5d8aa2-80fb-5c9c-87b0-87db3a5cbd78
-- title:
--   Filt Top: int of mem KO
-- statement:
--   The Filt Top construction uses the int of mem KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationEqConjNilpotentIntegral.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationEqConjNilpotentIntegral.lean#L31-L34

import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_6f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationEqConjNilpotentIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.FiltTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwJac.FiltTop.int_of_mem_KO {m : GL (Fin n) k} (h : m ∈ GlobalTheory.SplitWeil.KO k (Fin n)) (i j : Fin n) :
    valuation k ((m : Matrix (Fin n) (Fin n) k) i j) ≤ 1 := by sorry
