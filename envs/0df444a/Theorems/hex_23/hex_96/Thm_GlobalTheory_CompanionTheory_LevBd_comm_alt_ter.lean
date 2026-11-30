-- Prove2me | Theorems.hex_23.hex_96.Thm_GlobalTheory_CompanionTheory_LevBd_comm_alt_ter
-- name    : GlobalTheory.CompanionTheory.LevBd.comm_alt_ter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:55.55454+00:00
-- url     : https://prove2.me/theorems/23965b1e-44fd-51da-8f2c-774159d94f36
-- title:
--   Lev Bd: comm alt ter
-- statement:
--   The Lev Bd construction uses the comm alt ter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L124-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L124-L142

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
variable {A C : Bool → ι → ι → R} {Sx : ι → ι → Prop} [DecidableRel Sx] {r : Bool} {p q : ι}
variable {D : R}

theorem GlobalTheory.CompanionTheory.LevBd.comm_alt_ter (hA : ∀ s a b, D * A s a b - A s a b * D =
      (if b = q then A (xor r s) a p else 0) - (if a = p then A (xor r s) q b else 0))
    (hC : ∀ s a b, D * C s a b - C s a b * D =
      (if q = a then C (xor r s) p b else 0) - (if b = p then C (xor r s) a q else 0)) (s : Bool) (a b : ι) :
    D * Wf A C s a b - Wf A C s a b * D =
      (if q = a then Wf A C (xor r s) p b else 0) - (if b = p then Wf A C (xor r s) a q else 0) := by sorry
