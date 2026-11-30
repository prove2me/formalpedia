-- Prove2me | Theorems.hex_38.hex_55.Thm_GlobalTheory_NormSum_KernelAt_Cmb_out
-- name    : GlobalTheory.NormSum.KernelAt.Cmb.out
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:28:20.234073+00:00
-- url     : https://prove2.me/theorems/3855af8e-9d21-5ee1-840d-0479c67a3af3
-- title:
--   Cmb: out
-- statement:
--   The Cmb construction uses the out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L261-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L261-L269

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.KernelAt
variable {D : D7} {T : Tor D} {N N' : ℕ} {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]} {B : AddSubgroup (VC D N N')}
  {F₀ : VC D N N' → ℂ} {n : ℕ}

theorem GlobalTheory.NormSum.KernelAt.Cmb.out {C : ℝ} {G : VC D N N' → ℂ} (hG : Cmb D T lam B F₀ n C G) :
    ∃ (k : ℕ) (r : Fin k → Qbar) (s : Fin k → VC D N N'), (∀ i, n • s i ∈ B) ∧ (∀ i, ‖lam (r i)‖ ≤ C) ∧
      G = fun z => ∑ i, (r i : ℂ) * U D T (s i) F₀ z := by sorry
