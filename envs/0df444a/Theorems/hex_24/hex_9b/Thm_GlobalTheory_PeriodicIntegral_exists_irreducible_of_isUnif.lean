-- Prove2me | Theorems.hex_24.hex_9b.Thm_GlobalTheory_PeriodicIntegral_exists_irreducible_of_isUnif
-- name    : GlobalTheory.PeriodicIntegral.exists_irreducible_of_isUnif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:54:26.061041+00:00
-- url     : https://prove2.me/theorems/249b2ac4-f0ca-530b-abed-c6319e44bcb7
-- title:
--   Periodic Integral: exists irreducible of is Unif
-- statement:
--   The Periodic Integral construction uses the exists irreducible of is Unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralPeriodicCompactSupportEqFiniteSum.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralPeriodicCompactSupportEqFiniteSum.lean#L11-L21

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_5b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.PeriodicIntegral

theorem GlobalTheory.PeriodicIntegral.exists_irreducible_of_isUnif {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {ϖ : kˣ} (h : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) :
    ∃ p : 𝒪[k], Irreducible p ∧ (p : k) = ϖ := by sorry
