-- Prove2me | Theorems.hex_2d.hex_37.Thm_GlobalTheory_ProdSecPot_isPotential_sumPot
-- name    : GlobalTheory.ProdSecPot.isPotential_sumPot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:14:10.25939+00:00
-- url     : https://prove2.me/theorems/2d37cdb2-f779-584c-a3fc-417253c96a47
-- title:
--   Prod Sec Pot: is Potential sum Pot
-- statement:
--   The Prod Sec Pot construction uses the is Potential sum Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBdPullbackBoundary.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBdPullbackBoundary.lean#L22-L43

import Mathlib
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ProdSecPot
variable {n : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.ProdSecPot.isPotential_sumPot (B : FinHolAtlas n Y) {m : ℕ} (Q : Fin m → LocPot Y)
    (hQ : ∀ i, IsPotential B (Q i)) : IsPotential B (sumPot Q) := by sorry
