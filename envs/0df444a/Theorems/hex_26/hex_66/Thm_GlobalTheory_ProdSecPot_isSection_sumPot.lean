-- Prove2me | Theorems.hex_26.hex_66.Thm_GlobalTheory_ProdSecPot_isSection_sumPot
-- name    : GlobalTheory.ProdSecPot.isSection_sumPot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:14:34.259739+00:00
-- url     : https://prove2.me/theorems/266621ca-65f2-517e-85ba-36ec81453f82
-- title:
--   Prod Sec Pot: is Section sum Pot
-- statement:
--   The Prod Sec Pot construction uses the is Section sum Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBdPullbackBoundary.lean#L45-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBdPullbackBoundary.lean#L45-L60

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

theorem GlobalTheory.ProdSecPot.isSection_sumPot (B : FinHolAtlas n Y) {m : ℕ} (Q : Fin m → LocPot Y)
    (τ : Fin m → Y → Y → ℂ) (hτ : ∀ i, IsSection B (Q i) (τ i)) :
    IsSection B (sumPot Q) (fun y z => ∏ i, τ i y z) := by sorry
