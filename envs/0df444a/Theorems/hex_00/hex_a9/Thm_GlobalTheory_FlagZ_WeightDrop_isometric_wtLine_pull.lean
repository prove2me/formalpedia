-- Prove2me | Theorems.hex_00.hex_a9.Thm_GlobalTheory_FlagZ_WeightDrop_isometric_wtLine_pull
-- name    : GlobalTheory.FlagZ.WeightDrop.isometric_wtLine_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:45:05.945023+00:00
-- url     : https://prove2.me/theorems/00a9dfbf-a5a1-5cc3-9b12-40cca2266c04
-- title:
--   Weight Drop: isometric wt Line pull
-- statement:
--   The Weight Drop construction uses the isometric wt Line pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricPullDetDual.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricPullDetDual.lean#L70-L77

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricPullDetDual
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.WeightDrop
variable {ι : Type} [Fintype ι] {N : ℕ}
open Classical

theorem GlobalTheory.FlagZ.WeightDrop.isometric_wtLine_pull (lam : ι → Fin N → ℤ) (x : ι × Fin (N + 1)) (hx : coef lam x = 0) :
    (wtLine lam).Isometric ((comb (detDual (fun y : {y // y ≠ x} => y.1.1) (fun y => y.1.2))
      fun y => coef lam y.1).pull (forget x) (toZ_ext _ _)) := by sorry
