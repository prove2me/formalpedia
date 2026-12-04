-- Prove2me | Theorems.hex_3b.hex_f7.Thm_GlobalTheory_PairingLawZeroCounterexample_levels_differ
-- name    : GlobalTheory.PairingLawZeroCounterexample.levels_differ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:15:04.811596+00:00
-- url     : https://prove2.me/theorems/3bf72d4e-22cb-594f-aeed-eaf22612aee3
-- title:
--   Pairing Law Zero Counterexample: levels differ
-- statement:
--   The Pairing Law Zero Counterexample construction uses the levels differ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/ExistsTwoTorsionWeilDegenerate.lean#L178-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/ExistsTwoTorsionWeilDegenerate.lean#L178-L188

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsOfCubeBundleGenerator
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PairingLawZeroCounterexample
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw

theorem GlobalTheory.PairingLawZeroCounterexample.levels_differ :
    ∃ (P : PolAV (Spec (CommRingCat.of ℂ))) (x y : baseOver (Spec (CommRingCat.of ℂ)) ⟶ P.A),
      x ^ 2 = 1 ∧ y ^ 2 = 1 ∧ WeilIs P.A P.L (((2 : ℕ) : ℤ) * ((2 : ℕ) : ℤ)) x y 1 ∧
        ¬ WeilIs P.A P.L ((2 : ℕ) : ℤ) x y 1 := by sorry
