-- Prove2me | Theorems.hex_33.hex_e7.Thm_GlobalTheory_TwoTors_killsSq_of_triCocycle
-- name    : GlobalTheory.TwoTors.killsSq_of_triCocycle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:47:14.418838+00:00
-- url     : https://prove2.me/theorems/33e75ba7-eeba-5d7a-b7f8-0a6e4bd44a99
-- title:
--   Two Tors: kills Sq of tri Cocycle
-- statement:
--   The Two Tors construction uses the kills Sq of tri Cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKillingSquareTripleFibreCocycleMulTwo.lean#L170-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKillingSquareTripleFibreCocycleMulTwo.lean#L170-L211

import Mathlib
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulIncl
import Definitions.hex_06.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleFiniteCommGroupSchemeCoboundaStatement
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleFiberProductOverMulTwoIsPullbackStatement
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseGlobalUnitAbelianSchemeBaseChangeStatement
import Definitions.hex_21.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKillingSquareTripleFibreCocycleMulTwo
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot
open GlobalTheory.LBDescent GlobalTheory.DescNorm
open GlobalTheory.TwoTors

theorem GlobalTheory.TwoTors.killsSq_of_triCocycle : ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A],
    IsAbelianScheme A → IsFinite ((𝟙 A) ^ 2 : A ⟶ A).left → ∀ D : Γ(Triple ((𝟙 A) ^ 2 : A ⟶ A).left, ⊤)ˣ,
    TriCocycle ((𝟙 A) ^ 2 : A ⟶ A).left D → ∃ u, KillsSq ((𝟙 A) ^ 2 : A ⟶ A).left D u := by sorry
