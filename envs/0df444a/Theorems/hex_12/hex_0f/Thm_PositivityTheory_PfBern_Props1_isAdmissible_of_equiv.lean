-- Prove2me | Theorems.hex_12.hex_0f.Thm_PositivityTheory_PfBern_Props1_isAdmissible_of_equiv
-- name    : PositivityTheory.PfBern.Props1.isAdmissible_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:32:41.741625+00:00
-- url     : https://prove2.me/theorems/120f9703-b39b-58c9-b3df-0d15dd1b0d3b
-- title:
--   Props1: is Admissible of equiv
-- statement:
--   The Props1 construction uses the is Admissible of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/AdmissibleParabolicInduction/AdmProd.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/AdmissibleParabolicInduction/AdmProd.lean#L20-L40

import Mathlib
import Definitions.hex_9e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIsAdmissible
import Definitions.hex_54.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixedPiTensor
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_87.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AdmProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props1
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

theorem PositivityTheory.PfBern.Props1.isAdmissible_of_equiv {σ : Representation ℂ G V} {τ : Representation ℂ G W} (E : σ.Equiv τ)
    (h : IsAdmissible τ) : IsAdmissible σ := by sorry
