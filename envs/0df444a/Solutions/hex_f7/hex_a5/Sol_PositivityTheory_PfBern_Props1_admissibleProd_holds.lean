-- Prove2me | solution 1 for PositivityTheory.PfBern.Props1.admissibleProd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:48.255474+00:00
-- url     : https://prove2.me/submissions/af19abef-eb43-48a1-aab1-f19600ea6217

import Mathlib
import Definitions.hex_9e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIsAdmissible
import Definitions.hex_54.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixedPiTensor
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_87.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AdmProd
import Theorems.hex_12.hex_0f.Thm_PositivityTheory_PfBern_Props1_isAdmissible_of_equiv
import Theorems.hex_f4.hex_ae.Thm_PositivityTheory_PfBern_Props1_isAdmissible_parInd_of
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_cc.hex_fa.Thm_GlobalTheory_ContraProd_isAdmissible_piTensor
import Theorems.hex_2d.hex_74.Thm_P2M_GlobalTheory_SmGL_Exponents_prod__equiv_multiProd_f4bc7e4f4278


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
namespace PositivityTheory.PfBern.Props1
theorem _root_.solution : PositivityTheory.PfBern.Assembly.AdmissibleProd := by
  intro k _ _ _ _ r t V W _ _ _ _ π₁ π₂ h₁ h₂
  obtain ⟨E⟩ := GlobalTheory.SmGL.Exponents.prod₂_equiv_multiProd k r t V W π₁ π₂
  refine isAdmissible_of_equiv E ?_
  refine isAdmissible_parInd_of _ _ ?_
  refine GlobalTheory.ContraProd.isAdmissible_piTensor _ _ fun x => ?_
  cases x
  · exact h₁
  · exact h₂
end PositivityTheory.PfBern.Props1
