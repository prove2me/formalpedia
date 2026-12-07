-- Prove2me | solution 2 for PositivityTheory.PfBern.Props1.isSmooth_found_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:08:15.580725+00:00
-- url     : https://prove2.me/submissions/23637c55-2672-4830-8e24-1540f707231a

import Mathlib
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props1
open PositivityTheory.PfBern.Assembly
variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
theorem solution (ρ : Representation ℂ G V) :
    GroundTheory.Automorphic.IsSmooth ρ ↔ GlobalTheory.PRep.IsSmooth ρ := by 
  exact Iff.rfl
