-- Prove2me | solution 1 for PositivityTheory.PfBern.Props1.isSmooth_found_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:24:22.919583+00:00
-- url     : https://prove2.me/submissions/563bf649-2bbb-4c01-950f-2b52bd89b6d7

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
namespace PositivityTheory.PfBern.Props1
theorem _root_.solution (ρ : Representation ℂ G V) :
    GroundTheory.Automorphic.IsSmooth ρ ↔ GlobalTheory.PRep.IsSmooth ρ := Iff.rfl
end PositivityTheory.PfBern.Props1
