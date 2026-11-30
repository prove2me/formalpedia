-- Prove2me | solution 1 for P2M_PositivityTheory_PfBern_Unit_kirillovEnd_of_theoremA__6bff317aeee2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:33.623505+00:00
-- url     : https://prove2.me/submissions/c500e30a-b99a-4bbc-afe0-5ddc906105f6

import Mathlib
import Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
import Definitions.hex_95.hex_8f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_LevelSmulSmul
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_10.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_HasTraceDistrOfAdmissible
import Theorems.hex_d7.hex_e8.Thm_PositivityTheory_PfBern_Unit_traceDistrGL
import Theorems.hex_03.hex_8b.Thm_PositivityTheory_PfBern_Unit_kirillovEnd_of_theoremA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose GroundTheory.Automorphic.Whittaker MeasureTheory
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Unit
namespace PositivityTheory.PfBern.Unit
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (hA : TheoremA k) : KirillovEnd k :=
  kirillovEnd_of_theoremA k hA (traceDistrGL k)
end PositivityTheory.PfBern.Unit
