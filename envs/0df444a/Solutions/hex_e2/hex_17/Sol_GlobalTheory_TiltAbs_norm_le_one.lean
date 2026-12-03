-- Prove2me | solution 1 for GlobalTheory.TiltAbs.norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:33:10.271445+00:00
-- url     : https://prove2.me/submissions/858c2b45-821e-4511-8f2b-e966d3ea2fc7

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZero
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.TiltAbs
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TiltAbs
theorem _root_.solution (t : Per.OC l) : ‖(t : ℂ_[l])‖ ≤ 1 := (GlobalTheory.RingBasics.mem_OC _).1 t.2
end GlobalTheory.TiltAbs
