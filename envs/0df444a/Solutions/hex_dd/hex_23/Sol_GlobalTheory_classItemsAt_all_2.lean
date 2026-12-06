-- Prove2me | solution 2 for GlobalTheory.classItemsAt_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:12.233749+00:00
-- url     : https://prove2.me/submissions/4e160c0d-a65f-41d9-aea0-c1a569317771

import Mathlib
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_ea.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberFiniteAndGenusMassStatement
import Definitions.hex_5c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassStdAll
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianClassNumberItemsAllRanks
import Theorems.hex_60.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classFinAt_of
import Theorems.hex_3d.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classMassAt_of
import Theorems.hex_31.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_genusMassAt_of
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_T_classNumber_finite_and_genusMass
import Theorems.hex_96.hex_04.Thm_GlobalTheory_genusMassStd_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (D : D7) (n : ℕ), ClassItemsAt D n := fun D n =>
  have h := GlobalTheory.T.classNumber_finite_and_genusMass D
  ⟨genusMassAt_of D (GlobalTheory.genusMassStd_all D) n, classFinAt_of D h.1 n, classMassAt_of D h.2 n⟩
end GlobalTheory
