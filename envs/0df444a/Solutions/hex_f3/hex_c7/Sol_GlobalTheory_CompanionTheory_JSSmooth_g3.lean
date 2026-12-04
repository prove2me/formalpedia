-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSSmooth.g3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:00:05.433495+00:00
-- url     : https://prove2.me/submissions/ea7d4f63-3cbf-434c-b387-7bbe1b7dac18

import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_50.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemCongruenceSubgroupOfDiv
import Theorems.hex_7f.hex_9d.Thm_GlobalTheory_CompanionTheory_JSSmooth_smooth_of_isSmooth
import Theorems.hex_89.hex_ca.Thm_GlobalTheory_CuspRep_CuspSub_isSmooth_locRep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal
  PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel Topology MatrixGroups
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSSmooth
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSSmooth
theorem _root_.solution : G3 := fun _ _ _ _ _ π w => smooth_of_isSmooth _ (π.isSmooth_locRep w)
end GlobalTheory.CompanionTheory.JSSmooth
