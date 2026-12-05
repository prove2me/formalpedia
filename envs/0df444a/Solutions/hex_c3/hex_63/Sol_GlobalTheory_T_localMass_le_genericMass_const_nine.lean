-- Prove2me | solution 1 for GlobalTheory.T.localMass_le_genericMass_const_nine
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:26:29.229618+00:00
-- url     : https://prove2.me/submissions/859262a7-a417-4b43-94e6-21230dfb0100

import Mathlib
import Definitions.hex_d6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalMassLeGenericMassConstNine
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_51.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalMassLeGenericMassConstNineStatement
import Theorems.hex_7b.hex_85.Thm_GlobalTheory_localMass_le_genericMass_nine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : ∀ k r : ℕ, 4 * r + 7 ≤ k → Formalism.L2.SG.FamDefs.LocalLowerBoundAllCosets k r 9 := by
  first | exact @GlobalTheory.localMass_le_genericMass_nine | exact GlobalTheory.localMass_le_genericMass_nine | (intros; apply GlobalTheory.localMass_le_genericMass_nine <;> assumption)
