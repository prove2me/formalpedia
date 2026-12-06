-- Prove2me | solution 1 for GlobalTheory.stepFamC_of_globalLeaves
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:58.240503+00:00
-- url     : https://prove2.me/submissions/b913a2a4-7204-43d3-81d7-0110f5380bd5

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_51.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalMassLeGenericMassConstNineStatement
import Definitions.hex_69.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentLocalIdentityFamiliesLemmaHStatement
import Definitions.hex_1e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyStepOfFourGlobalLeaves
import Theorems.hex_be.hex_1f.Thm_Formalism_L2_SG_FamDefs_stepFamC_of
import Theorems.hex_c0.hex_2b.Thm_GlobalTheory_T_differentLocalIdentity_familiesLemmaH
import Theorems.hex_c3.hex_63.Thm_GlobalTheory_T_localMass_le_genericMass_const_nine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
theorem solution :
    Formalism.L2.SG.FamDefs.OrbitFamilyIdentityNonGeneric → Formalism.L2.SG.FamDefs.WeightsNG → Formalism.L2.SG.FamDefs.ProductStructureNonGeneric →
      Formalism.L2.SG.FamDefs.ExistNG → Formalism.L2.SG.NGLocModel.StepFamC := by
  exact fun hG5 hW hG4 hE =>
    Formalism.L2.SG.FamDefs.stepFamC_of (fun D h => GlobalTheory.T.localMass_le_genericMass_const_nine _ _ h) GlobalTheory.T.differentLocalIdentity_familiesLemmaH hG5 hW hG4 hE
