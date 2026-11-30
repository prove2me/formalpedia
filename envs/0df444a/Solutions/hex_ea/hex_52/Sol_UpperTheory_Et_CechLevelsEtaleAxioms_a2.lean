-- Prove2me | solution 1 for UpperTheory.Et.CechLevelsEtaleAxioms.a2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:54:50.577331+00:00
-- url     : https://prove2.me/submissions/82b6c777-9ab2-4b85-b27e-3f9f3e7579cd

import Mathlib
import Definitions.hex_05.hex_9c.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels_Cech0Iso
import Definitions.hex_62.hex_cb.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits_LevelsGenOfSpecLim
import Definitions.hex_15.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_LevelsOfGen
import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SpecLimPf
import Definitions.hex_f7.hex_7b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EtaleAxioms_CechLevels
import Theorems.hex_9d.hex_9d.Thm_UpperTheory_Et_CechLevelsEtaleAxioms_a1
import Theorems.hex_71.hex_34.Thm_LateralTheory_E_LevelsPf_Levels_of_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Et UpperTheory.Et.CechLevelsEtaleAxioms
namespace UpperTheory.Et.CechLevelsEtaleAxioms
theorem _root_.solution : LateralTheory.E.CechLevelsPf.Levels := LateralTheory.E.LevelsPf.Levels_of_gen a1
end UpperTheory.Et.CechLevelsEtaleAxioms
