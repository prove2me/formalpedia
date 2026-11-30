-- Prove2me | solution 1 for LateralTheory.KummerTheory.Sec0Ex_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:11.54705+00:00
-- url     : https://prove2.me/submissions/767e43a3-f0b9-42b5-800e-bc7cb9ea47f9

import Definitions.hex_32.hex_f9.Def_Development_EtaleCohomology_KummerTheory_OneExPf
import Definitions.hex_76.hex_6d.Def_Development_EtaleCohomology_KummerTheory_EtaleNormalizedFreeChainsDifferentialOneZeroEqZe
import Theorems.hex_fd.hex_72.Thm_LateralTheory_KummerTheory_S0_coc_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution : DegreeZeroSectionExists := fun R _ F X s => ⟨S0.coc R F X s, S0.coc_ev R F X s⟩
end LateralTheory.KummerTheory
