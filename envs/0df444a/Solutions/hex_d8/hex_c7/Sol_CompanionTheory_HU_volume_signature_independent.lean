-- Prove2me | solution 1 for CompanionTheory.HU.volume_signature_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:49:14.138521+00:00
-- url     : https://prove2.me/submissions/ff99b4b1-d593-4bdd-985f-178b8d2040ba

import Mathlib
import Definitions.hex_ff.hex_c9.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_UnitsAinf
import Definitions.hex_f6.hex_4c.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_ClassNumberMass
import Definitions.hex_7a.hex_ce.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_VolumeSignatureIndependent
import Theorems.hex_d6.hex_1d.Thm_CompanionTheory_HU_siegel_mass_rank_one
import Theorems.hex_9b.hex_69.Thm_CompanionTheory_HU_volSigIndep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.HU
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
namespace CompanionTheory.HU
theorem _root_.solution : ∀ D : D7, VolSigIndep D := volSigIndep_of siegel_mass_rank_one
end CompanionTheory.HU
