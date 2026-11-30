-- Prove2me | solution 1 for Formalism.L2.etaLoc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:21:38.635765+00:00
-- url     : https://prove2.me/submissions/c12589f7-ef21-4bd2-a3fa-e6aaac64e8a8

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_56.hex_50.Thm_Formalism_L2_Zgood_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
variable (D : D7)
namespace Formalism.L2
theorem _root_.solution (i : D.nd.Loc) : D.nd.etaLoc i = etaOf D i (Formalism.MainNotions.N.ZgoodN D.nd D.naut i) := by
  rw [← Zgood_eq]; rfl
end Formalism.L2
