-- Prove2me | solution 1 for GlobalTheory.Henselisation.EtNbhd.maximalIdeal_B_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:09.859239+00:00
-- url     : https://prove2.me/submissions/5571c51b-1432-44c3-81b5-fe14d16674e4

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPointedEtaleNeighbourhoodEqMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
open GlobalTheory GlobalTheory.Henselisation GlobalTheory.Henselisation.EtNbhd
namespace GlobalTheory.Henselisation.EtNbhd
theorem _root_.solution (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R) :
    maximalIdeal i.B = (maximalIdeal R).map (algebraMap R i.B) :=
  Algebra.FormallyUnramified.map_maximalIdeal.symm
end GlobalTheory.Henselisation.EtNbhd
