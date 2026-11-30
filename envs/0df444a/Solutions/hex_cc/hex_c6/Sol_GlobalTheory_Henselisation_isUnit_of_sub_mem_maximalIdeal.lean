-- Prove2me | solution 1 for GlobalTheory.Henselisation.isUnit_of_sub_mem_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:08:45.215369+00:00
-- url     : https://prove2.me/submissions/d8861b85-c790-41a7-93be-fc627acb1b09

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOfStatement
import Definitions.hex_97.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationInjectiveOfNbhdStatement
import Definitions.hex_06.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeIsRootOfSimpleRootPointedEtaleNbhdStatement
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationAlgebraMapStatement
import Definitions.hex_f8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealPointedEtaleNeighbourhooStatement
import Definitions.hex_58.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingHens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation Polynomial
open GlobalTheory GlobalTheory.Henselisation
namespace GlobalTheory.Henselisation
theorem _root_.solution {S : Type*} [CommRing S] [IsLocalRing S] {x u : S}
    (hu : IsUnit u) (h : x - u ∈ maximalIdeal S) : IsUnit x := by
  by_contra hx
  have hx' : x ∈ maximalIdeal S := (mem_maximalIdeal x).2 hx
  have : u ∈ maximalIdeal S := by
    have := Ideal.sub_mem _ hx' h; simpa using this
  exact (mem_maximalIdeal u).1 this hu
end GlobalTheory.Henselisation
