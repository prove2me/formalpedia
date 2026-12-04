-- Prove2me | solution 1 for GlobalTheory.T.hilbert_class_field_lattice_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:29.942147+00:00
-- url     : https://prove2.me/submissions/ca288ca0-1de7-41ac-83f6-85f3339360b7

import Mathlib
import Definitions.hex_51.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertClassFieldLatticeTransport
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_01.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertClassFieldLatticeTransportStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_88.hex_88.Thm_GlobalTheory_TransportProof_transport_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.HilbertClassFieldJ → LatAlg → LatConj → GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.Transport := by
  first | exact @GlobalTheory.TransportProof.transport_of | exact GlobalTheory.TransportProof.transport_of | (intros; apply GlobalTheory.TransportProof.transport_of <;> assumption)
end _root_.GlobalTheory.T
