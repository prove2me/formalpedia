-- Prove2me | solution 1 for GlobalTheory.MemLoc.coeff_galois_tilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:39:55.679655+00:00
-- url     : https://prove2.me/submissions/a53c8402-2cde-49b0-aacd-b9c9bfbb8e5a

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffGaloisTilt
import Theorems.hex_ae.hex_2b.Thm_AdicCoeffGalois_Bridge_AdicMaps_coeff_galois
import Theorems.hex_ce.hex_85.Thm_GlobalTheory_AdicMaps_coeff_galois
import Theorems.hex_a4.hex_a0.Thm_GlobalTheory_RingIface_sigO_coe
import Theorems.hex_ad.hex_9c.Thm_IntegralActionCoe_Bridge_sigO_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc
namespace GlobalTheory.MemLoc
theorem _root_.solution (l : ℕ) [Fact l.Prime] (g : GQ l) (x : OCb l) (n : ℕ) (y : OC l)
    (h : PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y) :
    ∃ y' : OC l, (y' : PadicComplex l) = Per.σC g (y : PadicComplex l) ∧
      PreTilt.coeff n (Per.σF g x) = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y' :=
  ⟨Per.σO g y, GlobalTheory.RingIface.sigO_coe (l := l) g y,
    GlobalTheory.AdicMaps.coeff_galois l g x n y h⟩
end GlobalTheory.MemLoc
