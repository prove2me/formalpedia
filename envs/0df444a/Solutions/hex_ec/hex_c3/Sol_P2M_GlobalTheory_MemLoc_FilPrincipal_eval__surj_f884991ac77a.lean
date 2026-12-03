-- Prove2me | solution 1 for P2M_GlobalTheory_MemLoc_FilPrincipal_eval__surj_f884991ac77a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:04:29.713172+00:00
-- url     : https://prove2.me/submissions/c60430c4-10f2-4529-979a-d3f4d261bcfa

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_ff.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElementStatement
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjectiveStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Theorems.hex_1b.hex_c3.Thm_P2M_GlobalTheory_MemLoc_FilPrincipal_eval__algebraMap_6986cf2a8b3e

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
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FilPrincipal
variable {R : Type} [CommRing R] {I : Ideal R} {a : R}
namespace GlobalTheory.MemLoc.FilPrincipal
theorem _root_.solution (n : ℕ) : Function.Surjective (AdicCompletion.evalₐ I n) := by
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_, evalₐ_algebraMap n r⟩
end GlobalTheory.MemLoc.FilPrincipal
