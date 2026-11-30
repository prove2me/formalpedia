-- Prove2me | solution 1 for GlobalTheory.Henselisation.hens_isLocalRing_and_isLocalHom_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:04:56.345067+00:00
-- url     : https://prove2.me/submissions/03b3382a-aa46-4ed1-8646-acc2e4c1f932

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingTransitionMapIsLocalHomInjectiStatement
import Definitions.hex_71.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNbhdTransitionMapDirectedSystemStatement
import Definitions.hex_1f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOf
import Theorems.hex_6f.hex_67.Thm_GlobalTheory_Henselisation_LocalLimit_nontrivial
import Theorems.hex_7f.hex_64.Thm_GlobalTheory_Henselisation_LocalLimit_isUnit_or_isUnit_of_add_one
import Theorems.hex_73.hex_39.Thm_GlobalTheory_Henselisation_LocalLimit_isLocalHom_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.Henselisation
namespace GlobalTheory.Henselisation
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [IsLocalRing R], IsLocalRing (Hens R) ∧ ∀ i : EtNbhd R, IsLocalHom (Hens.of i) := by
  intro R _ _
  haveI := LocalLimit.nontrivial (R := R)
  exact ⟨IsLocalRing.of_is_unit_or_is_unit_of_add_one LocalLimit.isUnit_or_isUnit_of_add_one,
    LocalLimit.isLocalHom_of⟩
end GlobalTheory.Henselisation
