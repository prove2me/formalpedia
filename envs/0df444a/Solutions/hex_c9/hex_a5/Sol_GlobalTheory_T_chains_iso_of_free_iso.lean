-- Prove2me | solution 1 for GlobalTheory.T.chains_iso_of_free_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:24:37.818137+00:00
-- url     : https://prove2.me/submissions/31e98196-ef61-40b8-a145-9aaadf552203

import Mathlib
import Definitions.hex_0f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsoOfFreeIso
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsoOfFreeIsoStatement
import Theorems.hex_5b.hex_47.Thm_GlobalTheory_EtC_isIso_chains_map_of_isIso_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] {E E' : Spc} (f : E ⟶ E'), (∀ n, IsIso ((free R).map (f.app n))) → IsIso ((chains R).map f) := by
  first | exact @GlobalTheory.EtC.isIso_chains_map_of_isIso_free | exact GlobalTheory.EtC.isIso_chains_map_of_isIso_free | (intros; apply GlobalTheory.EtC.isIso_chains_map_of_isIso_free <;> assumption)
end _root_.GlobalTheory.T
