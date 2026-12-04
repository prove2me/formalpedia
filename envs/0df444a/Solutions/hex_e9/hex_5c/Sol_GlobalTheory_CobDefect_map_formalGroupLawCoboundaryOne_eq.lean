-- Prove2me | solution 1 for GlobalTheory.CobDefect.map_formalGroupLawCoboundaryOne_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:11:28.166517+00:00
-- url     : https://prove2.me/submissions/65cb44ab-aa07-4641-9886-5fabd0e6b41f

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_24.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomNmulOfIsLawStatement
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryOneSubstOfEndomorphism
import Theorems.hex_0d.hex_da.Thm_GlobalTheory_CobDefect_hasSubst_cc
import Theorems.hex_20.hex_eb.Thm_GlobalTheory_CobDefect_map_inL
import Theorems.hex_ba.hex_6a.Thm_GlobalTheory_CobDefect_map_inR
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobDefect
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
namespace GlobalTheory.CobDefect
theorem _root_.solution (φ : R →+* S) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hμ : ∀ i, constantCoeff (μ i) = 0) (f : MvPowerSeries (Fin d) R) :
    map φ (cob1 μ f) = cob1 (fun i => map φ (μ i)) (map φ f) := by
  unfold cob1
  rw [map_sub, map_sub, map_subst (hasSubst_cc hμ), map_inL, map_inR]
end GlobalTheory.CobDefect
