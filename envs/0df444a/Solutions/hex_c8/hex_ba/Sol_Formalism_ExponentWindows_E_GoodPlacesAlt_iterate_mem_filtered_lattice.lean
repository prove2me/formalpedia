-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.iterate_mem_filtered_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:38.628802+00:00
-- url     : https://prove2.me/submissions/2c72c7e5-3e10-4638-a018-abe301236898

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_a0.hex_7b.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_phi_maps_filtered_lattice
import Theorems.hex_d9.hex_18.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_maximal_power_zero_smul
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (h3 : B.E3) {M : ℕ} (hq : L.FrobeniusMapsXPow M) {t : ZMod n → V}
    (ht : ∀ i, t i ∈ sm (X ^ M) (L.N i)) (k : ℕ) :
    ∀ i, f1bIt L t k i ∈ sm (X ^ M) (B.mm ^ k • L.N i) := by
  induction k with
  | zero => intro i; rw [maximal_power_zero_smul]; exact ht i
  | succ k ih =>
    intro i
    obtain ⟨w, hw, e⟩ := mem_sm.1 (ih (i - 1))
    show L.φ i (f1bIt L t k (i - 1)) ∈ _
    rw [← e]
    exact phi_maps_filtered_lattice L h3 hq i k hw
end Formalism.ExponentWindows.E.GoodPlacesAlt
