-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.isPhiCombination_of_mem_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:32.262188+00:00
-- url     : https://prove2.me/submissions/e2234262-eedc-4f9d-ab8f-eaf8605bdfd4

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_22.hex_99.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_isPhiCombination_zero
import Theorems.hex_38.hex_20.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_isPhiCombination_add
import Theorems.hex_9f.hex_a8.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_isPhiCombination_smul_phiIterate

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
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {i : ZMod n} {k : ℕ} {r : ℕ} {b : Fin r → PowerSeries O}
    (hb : ∀ a : PowerSeries O, ∃ a' : Fin r → PowerSeries O, a = ∑ t, b t * (⇑B.φ)^[k] (a' t))
    {x : V} (hx : x ∈ L.pull i k) : satP L i k b x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    simpa using isPhiCombination_smul_phiIterate L hb 1 hv
  | zero => exact isPhiCombination_zero L i k b
  | add x y _ _ hx hy => exact isPhiCombination_add L hx hy
  | smul a x _ hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    rw [Finset.smul_sum]
    refine Finset.sum_induction _ (satP L i k b) (fun _ _ => isPhiCombination_add L) (isPhiCombination_zero L i k b) ?_
    intro t _
    rw [smul_smul]
    exact isPhiCombination_smul_phiIterate L hb _ (hm t)
end Formalism.ExponentWindows.E.GoodPlacesAlt
