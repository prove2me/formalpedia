-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.latGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:25.567483+00:00
-- url     : https://prove2.me/submissions/1b92a3df-f3b8-4299-85cf-0c255cba65d1

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_25.hex_48.Thm_Formalism_ExponentWindows_E_Prim_lt_parM
import Theorems.hex_3f.hex_05.Thm_Formalism_ExponentWindows_E_Prim_dvd_ell
import Theorems.hex_03.hex_b3.Thm_Formalism_ExponentWindows_E_Prim_ell_ne
import Theorems.hex_58.hex_7e.Thm_Formalism_ExponentWindows_E_X_regular_on_lattice
import Theorems.hex_c0.hex_5a.Thm_Formalism_ExponentWindows_E_completion_holds
import Theorems.hex_d0.hex_d1.Thm_Formalism_ExponentWindows_E_good_lattice_holds
import Theorems.hex_38.hex_d0.Thm_Formalism_ExponentWindows_E_one_add_unit_pow_formula
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  [NeZero n]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ} (hB : PrimBase B ϖ e)
    {Cu : Cuts n} {j g G hh sig ellmax : ℕ} (hN : PrimNum B.ℓ Cu j g G hh sig ellmax)
    {V : Type} [AddCommGroup V] [Module (PowerSeries O) V] {L : Lat B n V}
    (hL : PrimLat L Cu j G hh) : L.Good Cu j (parM B.ℓ hh g) g sig := by
  classical
  have hd := dvd_ell hB.one_le_e hB.assoc
  obtain ⟨u₁, hu₁⟩ := one_add_unit_pow_formula O ϖ B hϖ hd hB.prime hB.three_le hB.e4
  have hM := lt_parM B.ℓ hh g (by have := hB.three_le; omega)
  let Mi : ZMod n → ℕ := fun i =>
    if ∃ c ∈ Cu.cuts, ∃ k : ℕ, 1 ≤ k ∧ k ≤ j ∧ i = c + (k : ZMod n) then G else hh
  refine good_lattice_holds O ϖ B u₁ n Cu j (parM B.ℓ hh g) g G sig Mi V L hϖ hd
    (ell_ne hϖ hB.assoc) hB.prime hB.three_le hN.one_le_j hB.e3 hu₁ hN.G_le_g hN.sigOK hL.p9
    (fun i => ?_) (fun i => ?_) (fun c hc k hk1 hk2 => ?_) hL.pullFree
    (completion_holds O B n V L hB.complete hL.free) (X_regular_on_lattice O B n V L hL.free) hL.ltors
  · by_cases h : ∃ c ∈ Cu.cuts, ∃ k : ℕ, 1 ≤ k ∧ k ≤ j ∧ i = c + (k : ZMod n)
    · simp only [Mi]
      rw [if_pos h]
      obtain ⟨c, hc, k, hk1, hk2, rfl⟩ := h
      exact hL.frobeniusBounded_after c hc k hk1 hk2
    · simp only [Mi]
      rw [if_neg h]
      exact hL.p5M i
  · have hGh : G ≤ hh := le_trans hN.G_le_g hN.g_le_h
    have hle : Mi i ≤ hh := by
      simp only [Mi]
      split_ifs <;> omega
    exact lt_of_le_of_lt hle (lt_of_le_of_lt (by omega) hM)
  · have h : ∃ c' ∈ Cu.cuts, ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ j ∧ c + (k : ZMod n) = c' + (k' : ZMod n) :=
      ⟨c, hc, k, hk1, hk2, rfl⟩
    simp only [Mi]
    rw [if_pos h]
end Formalism.ExponentWindows.E.Prim
