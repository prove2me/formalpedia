-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_Prim___pull_sub_55c93704e24f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:37:23.7057+00:00
-- url     : https://prove2.me/submissions/5bff81be-7a6b-466a-b1c7-7f1b7f595c3b

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_f9.hex_f9.Thm_P2M_Formalism_ExponentWindows_E_Prim___sub_X_42edd63683b2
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
open PowerSeries IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O}
variable {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module (PowerSeries O) V]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution (L : Lat B n V) (h3 : B.E3) (h4 : B.E4) (h9 : L.P9) (i : ZMod n) (k : ℕ)
    {p : V} (hp : p ∈ L.pull i k) : L.γ (i + (k : ZMod n)) p - p ∈ sm X (L.pull i k) := by
  have hcommK : ∀ (k : ℕ) (v : V), L.γ (i + (k : ZMod n)) (L.phiIt i k v) = L.phiIt i k (L.γ i v) := by
    intro k v
    induction k with
    | zero => simp [Lat.phiIt]
    | succ k ih =>
      show L.γ (i + ((k + 1 : ℕ) : ZMod n)) (L.φ (i + ((k + 1 : ℕ) : ZMod n)) (L.phiIt i k v)) =
        L.φ (i + ((k + 1 : ℕ) : ZMod n)) (L.phiIt i k (L.γ i v))
      rw [← L.comm]
      have e : i + ((k + 1 : ℕ) : ZMod n) - 1 = i + (k : ZMod n) := by
        push_cast
        ring
      rw [e, ih]
  have hsub : ∀ (k : ℕ) (v w : V), L.phiIt i k (v - w) = L.phiIt i k v - L.phiIt i k w := by
    intro k v w
    induction k with
    | zero => rfl
    | succ k ih =>
      show L.φ _ (L.phiIt i k (v - w)) = L.φ _ (L.phiIt i k v) - L.φ _ (L.phiIt i k w)
      rw [ih, map_sub]
  have hsmul : ∀ (k : ℕ) (a : PowerSeries O) (v : V), L.phiIt i k (a • v) = (⇑B.φ)^[k] a • L.phiIt i k v := by
    intro k a v
    induction k with
    | zero => rfl
    | succ k ih =>
      show L.φ _ (L.phiIt i k (a • v)) = _ • L.φ _ (L.phiIt i k v)
      rw [ih, L.φ_semi, Function.iterate_succ_apply']
  have hXdiv : ∀ k : ℕ, ∃ d : PowerSeries O, (⇑B.φ)^[k] X = X * d := by
    obtain ⟨u, hu⟩ := h3
    intro k
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨(u : PowerSeries O) * B.q ^ (B.ℓ - 1) * B.φ d, ?_⟩
      rw [Function.iterate_succ_apply', hd, map_mul, hu]
      ring
  have hsmX : ∀ z ∈ L.pull i k, X • z ∈ sm X (L.pull i k) := fun z hz => by
    unfold sm
    exact Submodule.mem_map.2 ⟨z, hz, LinearMap.lsmul_apply _ _⟩
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.1 (h9 i v hv)
    rw [hcommK, ← hsub, ← hwe, LinearMap.lsmul_apply, hsmul]
    obtain ⟨d, hd⟩ := hXdiv k
    rw [hd, mul_smul]
    exact hsmX _ ((L.pull i k).smul_mem d (Submodule.subset_span ⟨w, hw, rfl⟩))
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, show L.γ (i + (k : ZMod n)) x + L.γ (i + (k : ZMod n)) y - (x + y) =
      (L.γ (i + (k : ZMod n)) x - x) + (L.γ (i + (k : ZMod n)) y - y) by abel]
    exact (sm X (L.pull i k)).add_mem hx hy
  | smul a x hxs hx =>
    rw [L.γ_semi]
    obtain ⟨c, hc⟩ := γ_sub_X h4 a
    have e : B.γ a • L.γ (i + (k : ZMod n)) x - a • x =
        B.γ a • (L.γ (i + (k : ZMod n)) x - x) + (X : PowerSeries O) • (c • x) := by
      rw [smul_sub, smul_smul, ← hc, sub_smul]
      abel
    rw [e]
    exact (sm X (L.pull i k)).add_mem ((sm X (L.pull i k)).smul_mem (B.γ a) hx)
      (hsmX _ ((L.pull i k).smul_mem c hxs))
end Formalism.ExponentWindows.E.Prim
