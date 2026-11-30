-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___sub_pull_9af6aac5b10b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:23.046929+00:00
-- url     : https://prove2.me/submissions/b189501a-036b-4024-884c-b767b6f9079f

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_7d.hex_bf.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd_alg_sub
import Theorems.hex_ad.hex_97.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd__X_5dee945fa12d
import Theorems.hex_0e.hex_16.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd_itX
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull
import Theorems.hex_67.hex_90.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_smul
import Theorems.hex_fb.hex_61.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_sub
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm
import Theorems.hex_7a.hex_43.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___phiIt_8f2eca86025c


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
open Formalism.ExponentWindows.E.XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (h3 : B.E3) (h4 : B.E4) {i : ZMod n} (h9 : L.GamN i) (k : ℕ) {v : V}
    (hv : v ∈ L.pull i k) :
    L.γ (i + (k : ZMod n)) v - v ∈ sm X (L.pull i k) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [γ_phiIt, ← phiIt_sub]
    obtain ⟨u', hu', he⟩ := mem_sm.1 (h9 u hu)
    obtain ⟨t, ht⟩ := X_dvd_itX B h3 k
    rw [← he, phiIt_smul, ht, mul_smul]
    exact smul_mem_sm _ (Submodule.smul_mem _ _ (phiIt_mem_pull L k hu'))
  | zero => simp
  | add x y _ _ hx hy =>
    have : L.γ (i + (k : ZMod n)) (x + y) - (x + y) =
        (L.γ (i + (k : ZMod n)) x - x) + (L.γ (i + (k : ZMod n)) y - y) := by
      rw [map_add]; abel
    rw [this]
    exact Submodule.add_mem _ hx hy
  | smul a x hx0 hx =>
    obtain ⟨t, ht⟩ := X_dvd_alg_sub B.γ (X_dvd_γX B h4) a
    have : L.γ (i + (k : ZMod n)) (a • x) - a • x =
        B.γ a • (L.γ (i + (k : ZMod n)) x - x) + (X : PowerSeries O) • (t • x) := by
      rw [L.γ_semi, smul_sub, smul_smul, ← ht, sub_smul]
      abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx)
      (smul_mem_sm _ (Submodule.smul_mem _ _ hx0))
end Formalism.ExponentWindows.E.XDivisibilityOfActions
