-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.inv_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:36:46.763007+00:00
-- url     : https://prove2.me/submissions/a7126280-1ba9-45f1-82f5-df9e6ef04f88

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_41.hex_59.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_it_sum
import Theorems.hex_de.hex_a6.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_it_lc
import Theorems.hex_dd.hex_ee.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_trunc_pull
import Theorems.hex_ea.hex_37.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_XM_pull
import Theorems.hex_5b.hex_bd.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_phiIt_sum
import Theorems.hex_b9.hex_ed.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_mul
import Theorems.hex_2a.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_pow
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_72.hex_4b.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_add
import Theorems.hex_40.hex_0f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_lc
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull
import Theorems.hex_67.hex_90.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_smul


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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution {ell j M g sig : ℕ} (hj : j ≤ ell) (hG : B.Good j M g) (hT : B.Trunc j M g sig)
    {i : ZMod n} {r : ℕ} {e : Fin r → V} (hI : L.Hinv i M e) (m : Fin r) :
    ∃ (K K₀ : ℕ) (Z : Fin r → PowerSeries O) (D : Fin r → V) (R : V),
      (∀ k, D k ∈ L.N i ∧ D k - B.lc ^ K₀ • e k ∈ sm X (L.N i) ∧
        L.γ i (D k) - D k ∈ sm (X ^ M) (L.N i)) ∧ R ∈ L.pull i ell ∧
      B.lc ^ sig • B.lc ^ (K + K₀) • L.phiIt i ell (e m) =
        B.lc ^ K • ∑ k, Z k • L.phiIt i ell (D k) + B.ff' ell j M g • R := by
  obtain ⟨K, K₀, a, b, y, D, hab, hD, hres⟩ := hI m
  have hx : ∀ t, ∃ x z : PowerSeries O, t < M →
      B.lc ^ sig * ((⇑B.φ)^[ell] X) ^ t - B.lc ^ a t * x = z * B.ff' ell j M g := by
    intro t
    by_cases ht : t < M
    · obtain ⟨x, hx⟩ := trunc_pull B hj hT t (a t) (hab t ht).2
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hx
      exact ⟨x, z, fun _ => hz.symm⟩
    · exact ⟨0, 0, fun h1 => absurd h1 ht⟩
  choose x z hxz using hx
  obtain ⟨τ, hτ⟩ := Ideal.mem_span_singleton'.1 (XM_pull B hj hG)
  obtain ⟨n', hn', hne⟩ := mem_sm.1 hres
  refine ⟨K, K₀, fun k => ∑ t ∈ Finset.range M, x t * (⇑B.φ)^[ell] (y t k), D,
    ∑ k, (∑ t ∈ Finset.range M, B.lc ^ b t * z t * (⇑B.φ)^[ell] (y t k)) • L.phiIt i ell (D k) +
      (B.lc ^ sig * τ) • L.phiIt i ell n', hD, ?_, ?_⟩
  · refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (phiIt_mem_pull L ell (hD k).1)) (Submodule.smul_mem _ _ (phiIt_mem_pull L ell hn'))
  · have h1 : B.lc ^ (K + K₀) • e m =
        ∑ k, (∑ t ∈ Finset.range M, B.lc ^ b t * X ^ t * y t k) • D k +
          (X : PowerSeries O) ^ M • n' := by
      rw [hne]; abel
    rw [← phiIt_lc, h1, phiIt_add, hh_phiIt_sum, phiIt_smul, it_pow, ← hτ, smul_add, smul_add,
      Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib,
      smul_smul, smul_smul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [phiIt_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      rw [it_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.1 ht
      have h := hxz t ht'
      rw [it_mul, it_mul, it_lc, it_pow, ← (hab t ht').1]
      linear_combination (B.lc ^ b t * (⇑B.φ)^[ell] (y t k)) * h
    · congr 1
      ring
end Formalism.ExponentWindows.E.XDivisibilityOfActions
