-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.frame_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:36:41.634157+00:00
-- url     : https://prove2.me/submissions/8c21b169-5fc3-4442-b61b-6c75686eae5e

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_de.hex_a6.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_it_lc
import Theorems.hex_dd.hex_ee.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_trunc_pull
import Theorems.hex_5b.hex_bd.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_phiIt_sum
import Theorems.hex_b9.hex_ed.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_mul
import Theorems.hex_2a.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_pow
import Theorems.hex_72.hex_4b.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_add
import Theorems.hex_40.hex_0f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_lc
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull
import Theorems.hex_67.hex_90.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_smul
import Theorems.hex_d1.hex_41.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_le
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm
import Theorems.hex_ab.hex_29.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___lc_dca7a85df204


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
theorem _root_.solution {ell j M g sig : ℕ} (hj : j ≤ ell) (hT : B.Trunc j M g sig) {i : ZMod n}
    (h9 : L.GamN i) (hH : L.H i M) {e : V} (he : e ∈ L.N i) :
    ∃ (K : ℕ) (x Q R : V), x ∈ L.N i ∧ L.γ i x - x ∈ sm (X ^ M) (L.N i) ∧
      x - B.lc ^ K • e ∈ sm X (L.N i) ∧ Q ∈ L.pull i ell ∧ R ∈ L.pull i ell ∧
      B.lc ^ sig • L.phiIt i ell x = B.lc ^ K • Q + B.ff' ell j M g • R := by
  obtain ⟨K, a, b, d, habd, hres⟩ := hH (-(L.γ i e - e)) (Submodule.neg_mem _ (h9 e he))
  have hx : ∀ t, ∃ x y : PowerSeries O, 1 ≤ t → t < M →
      B.lc ^ sig * ((⇑B.φ)^[ell] X) ^ t - B.lc ^ a t * x = y * B.ff' ell j M g := by
    intro t
    by_cases ht : 1 ≤ t ∧ t < M
    · obtain ⟨x, hx⟩ := trunc_pull B hj hT t (a t) (habd t ht.1 ht.2).2.1
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx
      exact ⟨x, y, fun _ _ => hy.symm⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose x y hxy using hx
  set v := ∑ t ∈ Finset.Ico 1 M, (B.lc ^ b t * X ^ t) • d t with hv
  have hvX : v ∈ sm X (L.N i) := by
    refine Submodule.sum_mem _ fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have : (B.lc ^ b (t + 1) * X ^ (t + 1)) • d (t + 1) =
        (X : PowerSeries O) • ((B.lc ^ b (t + 1) * X ^ t) • d (t + 1)) := by
      rw [smul_smul]
      congr 1
      ring
    rw [this]
    exact smul_mem_sm _ (Submodule.smul_mem _ _ (habd _ h1 h2).2.2)
  refine ⟨K, B.lc ^ K • e + v, B.lc ^ sig • L.phiIt i ell e +
    ∑ t ∈ Finset.Ico 1 M, x t • L.phiIt i ell (d t),
    ∑ t ∈ Finset.Ico 1 M, (B.lc ^ b t * y t) • L.phiIt i ell (d t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ he) (sm_le _ _ hvX)
  · convert hres using 1
    rw [map_add, γ_lc, smul_neg, smul_sub]
    abel
  · simpa using hvX
  · refine Submodule.add_mem _ (Submodule.smul_mem _ _ (phiIt_mem_pull L ell he))
      (Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
    exact phiIt_mem_pull L ell (habd t h1 h2).2.2
  · refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
    exact phiIt_mem_pull L ell (habd t h1 h2).2.2
  · rw [phiIt_add, phiIt_lc, hv, hh_phiIt_sum, smul_add, smul_add, Finset.smul_sum,
      Finset.smul_sum, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib, smul_comm]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
    obtain ⟨hK, -, -⟩ := habd t h1 h2
    have h := hxy t h1 h2
    rw [phiIt_smul, it_mul, it_lc, it_pow, smul_smul, smul_smul, smul_smul, ← add_smul, ← hK]
    congr 1
    linear_combination (B.lc ^ b t) * h
end Formalism.ExponentWindows.E.XDivisibilityOfActions
