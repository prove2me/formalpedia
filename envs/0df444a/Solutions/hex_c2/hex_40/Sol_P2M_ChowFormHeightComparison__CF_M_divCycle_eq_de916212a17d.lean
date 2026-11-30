-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_M_divCycle_eq_de916212a17d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:12.154923+00:00
-- url     : https://prove2.me/submissions/7e6dae43-8333-44e2-8047-8a2dd4733553

import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_e5.hex_26.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IsProjPrimeOfRelComps
import Theorems.hex_c1.hex_df.Thm_P2M_ChowFormHeightComparison__CF_M_comap_map_dd27e24cf9ae
import Theorems.hex_c5.hex_d4.Thm_P2M_ChowFormHeightComparison__CF_M_isPrime_map_b0460a2b0cb2
import Theorems.hex_d6.hex_92.Thm_P2M_ChowFormHeightComparison__CF_M_map_comap_9ff53a14c008
import Theorems.hex_16.hex_b8.Thm_P2M_ChowFormHeightComparison__CF_M_comap_bot_c672b5f629a0
import Theorems.hex_e1.hex_c6.Thm_P2M_ChowFormHeightComparison__CF_M_map_linForm_282a43f1c3e3
import Theorems.hex_1c.hex_41.Thm_P2M_ChowFormHeightComparison__CF_M_mem_relComps_map_4515c9fd90ae
import Theorems.hex_a7.hex_39.Thm_P2M_ChowFormHeightComparison__CF_M_localMult_map__4b830c4ef3b0
import Theorems.hex_1c.hex_51.Thm_P2M_GroundTheory_Heights__Heights_fundCycle_apply_311d00b01b4c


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
open MvPolynomial NumberField IsDedekindDomain
open GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.M
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "φ" => (MvPolynomial.map (algebraMap (𝓞 K) K) : MvPolynomial (Fin m) (𝓞 K) →+* MvPolynomial (Fin m) K)
local notation "CC" => (C : 𝓞 K →+* MvPolynomial (Fin m) (𝓞 K))
variable {P : Ideal (MvPolynomial (Fin m) (𝓞 K))} {u : Fin m → 𝓞 K} {ι : Type} {S : Finset ι}
  {Pt : ι → Ideal (MvPolynomial (Fin m) (𝓞 K))} {μ : ι → ℤ}
open Classical
namespace ChowFormHeightComparison₂.CF.M
theorem _root_.solution (hi : Function.Injective Pt)
    (hS : ∀ W, W ∈ relComps (P ⊔ Ideal.span {linForm u}) ↔ ∃ z ∈ S, Pt z = W)
    (hμ : ∀ z ∈ S, μ z = localMult (P ⊔ Ideal.span {linForm u}) (Pt z)) (hμ0 : ∀ z ∈ S, μ z ≠ 0) :
    (∀ z ∈ S, (Pt z).comap CC = ⊥ → (Pt z).map φ ∈ (divCycle (P.map φ) fun j => (u j : K)).support) ∧
    ∀ F : Ideal (MvPolynomial (Fin m) K) → ℝ,
      ∑ W ∈ (divCycle (P.map φ) fun j => (u j : K)).support, ((divCycle (P.map φ) fun j => (u j : K)) W : ℝ) * F W =
        ∑ z ∈ S with (Pt z).comap CC = ⊥, (μ z : ℝ) * F ((Pt z).map φ) := by
  have hJ : P.map φ ⊔ Ideal.span {linForm fun j => (u j : K)} = (P ⊔ Ideal.span {linForm u}).map φ := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_linForm]
  have hp (z) (hz : z ∈ S) : (Pt z).IsPrime := ((hS _).2 ⟨z, hz, rfl⟩).1.1.1
  have hval (z) (hz : z ∈ S) (h : (Pt z).comap CC = ⊥) :
      ((divCycle (P.map φ) fun j => (u j : K)) ((Pt z).map φ) : ℤ) = μ z := by
    have := isPrime_map (hp z hz) h
    rw [divCycle, hJ, fundCycle_apply, if_pos (mem_relComps_map.2 (by
      rw [comap_map (hp z hz) h]; exact (hS _).2 ⟨z, hz, rfl⟩)), localMult_map', comap_map (hp z hz) h, hμ z hz]
  have hmem (z) (hz : z ∈ S) (h : (Pt z).comap CC = ⊥) :
      (Pt z).map φ ∈ (divCycle (P.map φ) fun j => (u j : K)).support :=
    Finsupp.mem_support_iff.2 fun e => hμ0 z hz ((hval z hz h).symm.trans (by rw [e]; rfl))
  refine ⟨hmem, fun F => (Finset.sum_bij (fun z _ => (Pt z).map φ) (fun z hz => ?_) (fun z hz z' hz' e => ?_)
    (fun W hW => ?_) fun z hz => ?_).symm⟩
  · rw [Finset.mem_filter] at hz
    exact hmem z hz.1 hz.2
  · rw [Finset.mem_filter] at hz hz'
    exact hi ((comap_map (hp z hz.1) hz.2).symm.trans ((congrArg _ e).trans (comap_map (hp z' hz'.1) hz'.2)))
  · have h1 : W ∈ relComps ((P ⊔ Ideal.span {linForm u}).map φ) := by
      by_contra hn
      refine Finsupp.mem_support_iff.1 hW ?_
      rw [divCycle, hJ, fundCycle_apply, if_neg hn]
    obtain ⟨z, hz, e⟩ := (hS _).1 (mem_relComps_map.1 h1)
    exact ⟨z, Finset.mem_filter.2 ⟨hz, e ▸ comap_bot h1.1.1.1.ne_top⟩, by rw [e, map_comap]⟩
  · rw [Finset.mem_filter] at hz
    rw [← hval z hz.1 hz.2, Int.cast_natCast]
end ChowFormHeightComparison₂.CF.M
