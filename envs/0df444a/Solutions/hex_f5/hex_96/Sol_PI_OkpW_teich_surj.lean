-- Prove2me | solution 1 for PI.OkpW.teich_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:44:03.956801+00:00
-- url     : https://prove2.me/submissions/d7faa6b1-ea88-40d3-96f9-742a7a5dcb1c

import Mathlib
import Definitions.hex_37.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_DvdPowQSub
import Definitions.hex_10.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_TeichNeZero
import Theorems.hex_23.hex_8a.Thm_PI_OkpW_teich_root
import Theorems.hex_8f.hex_0c.Thm_PI_OkpW_teich_inj
import Theorems.hex_79.hex_b4.Thm_PI_OkpW_finite_quot
import Theorems.hex_e8.hex_00.Thm_PI_OkpW_isMaximal_span_p
import Theorems.hex_ec.hex_8a.Thm_PI_OkpW_natCard_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
open PI PI.OkpW
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
variable (hq : ∀ b : 𝓞 K, (p : 𝓞 K) ∣ b ^ (p ^ 2) - b)
include hq
namespace PI.OkpW
theorem _root_.solution (hK : Module.finrank ℚ K = 2) (τ : K →+* ℂ_[p])
    (hP : (Ideal.span {(p : 𝓞 K)}).IsPrime) {ζ : ℂ_[p]} (hζ : ζ ^ (p ^ 2 - 1) = 1) :
    ∃ a : 𝓞 K, teich τ a = ζ := by
  classical
  have : (Ideal.span {(p : 𝓞 K)}).IsMaximal := isMaximal_span_p hP
  letI : Field (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) := Ideal.Quotient.field _
  have : Finite (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) := finite_quot hK
  letI : Fintype (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) := Fintype.ofFinite _
  set g : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)} → 𝓞 K :=
    Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : 𝓞 K)})) with hgdef
  have hg : ∀ x, Ideal.Quotient.mk _ (g x) = x := Function.surjInv_eq _
  have hn : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt)
  have hnd : ∀ u : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})ˣ, ¬ (p : 𝓞 K) ∣ g u := fun u hd =>
    u.ne_zero (by rw [← hg u]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hd))
  let f : (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})ˣ → ℂ_[p] := fun u => teich τ (g u)
  have hf : Function.Injective f := fun u v huv => Units.ext (by
    rw [← hg u, ← hg v]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (teich_inj hq τ hP huv)))
  set T := (Polynomial.nthRoots (p ^ 2 - 1) (1 : ℂ_[p])).toFinset with hT
  have hsub : Finset.univ.image f ⊆ T := by
    intro x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hT, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    exact teich_root hq τ hP (hnd u)
  have hcardQ : Fintype.card (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_quot hK
  have hcardU : Fintype.card (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})ˣ = p ^ 2 - 1 := by
    rw [Fintype.card_units, hcardQ]
  have hcardT : T.card ≤ p ^ 2 - 1 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have heq : Finset.univ.image f = T := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, hcardU]
    exact hcardT)
  have hζT : ζ ∈ T := by
    rw [hT, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    exact hζ
  rw [← heq] at hζT
  obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hζT
  exact ⟨g u, hu⟩
end PI.OkpW
