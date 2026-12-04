-- Prove2me | solution 1 for GlobalTheory.TwistChoice.induces_of_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:30:38.417005+00:00
-- url     : https://prove2.me/submissions/c265a0c5-e92e-46ee-a98b-59d0928f4a54

import Mathlib
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCharDescent
import Theorems.hex_08.hex_6f.Thm_GlobalTheory_TwistChoice_exists_intMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open GlobalTheory GlobalTheory.TwistChoice
variable {L : Type} [Field L] [NumberField L] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.TwistChoice
theorem _root_.solution (e : L →+* FractionRing O) (v : HeightOneSpectrum (𝓞 L))
    (h : ∀ x : 𝓞 L, x ∈ v.asIdeal ↔ ∃ y ∈ IsLocalRing.maximalIdeal O, algebraMap O (FractionRing O) y = e (x : L))
    (x : L) : v.valuation L x ≤ 1 ↔ e x ∈ (algebraMap O (FractionRing O)).range := by
  obtain ⟨φ, hφ⟩ := exists_intMap e
  have hinj : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O (FractionRing O)
  have hm : ∀ a : 𝓞 L, a ∈ v.asIdeal ↔ φ a ∈ IsLocalRing.maximalIdeal O := by
    intro a
    rw [h a]
    constructor
    · rintro ⟨y, hy, hye⟩
      rwa [← hinj (hye.trans (hφ a).symm)]
    · intro ha
      exact ⟨φ a, ha, hφ a⟩
  have he : ∀ a : 𝓞 L, e (algebraMap (𝓞 L) L a) = algebraMap O (FractionRing O) (φ a) := fun a => (hφ a).symm
  constructor
  · intro hx
    obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) v x hx
    have hdv : (d : 𝓞 L) ∉ v.asIdeal := d.2
    have hd : IsUnit (φ d) := by
      by_contra hd
      exact hdv ((hm d).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hd)))
    refine ⟨φ n * ((hd.unit⁻¹ : Oˣ) : O), ?_⟩
    have h1 := congrArg e hnd
    rw [map_mul, he, he] at h1
    rw [map_mul, ← h1, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
  · rintro ⟨y, hy⟩
    by_contra hx
    obtain ⟨n, d, hnd | hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (K := L) v x
    · have hdv : (d : 𝓞 L) ∉ v.asIdeal := d.2
      apply hx
      have h1 := congrArg (v.valuation L) hnd
      rw [map_mul, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := L) v).mpr hdv, mul_one] at h1
      rw [h1]
      exact HeightOneSpectrum.valuation_le_one (K := L) v n
    · have hdv : (d : 𝓞 L) ∉ v.asIdeal := d.2
      have hn : n ∈ v.asIdeal := by
        by_contra hn
        apply hx
        have h1 := congrArg (v.valuation L) hnd
        rw [map_mul, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := L) v).mpr hn,
          (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := L) v).mpr hdv, mul_one] at h1
        exact h1.le
      have h2 := congrArg e hnd
      rw [map_mul, he, he, ← hy, ← map_mul] at h2
      have h3 := hinj h2
      apply hdv
      rw [hm, ← h3]
      exact Ideal.mul_mem_left _ y ((hm n).mp hn)
end GlobalTheory.TwistChoice
