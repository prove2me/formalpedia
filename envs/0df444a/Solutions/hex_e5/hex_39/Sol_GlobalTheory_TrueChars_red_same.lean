-- Prove2me | solution 1 for GlobalTheory.TrueChars.red_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:33:48.422181+00:00
-- url     : https://prove2.me/submissions/ae06d6d4-6710-407e-86b9-0eb8e91a59f5

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Theorems.hex_6c.hex_ff.Thm_GlobalTheory_TrueChars_absNorm_span_of_mul_eq
import Theorems.hex_25.hex_e2.Thm_GlobalTheory_TrueChars_exists_nat_red
import Theorems.hex_60.hex_f6.Thm_GlobalTheory_TrueChars_conj_mem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.TrueChars
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) {i : Fin 2} {w w' : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vG i)
    (hw' : w' ∈ Pr.vG i) (φ : (𝓞 X.E ⧸ w.asIdeal) ≃+* ZMod (Pr.g i)) (φ' : (𝓞 X.E ⧸ w'.asIdeal) ≃+* ZMod (Pr.g i))
    {x : X.E} (hx : x ∈ X.Kq) (hi : IntAt w x) (hi' : IntAt w' x) : φ (redP w x) = φ' (redP w' x) := by
  have hp := hPr.g_prime i
  have := Fact.mk hp
  have hbar : ((X.conjO (Pr.piG i) : 𝓞 X.E) : X.E) ∈ X.Kq := by
    intro τ τ'
    show X.emb τ (star ((Pr.piG i : 𝓞 X.E) : X.E)) = X.emb τ' (star ((Pr.piG i : 𝓞 X.E) : X.E))
    rw [hX.emb_star, hX.emb_star, hPr.piG_Kq i τ τ']
  have hint : ∀ (y : 𝓞 X.E) (hy : (y : X.E) ∈ X.Kq), ∃ a : 𝓞 X.Kq, RingOfIntegers.mapRingHom X.Kq.subtype a = y :=
    fun y hy => by
    have h1 : IsIntegral ℤ (⟨y, hy⟩ : X.Kq) :=
      (isIntegral_algHom_iff X.Kq.subtype.toIntAlgHom X.Kq.subtype.injective).1 y.isIntegral_coe
    exact ⟨⟨⟨y, hy⟩, h1⟩, rfl⟩
  obtain ⟨a, ha⟩ := hint _ (hPr.piG_Kq i)
  obtain ⟨b, hb⟩ := hint _ hbar
  have hinj : Function.Injective (RingOfIntegers.mapRingHom X.Kq.subtype) := fun u v h =>
    RingOfIntegers.ext (X.Kq.subtype.injective (congrArg (fun z : 𝓞 X.E => (z : X.E)) h))
  have hab : a * b = (Pr.g i : 𝓞 X.Kq) := hinj (by rw [map_mul, ha, hb, map_natCast, hPr.piG_norm])
  have hnu : ¬ IsUnit (X.conjO (Pr.piG i)) := fun h =>
    w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (conj_mem hPr hw) h)
  have hN := absNorm_span_of_mul_eq hX.quad hp hab
    (fun h => hnu (ha ▸ (h.map (RingOfIntegers.mapRingHom X.Kq.subtype)).map X.conjO))
    (fun h => hnu (hb ▸ h.map (RingOfIntegers.mapRingHom X.Kq.subtype)))
  obtain ⟨n, d, hd, h⟩ := exists_nat_red X.Kq.subtype hp hN ⟨x, hx⟩
  rw [hb] at hd h
  have hd0 : (d : ZMod (Pr.g i)) ≠ 0 := by
    rw [← map_natCast φ]
    exact fun h0 => hd w (conj_mem hPr hw) (φ.injective (by rw [h0, map_zero]))
  rcases h with h | h
  · have h1 := congrArg φ (h w (conj_mem hPr hw) hi)
    have h2 := congrArg φ' (h w' (conj_mem hPr hw') hi')
    rw [map_mul, map_natCast, map_natCast] at h1 h2
    exact mul_left_cancel₀ hd0 (h1.trans h2.symm)
  · have h1 := congrArg φ (h w (conj_mem hPr hw) hi)
    have h2 := congrArg φ' (h w' (conj_mem hPr hw') hi')
    rw [map_mul, map_natCast, map_natCast] at h1 h2
    have hn0 : (n : ZMod (Pr.g i)) ≠ 0 := fun h0 => hd0 (by rw [← h1, h0, zero_mul])
    exact mul_left_cancel₀ hn0 (h1.trans h2.symm)
end GlobalTheory.TrueChars
