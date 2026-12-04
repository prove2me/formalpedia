-- Prove2me | solution 1 for Formalism.L2.Col.yIntAt_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:59.560134+00:00
-- url     : https://prove2.me/submissions/01e4d5ab-e79b-4b8d-b443-cdfcd3ee61ac

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Lift
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lift
section Top
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable {u : Pr.Word} {m2 : ℕ} (T : ChTh W sel mu u m2)
end Top
section LiftEx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
private theorem mk_mul_reduction_eq_mk {P : HeightOneSpectrum (𝓞 E)} {a : E} {r s : 𝓞 E} (hs : s ∉ P.asIdeal)
    (hrs : algebraMap (𝓞 E) E s * a = algebraMap (𝓞 E) E r) :
    Ideal.Quotient.mk P.asIdeal s * redP P a = Ideal.Quotient.mk P.asIdeal r := by
  haveI : P.asIdeal.IsMaximal := P.isMaximal
  have hs0 : Ideal.Quotient.mk P.asIdeal s ≠ 0 := fun h0 => hs (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv hs0
  have hex : ∃ c : 𝓞 E ⧸ P.asIdeal, ∃ r s : 𝓞 E, s ∉ P.asIdeal ∧
      algebraMap (𝓞 E) E s * a = algebraMap (𝓞 E) E r ∧
      Ideal.Quotient.mk P.asIdeal s * c = Ideal.Quotient.mk P.asIdeal r :=
    ⟨b * Ideal.Quotient.mk P.asIdeal r, r, s, hs, hrs, by rw [← mul_assoc, hb, one_mul]⟩
  unfold redP
  rw [dif_pos hex]
  obtain ⟨r', s', hs', hrs', hc⟩ := hex.choose_spec
  have key : s * r' = s' * r := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_mul, map_mul, ← hrs', ← hrs]
    ring
  have hs0' : Ideal.Quotient.mk P.asIdeal s' ≠ 0 := fun h0 => hs' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  apply mul_left_cancel₀ hs0'
  rw [← mul_assoc, mul_comm (Ideal.Quotient.mk P.asIdeal s'), mul_assoc, hc,
    ← map_mul (Ideal.Quotient.mk P.asIdeal) s r', key, map_mul]
end LiftEx
section Cmp
open Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
end Cmp
end Formalism.L2.Col
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a : E} (ha : IntAt P a) (h : redP P a ≠ 0) : IntAt P a⁻¹ := by
  haveI : P.asIdeal.IsPrime := P.isPrime
  obtain ⟨r, s, hs, hrs⟩ := ha
  have hr : r ∉ P.asIdeal := by
    intro hr
    apply h
    have h1 := mk_mul_reduction_eq_mk hs hrs
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr] at h1
    have hs0 : Ideal.Quotient.mk P.asIdeal s ≠ 0 := fun h0 => hs (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact (mul_eq_zero.mp h1).resolve_left hs0
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hr
    have : r = 0 := IsFractionRing.injective (𝓞 E) E (by rw [map_zero, ← hrs, mul_zero])
    rw [this]
    exact Ideal.zero_mem _
  unfold IntAt
  exact ⟨s, r, hr, by rw [← hrs, mul_assoc, mul_inv_cancel₀ ha0, mul_one]⟩
end Formalism.L2.Col
