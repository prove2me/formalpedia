-- Prove2me | solution 1 for GlobalTheory.HenQ.Regroup.fiber_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:21:57.477213+00:00
-- url     : https://prove2.me/submissions/c186b348-78c6-456c-a0de-af35133fa78f

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
import Theorems.hex_d5.hex_da.Thm_GlobalTheory_HenQ_Regroup_mem_fin
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_HenQ_Regroup_sum_eq
import Theorems.hex_f9.hex_a9.Thm_GlobalTheory_HenQ_Regroup_two_le_absNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
namespace GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField in
private lemma one_le_ramificationIdx_mul_inertiaDeg_of_mem (E : Type) [Field E]
    [NumberField E] (p : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    {P : Ideal (NumberField.RingOfIntegers E)}
    (hP : P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers E)) :
    1 ≤ p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P := by
  haveI := p.isMaximal
  rw [IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot] at hP
  haveI : P.IsPrime := hP.1
  haveI : P.LiesOver p.asIdeal := hP.2
  exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P p.ne_bot)
    (Ideal.inertiaDeg'_pos p.asIdeal P).ne')
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField in
private lemma card_le_sum_ramificationIdx_mul_inertiaDeg_le_two (E : Type) [Field E]
    [NumberField E] (hE : Module.finrank ℚ E = 2)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (T : Finset (Ideal (NumberField.RingOfIntegers E)))
    (hT : T ⊆ IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers E)) :
    T.card ≤ ∑ P ∈ T, p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P ∧
      ∑ P ∈ T, p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P ≤ 2 := by
  constructor
  · rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun P hP =>
      one_le_ramificationIdx_mul_inertiaDeg_of_mem E p (hT hP)
  · calc ∑ P ∈ T, p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P
        ≤ ∑ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers E),
            p.asIdeal.ramificationIdx' P * p.asIdeal.inertiaDeg' P :=
          Finset.sum_le_sum_of_subset hT
      _ = 2 := _root_.GlobalTheory.HenQ.Regroup.sum_eq E hE p
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
namespace GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField
namespace GlobalTheory.HenQ.Regroup
namespace _root_.GlobalTheory.HenQ.Regroup
theorem _root_.solution (E : Type) [Field E] [NumberField E]
    (hE : Module.finrank ℚ E = (2 : ℕ))
    (w v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))
    (hN : (Ideal.absNorm : Ideal (NumberField.RingOfIntegers E) → ℕ) w.asIdeal =
        (Ideal.absNorm : Ideal (NumberField.RingOfIntegers ℚ) → ℕ)
            (IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w).asIdeal ^
          (2 : ℕ))
    (hv : IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v =
        IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w) :
    v = w := by
  by_contra hne
  have hne' : w.asIdeal ≠ v.asIdeal := fun he => hne (HeightOneSpectrum.ext he).symm
  have hw := _root_.GlobalTheory.HenQ.Regroup.mem_fin E w
  have hvm := _root_.GlobalTheory.HenQ.Regroup.mem_fin E v
  rw [hv] at hvm
  set p := HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) w with hp
  haveI : w.asIdeal.LiesOver p.asIdeal := by
    rw [hp, HeightOneSpectrum.under_asIdeal]
    infer_instance
  have hn := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal p.asIdeal p.isPrime p.ne_bot
  rw [hN] at hn
  have hf : p.asIdeal.inertiaDeg' w.asIdeal = 2 :=
    (Nat.pow_right_injective (_root_.GlobalTheory.HenQ.Regroup.two_le_absNorm p) hn).symm
  have hwv := one_le_ramificationIdx_mul_inertiaDeg_of_mem E p hvm
  have hww := one_le_ramificationIdx_mul_inertiaDeg_of_mem E p hw
  have hsub : ({w.asIdeal, v.asIdeal} : Finset (Ideal (NumberField.RingOfIntegers E))) ⊆
      IsDedekindDomain.primesOverFinset p.asIdeal (NumberField.RingOfIntegers E) := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact hw
    · exact hvm
  have hle := (card_le_sum_ramificationIdx_mul_inertiaDeg_le_two E hE p _ hsub).2
  rw [Finset.sum_pair hne', hf] at hle
  rw [hf] at hww
  omega
end _root_.GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
