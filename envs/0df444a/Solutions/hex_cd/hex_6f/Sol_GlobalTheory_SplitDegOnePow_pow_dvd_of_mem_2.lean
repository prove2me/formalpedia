-- Prove2me | solution 2 for GlobalTheory.SplitDegOnePow.pow_dvd_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:19:49.123305+00:00
-- url     : https://prove2.me/submissions/09e97cf6-e177-4135-9aef-ea788eb1948f

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_b0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NatCastNotMemUnderSq
import Definitions.hex_80.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlacesMul
import Definitions.hex_eb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitDegreeOnePlaceEqExp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open NumberField IsDedekindDomain Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDegOnePow
variable {K : Type} [Field K] [NumberField K]
theorem _root_.solution (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K))
    (hvI : IsCoprime v.asIdeal I) (hpI : Ideal.span {(p : 𝓞 K)} = v.asIdeal * I) (n : ℕ) (r : ℤ)
    (hr : (r : 𝓞 K) ∈ v.asIdeal ^ n) : (p : ℤ) ^ n ∣ r := by
  classical
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hv0 : v.asIdeal ≠ 0 := v.ne_bot
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have hv : (r : 𝓞 K) ∈ v.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero n) hr
    have hpr : (p : ℤ) ∣ r := by
      by_contra h
      have hc : IsCoprime (p : ℤ) r := (Irreducible.coprime_iff_not_dvd hp'.irreducible).2 h
      obtain ⟨a, b, hab⟩ := hc
      have hpv : (p : 𝓞 K) ∈ v.asIdeal := by
        have : Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal := by rw [hpI]; exact Ideal.mul_le_left
        exact this (Ideal.mem_span_singleton_self _)
      have h1 : (a : 𝓞 K) * (p : 𝓞 K) + (b : 𝓞 K) * (r : 𝓞 K) ∈ v.asIdeal :=
        v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hpv) (v.asIdeal.mul_mem_left _ hv)
      have h2 := congrArg (Int.cast : ℤ → 𝓞 K) hab
      push_cast at h2
      rw [h2] at h1
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨r', rfl⟩ := hpr
    have key : (r' : 𝓞 K) ∈ v.asIdeal ^ n := by
      rw [← Ideal.dvd_span_singleton] at hr ⊢
      have e : Ideal.span {(((p : ℤ) * r' : ℤ) : 𝓞 K)} = v.asIdeal * (Ideal.span {(r' : 𝓞 K)} * I) := by
        push_cast
        rw [← Ideal.span_singleton_mul_span_singleton]
        rw [hpI]; ring
      rw [e, pow_succ'] at hr
      have hr2 := (mul_dvd_mul_iff_left hv0).1 hr
      exact (hvI.pow_left).dvd_of_dvd_mul_right hr2
    have := ih r' key
    rw [pow_succ']
    exact mul_dvd_mul_left _ this
