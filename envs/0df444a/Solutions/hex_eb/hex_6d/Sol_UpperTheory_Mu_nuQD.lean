-- Prove2me | solution 1 for UpperTheory.Mu.nuQD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:20:34.088719+00:00
-- url     : https://prove2.me/submissions/481ffd80-0f1e-497b-99ad-c87716165a1d

import Mathlib
import Definitions.hex_8f.hex_50.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsPrimitiveRootTorsionOrder
import Definitions.hex_fc.hex_1c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuBasic
import Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_TotientLeOfCycPowEqOne
import Definitions.hex_7a.hex_b9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuSumApprox
import Definitions.hex_70.hex_4f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostApprox
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuQDUnit
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1b.hex_94.Thm_Formalism_HC_HostRaw_coprime_QSd_q
import Theorems.hex_a0.hex_16.Thm_Formalism_HC_HostRaw_coprime_QSq_d
import Theorems.hex_10.hex_4d.Thm_Formalism_HC_HostRaw_d_ne_two
import Theorems.hex_f5.hex_fb.Thm_Formalism_HC_HostRaw_q_ne_two
import Theorems.hex_80.hex_f0.Thm_KStar_Tree_exists_sq_unit_not_dvd
import Theorems.hex_c8.hex_11.Thm_KStar_Tree_nuOf_le_of_approx
import Theorems.hex_9f.hex_57.Thm_UpperTheory_Mu_hostApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField Formalism.HC KStar.Tree
private theorem nuQD_unit (N M l : ℕ) [Fact l.Prime] (hN : N = M * l) (hM : M ≠ 0) (hc : M.Coprime l)
    (u : ℤ_[l]ˣ) :
    ∃ v : (ZMod N)ˣ, (v : ZMod N).val ≡ 1 [MOD M] ∧
      (l : ℤ_[l]) ^ N.factorization l ∣
        ((u ^ 2 : ℤ_[l]ˣ) : ℤ_[l]) - ((((v ^ 2 : (ZMod N)ˣ) : ZMod N).val : ℕ) : ℤ_[l]) := by
  subst hN
  have hl : l.Prime := Fact.out
  haveI : NeZero M := ⟨hM⟩
  haveI : NeZero (M * l) := ⟨mul_ne_zero hM hl.ne_zero⟩
  let e := ZMod.chineseRemainder hc
  let w : (ZMod M × ZMod l)ˣ := MulEquiv.prodUnits.symm (1, Units.map (PadicInt.toZMod : ℤ_[l] →+* ZMod l).toMonoidHom u)
  let v : (ZMod (M * l))ˣ := Units.map e.symm.toRingHom.toMonoidHom w
  have he : e (v : ZMod (M * l)) = (w : ZMod M × ZMod l) := by
    simp [v]
  have hw : (w : ZMod M × ZMod l) = (1, PadicInt.toZMod (u : ℤ_[l])) := rfl
  have h1 : ZMod.cast (v : ZMod (M * l)) = (1 : ZMod M) := by
    have := congrArg Prod.fst he
    rw [hw] at this
    simpa [e, ZMod.chineseRemainder] using this
  have h2 : ZMod.cast (v : ZMod (M * l)) = PadicInt.toZMod (u : ℤ_[l]) := by
    have := congrArg Prod.snd he
    rw [hw] at this
    simpa [e, ZMod.chineseRemainder] using this
  have hfac : (M * l).factorization l = 1 := by
    rw [Nat.factorization_mul hM hl.ne_zero]
    simp only [Finsupp.add_apply, hl.factorization_self]
    have : ¬ l ∣ M := fun h => by
      have h' := Nat.Coprime.coprime_dvd_left h hc
      have h'' : l = 1 := by simpa using h'
      exact hl.one_lt.ne' h''
    rw [Nat.factorization_eq_zero_of_not_dvd this]
  refine ⟨v, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, h1, Nat.cast_one]
  · rw [hfac, pow_one]
    have hk : PadicInt.toZMod (((u ^ 2 : ℤ_[l]ˣ) : ℤ_[l]) - ((((v ^ 2 : (ZMod (M * l))ˣ) : ZMod (M * l)).val : ℕ) : ℤ_[l])) = 0 := by
      rw [map_sub, map_natCast, ZMod.natCast_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        map_pow, ZMod.cast_pow (dvd_mul_left l M), h2, sub_self]
    have hmem : _ ∈ RingHom.ker (PadicInt.toZMod : ℤ_[l] →+* ZMod l) := hk
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    exact hmem
end

set_option autoImplicit false
open NumberField Formalism.HC KStar.Tree
namespace UpperTheory.Mu
theorem _root_.solution :
    ∀ (φ : Frame) (H : HostRaw φ) (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra H.E Ω] [IsAlgClosure H.E Ω] (n : ℕ), (l = H.q ∨ l = H.d) → ¬ (l - 1) / 2 ∣ n → nuOf l (cyc l H.E Ω) n = 0 := by
  intro φ H l _ Ω _ _ _ n hl hn
  have hl2 : l ≠ 2 := by
    rcases hl with rfl | rfl
    · exact H.q_ne_two
    · exact H.d_ne_two
  obtain ⟨u, hu⟩ := exists_sq_unit_not_dvd l n hn hl2
  have hle := nuOf_le_of_approx l (cyc l H.E Ω) n 0 (u ^ 2) ?_ hu
  · omega
  intro k
  have hN : H.condN = H.QS * H.q * H.d := rfl
  rcases hl with rfl | rfl
  · obtain ⟨v, hv1, hv⟩ := nuQD_unit H.condN (H.QS * H.d) H.q (by rw [hN]; ring)
      (mul_ne_zero H.QS_ne_zero H.d_prime.ne_zero) H.coprime_QSd_q u
    have ha : H.art (v ^ 2) = 1 := by
      rw [map_pow]
      exact H.art_q v hv1
    exact UpperTheory.Mu.hostApprox φ H H.q Ω (v ^ 2) ha (u ^ 2) hv k
  · obtain ⟨v, hv1, hv⟩ := nuQD_unit H.condN (H.QS * H.q) H.d hN
      (mul_ne_zero H.QS_ne_zero H.q_prime.ne_zero) H.coprime_QSq_d u
    have ha : H.art (v ^ 2) = 1 := by
      haveI : NeZero (H.QS * H.q) := ⟨mul_ne_zero H.QS_ne_zero H.q_prime.ne_zero⟩
      haveI : NeZero H.condN := ⟨H.condN_ne_zero⟩
      have hdvd : H.QS * H.q ∣ H.condN := ⟨H.d, hN⟩
      have hv2 : ((v ^ 2 : (ZMod H.condN)ˣ) : ZMod H.condN).val ≡ 1 [MOD H.QS * H.q] := by
        have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv1
        rw [ZMod.natCast_val] at h1
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, Units.val_pow_eq_pow_val,
          ZMod.cast_pow hdvd, h1]
        simp
      have hd2 := H.art_d (v ^ 2) hv2
      rw [map_pow] at hd2 ⊢
      rcases H.art_d v hv1 with h | h
      · rw [h, one_pow]
      · rw [h] at hd2 ⊢
        rcases hd2 with h' | h'
        · exact h'
        · have hi : φ.iod = 1 := by
            rw [pow_two] at h'
            exact mul_eq_left.mp h'
          rw [hi, one_pow]
    exact UpperTheory.Mu.hostApprox φ H H.d Ω (v ^ 2) ha (u ^ 2) hv k
end UpperTheory.Mu
