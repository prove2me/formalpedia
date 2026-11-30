-- Prove2me | solution 1 for Formalism.BasicNotions.D7.T_mod_gg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:34:56.010589+00:00
-- url     : https://prove2.me/submissions/2d261603-2350-44b1-a3cc-7d6ebc074f0f

import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.BasicNotions NumberField Formalism.BasicNotions.D7

theorem aux_dvd (D : D7) (u : D.what₂.Word) : (D.modT : ℤ) ∣ ((D.mem u).A.T : ℤ) - 1 := by
  obtain ⟨π, _, hπ, hmem⟩ := D.T_norm u
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 hmem
  have hM : D.modT = D.host.QS * D.host.q * D.host.d * (D.host.g 0 * D.host.g 1) ^ 2 := rfl
  have hMpos : 0 < D.modT := by
    rw [hM]
    have h1 : 0 < D.host.QS := D.host.QS_pos
    have h2 : 0 < D.host.q := D.host.hyp.1.pos
    have h3 : 0 < D.host.d := D.host.hyp.2.1.pos
    have h4 : 0 < D.host.g 0 := (D.host.g_prime 0).pos
    have h5 : 0 < D.host.g 1 := (D.host.g_prime 1).pos
    positivity
  have hpi : (π : D.host.E) = 1 + (D.modT : D.host.E) * (a : D.host.E) := by
    have := congrArg (fun z : 𝓞 D.host.E => (z : D.host.E)) ha
    simp only [map_sub, map_one, map_mul, map_natCast] at this
    rw [hM]
    linear_combination this
  obtain ⟨c, hc⟩ : ∃ c : D.host.E →+* D.host.E, ∀ x, c x = D.host.conj x := by
    refine ⟨{ toFun := fun x => D.host.conj x, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, fun _ => rfl⟩
    · exact map_one _
    · intro x y; exact map_mul _ _ _
    · exact map_zero _
    · intro x y; exact map_add _ _ _
  have hint : IsIntegral ℤ (c (a : D.host.E)) := map_isIntegral_int c a.2
  set b : D.host.E := (a : D.host.E) + c (a : D.host.E) + (D.modT : D.host.E) * (a : D.host.E) * c (a : D.host.E) with hb
  have hbint : IsIntegral ℤ b := by
    have hMi : IsIntegral ℤ (D.modT : D.host.E) := by
      have : (D.modT : D.host.E) = algebraMap ℤ D.host.E (D.modT : ℤ) := by simp
      rw [this]; exact isIntegral_algebraMap
    exact (IsIntegral.add (IsIntegral.add a.2 hint) (IsIntegral.mul (IsIntegral.mul hMi a.2) hint))
  have key : ((D.mem u).A.T : D.host.E) - 1 = (D.modT : D.host.E) * b := by
    have h2 : D.host.conj (π : D.host.E) = 1 + (D.modT : D.host.E) * c (a : D.host.E) := by
      rw [← hc, hpi, map_add, map_one, map_mul, map_natCast]
    rw [← hπ, h2, hpi, hb]; ring
  have hM0 : (D.modT : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
  set r : ℚ := ((((D.mem u).A.T : ℤ) - 1 : ℤ) : ℚ) / (D.modT : ℚ) with hr
  have hrb : algebraMap ℚ D.host.E r = b := by
    have hM0E : (D.modT : D.host.E) ≠ 0 := by exact_mod_cast hMpos.ne'
    rw [hr, map_div₀, map_intCast, map_natCast, div_eq_iff hM0E]
    push_cast
    rw [key, mul_comm]
  have hri : IsIntegral ℤ r := by
    have : IsIntegral ℤ (algebraMap ℚ D.host.E r) := by rw [hrb]; exact hbint
    exact (isIntegral_algebraMap_iff (algebraMap ℚ D.host.E).injective).1 this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hri
  refine ⟨z, ?_⟩
  have : (((((D.mem u).A.T : ℤ) - 1 : ℤ)) : ℚ) = ((D.modT : ℤ) * z : ℤ) := by
    have h := hz
    rw [hr, eq_div_iff hM0] at h
    rw [← h]
    push_cast
    simp [mul_comm]
  exact_mod_cast this

theorem aux_mod (D : D7) (u : D.what₂.Word) (m : ℕ) (hm : 1 < m) (h : m ∣ D.modT) : (D.mem u).A.T % m = 1 := by
  have h1 : (m : ℤ) ∣ ((D.mem u).A.T : ℤ) - 1 := (Int.natCast_dvd_natCast.2 h).trans (aux_dvd D u)
  have h2 : Nat.ModEq m 1 (D.mem u).A.T := by
    rw [Nat.modEq_iff_dvd]; simpa using h1
  have := h2.symm
  rw [Nat.ModEq, Nat.mod_eq_of_lt hm] at this
  exact this

theorem aux_pos (D : D7) : 0 < D.host.QS ∧ 1 < D.host.q ∧ 1 < D.host.d ∧ (∀ i, 1 < D.host.g i) ∧ 4 ∣ D.host.QS := by
  refine ⟨D.host.QS_pos, D.host.hyp.1.one_lt, D.host.hyp.2.1.one_lt, fun i => (D.host.g_prime i).one_lt, ?_⟩
  have h4 : 4 ∣ 2 ^ (D.R.toFrame.e + 2) := ⟨2 ^ D.R.toFrame.e, by rw [pow_add]; ring⟩
  exact h4.trans D.host.tower_dvd

theorem aux_d1 (D : D7) : D.host.QS ∣ D.modT ∧ D.host.q ∣ D.modT ∧ D.host.d ∣ D.modT ∧ (D.host.g 0 * D.host.g 1) ^ 2 ∣ D.modT ∧
    (∀ i, D.host.g i ∣ D.modT) ∧ D.host.QS * D.host.q * D.host.d ∣ D.modT := by
  have hM : D.modT = D.host.QS * D.host.q * D.host.d * (D.host.g 0 * D.host.g 1) ^ 2 := rfl
  have c : D.host.QS * D.host.q * D.host.d ∣ D.modT := hM ▸ dvd_mul_right _ _
  have gg : (D.host.g 0 * D.host.g 1) ^ 2 ∣ D.modT := hM ▸ dvd_mul_left _ _
  refine ⟨(dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans c), (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans c),
    (dvd_mul_left _ _).trans c, gg, ?_, c⟩
  intro i
  have h2 : D.host.g 0 * D.host.g 1 ∣ (D.host.g 0 * D.host.g 1) ^ 2 := dvd_pow_self _ two_ne_zero
  fin_cases i
  · exact (dvd_mul_right _ _).trans (h2.trans gg)
  · exact (dvd_mul_left _ _).trans (h2.trans gg)
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open Formalism.BasicNotions.D7
variable (D : D7)
theorem _root_.solution (u : D.what₂.Word) : (D.mem u).A.T % (D.host.g 0 * D.host.g 1) ^ 2 = 1  := by
  refine aux_mod D u _ ?_ (aux_d1 D).2.2.2.1
  have h0 := (aux_pos D).2.2.2.1 0
  have h1 := (aux_pos D).2.2.2.1 1
  exact Nat.one_lt_pow two_ne_zero (lt_of_lt_of_le h0 (Nat.le_mul_of_pos_right _ (by omega)))

