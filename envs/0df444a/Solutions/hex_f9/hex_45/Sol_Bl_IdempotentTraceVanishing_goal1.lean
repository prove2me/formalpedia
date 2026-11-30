-- Prove2me | solution 1 for Bl.IdempotentTraceVanishing.goal1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:22:35.931017+00:00
-- url     : https://prove2.me/submissions/c3b31f24-4004-4698-ad24-cf8273f1a7c7

import Mathlib
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
import Definitions.hex_07.hex_cb.Def_Lemmata_IdempotentTraceVanishing_TraceAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Bl.IdempotentTraceVanishing
private lemma trace_aeval_eq_zero {K : Type} [Field K] {a : ℕ} (M : Matrix (Fin a) (Fin a) K)
    (h : ∀ m : ℕ, 0 < m → Matrix.trace (M ^ m) = 0) (p : Polynomial K) (hp : p.coeff 0 = 0) :
    Matrix.trace (Polynomial.aeval M p) = 0 := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.trace_smul]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hp, zero_smul]
  · rw [h i hi, smul_zero]
private lemma idem_eq_zero {K : Type} [Field K] [CharZero K] {a : ℕ}
    (E : Matrix (Fin a) (Fin a) K) (hE : E * E = E) (ht : Matrix.trace E = 0) : E = 0 := by
  have hf : IsIdempotentElem (Matrix.toLin' E) := by
    show Matrix.toLin' E * Matrix.toLin' E = Matrix.toLin' E
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hE]
  have htf : LinearMap.trace K _ (Matrix.toLin' E) = 0 := by
    rw [Matrix.trace_toLin'_eq, ht]
  have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hf htf
  exact Matrix.toLin'.injective (by rw [h0, map_zero])
private lemma key {K : Type} [Field K] [CharZero K] {a : ℕ} (M : Matrix (Fin a) (Fin a) K)
    (h : ∀ m : ℕ, 0 < m → Matrix.trace (M ^ m) = 0) : IsNilpotent M := by
  classical
  set r : Polynomial K := Polynomial.X * M.charpoly with hr
  have hr0 : r ≠ 0 := mul_ne_zero Polynomial.X_ne_zero M.charpoly_monic.ne_zero
  have hrM : Polynomial.aeval M r = 0 := by
    rw [hr, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  obtain ⟨q, hq, hndvd⟩ := r.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hr0 0
  set k := r.rootMultiplicity 0 with hk
  rw [map_zero, sub_zero] at hq hndvd
  have hkpos : 0 < k := by
    rw [hk, Polynomial.rootMultiplicity_pos hr0]
    simp [hr]
  have hcop : IsCoprime (Polynomial.X ^ k) q :=
    ((Polynomial.irreducible_X).coprime_iff_not_dvd.2 hndvd).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  have hE : Polynomial.aeval M (u * Polynomial.X ^ k) * Polynomial.aeval M (u * Polynomial.X ^ k)
      = Polynomial.aeval M (u * Polynomial.X ^ k) := by
    have h1 : (1 : Matrix (Fin a) (Fin a) K) - Polynomial.aeval M (u * Polynomial.X ^ k)
        = Polynomial.aeval M (v * q) := by
      rw [sub_eq_iff_eq_add', ← map_add, huv, map_one]
    have h2 : Polynomial.aeval M (u * Polynomial.X ^ k) *
        (1 - Polynomial.aeval M (u * Polynomial.X ^ k)) = 0 := by
      rw [h1, ← map_mul]
      have : u * Polynomial.X ^ k * (v * q) = (u * v) * r := by rw [hq]; ring
      rw [this, map_mul, hrM, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    exact h2.symm
  have ht : Matrix.trace (Polynomial.aeval M (u * Polynomial.X ^ k)) = 0 := by
    apply trace_aeval_eq_zero M h
    rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)]
  have hE0 := idem_eq_zero _ hE ht
  refine ⟨k, ?_⟩
  calc M ^ k = M ^ k * Polynomial.aeval M (u * Polynomial.X ^ k + v * q) := by
        rw [huv, map_one, mul_one]
    _ = Polynomial.aeval M (Polynomial.X ^ k * (u * Polynomial.X ^ k + v * q)) := by
        rw [map_mul, map_pow, Polynomial.aeval_X]
    _ = Polynomial.aeval M (Polynomial.X ^ k * (u * Polynomial.X ^ k)) + Polynomial.aeval M (v * r) := by
        have hpoly : Polynomial.X ^ k * (u * Polynomial.X ^ k + v * q)
            = Polynomial.X ^ k * (u * Polynomial.X ^ k) + v * r := by rw [hq]; ring
        rw [hpoly, map_add]
    _ = M ^ k * Polynomial.aeval M (u * Polynomial.X ^ k) + Polynomial.aeval M (v * r) := by
        rw [map_mul (Polynomial.aeval M) (Polynomial.X ^ k), map_pow, Polynomial.aeval_X]
    _ = 0 := by rw [hE0, mul_zero, map_mul, hrM, mul_zero, add_zero]
end Bl.IdempotentTraceVanishing
end

set_option autoImplicit false
open Bl Bl.IdempotentTraceVanishing
namespace Bl.IdempotentTraceVanishing
theorem _root_.solution :
  PI.SSAscent.UnitaryGroupMassFormula.TraceNilStep := by
  intro K _ _ a M h
  exact key M h
end Bl.IdempotentTraceVanishing
