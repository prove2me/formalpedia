-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.CoreD.exists_q
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:21:39.653737+00:00
-- url     : https://prove2.me/submissions/6414c028-f058-48ad-bd44-1f47b3f4460c

import Mathlib.LinearAlgebra.Charpoly.Basic
import Theorems.hex_7e.hex_b8.Thm_PositivityTheory_Rg_Sw_LC_CoreD_pow_kill

set_option autoImplicit false

private theorem polynomial_projector {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V)
    (hkill : ∀ (k : ℕ) (v : V), (T ^ (k + 1)) v = 0 → T v = 0) :
    ∃ q : Polynomial K, q.eval 0 = 1 ∧ ∀ v, T (Polynomial.aeval T q v) = 0 := by
  classical
  obtain ⟨q, hq, hqn⟩ :=
    T.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd T.charpoly_monic.ne_zero 0
  have hq0 : q.eval 0 ≠ 0 := by
    intro he
    apply hqn
    exact (Polynomial.dvd_iff_isRoot).mpr he
  let k : ℕ := T.charpoly.rootMultiplicity 0
  have hfac : T ^ k * Polynomial.aeval T q = 0 := by
    have h := T.aeval_self_charpoly
    rw [hq] at h
    simpa only [map_mul, map_pow, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, map_zero, sub_zero] using h
  have hqkill (v : V) : T (Polynomial.aeval T q v) = 0 := by
    apply hkill k
    rw [pow_succ', Module.End.mul_apply]
    have hv : (T ^ k) (Polynomial.aeval T q v) = 0 := by
      simpa only [Module.End.mul_apply, LinearMap.zero_apply] using
        congrArg (fun f : Module.End K V => f v) hfac
    rw [hv, map_zero]
  refine ⟨Polynomial.C (q.eval 0)⁻¹ * q, ?_, ?_⟩
  · simp [hq0]
  · intro v
    rw [map_mul, Polynomial.aeval_C, Module.End.mul_apply]
    change T ((q.eval 0)⁻¹ • (Polynomial.aeval T q v)) = 0
    rw [map_smul, hqkill, smul_zero]

open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open PositivityTheory.Rg.Sw.LC.CoreD

theorem solution {m n : ℕ} {ε : Fin m → Bool}
    (hadj : ∀ (i j : Fin n) (s t : Sym m n),
      psi (symK ε i j s) t = psi s (symK ε j i t))
    (N : ℕ) :
    ∃ q : Polynomial ℂ, q.eval 0 = 1 ∧
      ∀ v, OmS ε N (Polynomial.aeval (OmS (n := n) ε N) q v) = 0 := by
  exact polynomial_projector (OmS ε N) (fun k v h => pow_kill hadj k v h)
