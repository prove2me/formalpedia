-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.uncorrelated_sum_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:51:10.150046+00:00
-- url     : https://prove2.me/submissions/24dbcac2-69b5-489e-99fa-4c63dbdfd227

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace PWaux
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide
lemma sum_shift {m : ℕ} {V : Type*} [AddCommMonoid V] (v : Bits m) (H : Bits m → V) :
    ∑ c, H (v + c) = ∑ z, H z :=
  Fintype.sum_equiv (Equiv.addLeft v) _ _ (fun _ => rfl)
lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide
lemma bits_add_self {m : ℕ} (v : Bits m) : v + v = 0 := by
  funext i; exact z2_add_self (v i)
theorem sym_surj {m : ℕ} (u : Bits m) (hu : u ≠ 0) (w : Bits m) :
    ∃ A : SymF2 m, A.1.mulVec u = w := by
  have : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨i, hi⟩ := this
  have hui : u i = 1 := by rcases zmod2_cases (u i) with h | h; exact absurd h hi; exact h
  set lam : ZMod 2 := ∑ b, w b * u b
  refine ⟨⟨Matrix.of fun a b => (if a = i then w b else 0) + (if b = i then w a else 0) +
      (if a = i ∧ b = i then lam else 0), ?_⟩, ?_⟩
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb] <;> ring
  · funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have e1 : ∑ b, (if a = i then w b else 0) * u b = if a = i then lam else 0 := by
      split_ifs <;> simp [lam]
    have e2 : ∑ b, (if b = i then w a else 0) * u b = w a := by
      simp [ite_mul, Finset.sum_ite_eq', hui]
    have e3 : ∑ b, (if a = i ∧ b = i then lam else 0) * u b = if a = i then lam else 0 := by
      by_cases ha : a = i <;> simp [ha, ite_mul, Finset.sum_ite_eq', hui]
    rw [e1, e2, e3]
    split_ifs
    · rw [add_comm lam (w a), add_assoc, z2_add_self, add_zero]
    · simp
def symShift {m : ℕ} (A₀ : SymF2 m) : SymF2 m ≃ SymF2 m where
  toFun A := ⟨A.1 + A₀.1, A.2.add A₀.2⟩
  invFun A := ⟨A.1 + A₀.1, A.2.add A₀.2⟩
  left_inv A := by
    apply Subtype.ext; simp only; rw [add_assoc]
    have : A₀.1 + A₀.1 = 0 := by ext a b; exact z2_add_self _
    rw [this, add_zero]
  right_inv A := by
    apply Subtype.ext; simp only; rw [add_assoc]
    have : A₀.1 + A₀.1 = 0 := by ext a b; exact z2_add_self _
    rw [this, add_zero]
theorem sym_avg {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (u : Bits m) (hu : u ≠ 0)
    (H : Bits m → V) (c : Bits m) :
    ∑ A : SymF2 m, H (A.1.mulVec u + c) =
      ((Fintype.card (SymF2 m) : ℂ) / 2 ^ m) • ∑ z, H z := by
  have hconst : ∀ c', ∑ A : SymF2 m, H (A.1.mulVec u + c') = ∑ A : SymF2 m, H (A.1.mulVec u + c) := by
    intro c'
    obtain ⟨A₀, hA₀⟩ := sym_surj u hu (c' + c)
    rw [← (symShift A₀).sum_comp]
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1
    simp only [symShift, Equiv.coe_fn_mk, Matrix.add_mulVec, hA₀]
    funext i; simp only [Pi.add_apply]
    rw [add_assoc]
    congr 1
    rw [add_comm (c' i) (c i), add_assoc, z2_add_self, add_zero]
  have htot : ∑ c' : Bits m, ∑ A : SymF2 m, H (A.1.mulVec u + c') =
      (Fintype.card (SymF2 m)) • ∑ z, H z := by
    rw [Finset.sum_comm]
    simp only [sum_shift, Finset.sum_const, Finset.card_univ]
  simp only [hconst, Finset.sum_const, Finset.card_univ] at htot
  have hcard : Fintype.card (Bits m) = 2 ^ m := by simp [Bits]
  rw [hcard] at htot
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at htot
  rw [div_eq_inv_mul, mul_smul, ← htot, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ h2, one_smul]
theorem pair_count {m : ℕ} (x x' : Bits m) (hx : x ≠ x') (u v : Bits m) :
    (Finset.univ.filter (fun p : SymF2 m × Bits m =>
      p.1.1.mulVec x + p.2 = u ∧ p.1.1.mulVec x' + p.2 = v)).card * 2 ^ m =
      Fintype.card (SymF2 m) := by
  have hd : x' + x ≠ 0 := by
    intro h; apply hx
    have : x' + x + x = x := by rw [h, zero_add]
    rw [add_assoc, bits_add_self, add_zero] at this; exact this.symm
  have hcount : ((Finset.univ.filter (fun p : SymF2 m × Bits m =>
      p.1.1.mulVec x + p.2 = u ∧ p.1.1.mulVec x' + p.2 = v)).card : ℂ) =
      ∑ A : SymF2 m, (if A.1.mulVec (x' + x) + 0 = u + v then (1 : ℂ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.sum_eq_single (u + A.1.mulVec x)]
    · have e1 : A.1.mulVec x + (u + A.1.mulVec x) = u := by
        rw [add_comm u, ← add_assoc, bits_add_self, zero_add]
      have e2 : (A.1.mulVec x' + (u + A.1.mulVec x) = v) ↔ (A.1.mulVec (x' + x) + 0 = u + v) := by
        rw [Matrix.mulVec_add, add_zero]
        constructor
        · intro h
          rw [← h]
          funext i; simp only [Pi.add_apply]
          have := z2_add_self (u i)
          have := z2_add_self ((A.1.mulVec x) i)
          ring_nf
          rw [show (2 : ZMod 2) = 0 from rfl]; ring
        · intro h
          have h' : A.1.mulVec x' + A.1.mulVec x + u = v := by
            rw [h, add_comm u v, add_assoc, bits_add_self, add_zero]
          rw [← h']; abel
      by_cases hc : A.1.mulVec (x' + x) + 0 = u + v
      · rw [if_pos hc, if_pos ⟨e1, e2.mpr hc⟩]; simp
      · rw [if_neg hc, if_neg (fun h => hc (e2.mp h.2))]; simp
    · intro c _ hc
      rw [if_neg]; · simp
      intro h
      apply hc
      have := h.1
      rw [← this, add_comm (A.1.mulVec x) c, add_assoc, bits_add_self, add_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have havg := sym_avg (V := ℂ) (x' + x) hd (fun z => if z = u + v then (1 : ℂ) else 0) 0
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), smul_eq_mul, mul_one] at havg
  rw [← hcount] at havg
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have : ((Finset.univ.filter (fun p : SymF2 m × Bits m =>
      p.1.1.mulVec x + p.2 = u ∧ p.1.1.mulVec x' + p.2 = v)).card : ℂ) * 2 ^ m =
      (Fintype.card (SymF2 m) : ℂ) := by
    rw [havg, div_mul_cancel₀ _ h2]
  exact_mod_cast this
end PWaux
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA.PVaux
open QuantumOnePCA369.PauliPCA
theorem uncorrelated_sum_variance {d : ℕ} {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) (F : ι → Ω → Matrix (Fin d) (Fin d) ℂ)
    (hunc : ∀ x y, x ≠ y →
      ∑ ω, p ω • (F x ω * F y ω) = (∑ ω, p ω • F x ω) * (∑ ω, p ω • F y ω)) :
    ∑ ω, p ω • ((∑ x, (F x ω - ∑ ω', p ω' • F x ω')) * (∑ y, (F y ω - ∑ ω', p ω' • F y ω')))
      = ∑ x, ∑ ω, p ω • ((F x ω - ∑ ω', p ω' • F x ω') * (F x ω - ∑ ω', p ω' • F x ω')) := by
  let m : ι → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ ω', p ω' • F x ω'
  have cov : ∀ x y, ∑ ω, p ω • ((F x ω - m x) * (F y ω - m y)) =
      ∑ ω, p ω • (F x ω * F y ω) - m x * m y := by
    intro x y
    have e : ∀ ω, p ω • ((F x ω - m x) * (F y ω - m y)) =
        p ω • (F x ω * F y ω) - (p ω • F x ω) * m y - m x * (p ω • F y ω)
          + p ω • (m x * m y) := by
      intro ω
      simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm]
      abel
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_smul, hp1, one_smul]
    abel
  have expand : ∀ ω, p ω • ((∑ x, (F x ω - m x)) * (∑ y, (F y ω - m y))) =
      ∑ x, ∑ y, p ω • ((F x ω - m x) * (F y ω - m y)) := by
    intro ω
    rw [Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.smul_sum]
  have main : ∑ ω, p ω • ((∑ x, (F x ω - m x)) * (∑ y, (F y ω - m y))) =
      ∑ x, ∑ ω, p ω • ((F x ω - m x) * (F x ω - m x)) := by
    simp only [expand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    · intro y _ hyx
      rw [cov x y, hunc x y (Ne.symm hyx), sub_self]
    · intro h; exact absurd (Finset.mem_univ x) h
  exact main
theorem affine_uncorrelated {m d : ℕ} (x x' : Bits m) (hx : x ≠ x')
    (f g : Bits m → Matrix (Fin d) (Fin d) ℂ) :
    (2 ^ m : ℂ) • ∑ q : SymF2 m × Bits m, f (q.1.1.mulVec x + q.2) * g (q.1.1.mulVec x' + q.2)
      = (Fintype.card (SymF2 m) : ℂ) • ((∑ u, f u) * (∑ v, g v)) := by
  classical
  let key : SymF2 m × Bits m → Bits m × Bits m :=
    fun q => (q.1.1.mulVec x + q.2, q.1.1.mulVec x' + q.2)
  have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (SymF2 m × Bits m))) (g := key)
    (f := fun q => f (q.1.1.mulVec x + q.2) * g (q.1.1.mulVec x' + q.2))
  rw [← hfib, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hin : ∀ q ∈ Finset.univ.filter (fun q => key q = (u, v)),
      f (q.1.1.mulVec x + q.2) * g (q.1.1.mulVec x' + q.2) = f u * g v := by
    intro q hq
    have h := (Finset.mem_filter.1 hq).2
    simp only [key, Prod.mk.injEq] at h
    rw [h.1, h.2]
  rw [Finset.sum_congr rfl hin, Finset.sum_const]
  have hfil : Finset.univ.filter (fun q => key q = (u, v)) =
      Finset.univ.filter (fun p : SymF2 m × Bits m =>
        p.1.1.mulVec x + p.2 = u ∧ p.1.1.mulVec x' + p.2 = v) := by
    refine Finset.filter_congr fun q _ => ?_
    simp only [key, Prod.mk.injEq]
  rw [hfil]
  have hc := PWaux.pair_count x x' hx u v
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  rw [mul_comm]
  exact_mod_cast hc
end QuantumOnePCA369.PauliPCA.PVaux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∀ {d : ℕ} {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (p : Ω → ℝ), ∑ ω, p ω = 1 → ∀ (F : ι → Ω → Matrix (Fin d) (Fin d) ℂ), (∀ x y, x ≠ y → ∑ ω, p ω • (F x ω * F y ω) = (∑ ω, p ω • F x ω) * (∑ ω, p ω • F y ω)) → ∑ ω, p ω • ((∑ x, (F x ω - ∑ ω', p ω' • F x ω')) * (∑ y, (F y ω - ∑ ω', p ω' • F y ω'))) = ∑ x, ∑ ω, p ω • ((F x ω - ∑ ω', p ω' • F x ω') * (F x ω - ∑ ω', p ω' • F x ω')) := by
  intro d ι Ω _ _ _ p hp1 F hunc
  exact QuantumOnePCA369.PauliPCA.PVaux.uncorrelated_sum_variance p hp1 F hunc
