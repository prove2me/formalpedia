-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.Brocard.oriented_local
-- status  : ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:23.973028+00:00
-- url     : https://prove2.me/submissions/4fad5ac5-89fa-4e79-8eee-db6ab86860e5

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Definitions.hex_06.hex_a2.Def_OAI_NumberTheory_Beal_Cyclic_Brocard_Defs
import Theorems.hex_97.hex_0c.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_jets
import Theorems.hex_7f.hex_c0.Thm_OAI_NumberTheory_Beal_Cyclic_Brocard_marked
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- inlined from OAI.NumberTheory.Beal.Jets.Valuation
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

variable {p : ℕ} {a b c : ℝ}

variable {K : Type*} [NormedField K] {x y : K}

theorem VBound.zero : VBound p (0 : K) a := by
  rw [VBound, norm_zero]
  positivity

theorem VExact.one : VExact p (1 : K) 0 := by simp [VExact]

theorem VExact.bound (hx : VExact p x a) : VBound p x a := le_of_eq hx

theorem VBound.neg (hx : VBound p x a) : VBound p (-x) a := by
  rwa [VBound, norm_neg]

theorem VExact.neg (hx : VExact p x a) : VExact p (-x) a := by
  rwa [VExact, norm_neg]

theorem VBound.add [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x + y) a :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem VBound.sub [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable [hp : Fact p.Prime]

private theorem p_one : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

private theorem p_pos : 0 < (p : ℝ) := zero_lt_one.trans p_one

theorem VBound.mono (hx : VBound p x a) (h : b ≤ a) : VBound p x b :=
  le_trans hx ((Real.rpow_le_rpow_left_iff p_one).2 (neg_le_neg h))

theorem VBound.add_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x + y) (min a b) :=
  (hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))

theorem VExact.bound_iff (hx : VExact p x a) : VBound p x b ↔ b ≤ a := by
  rw [VBound, hx, Real.rpow_le_rpow_left_iff p_one, neg_le_neg_iff]

theorem VExact.unique (hx : VExact p x a) (hx' : VExact p x b) : a = b :=
  le_antisymm (hx'.bound_iff.mp hx.bound) (hx.bound_iff.mp hx'.bound)

theorem VExact.ne (hx : VExact p x a) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos p_pos _

theorem VBound.mul (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (x * y) (a + b) := by
  rw [VBound, norm_mul, neg_add, Real.rpow_add p_pos]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

theorem VExact.mul (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x * y) (a + b) := by
  rw [VExact, norm_mul, neg_add, Real.rpow_add p_pos, hx, hy]

theorem VExact.inv (hx : VExact p x a) : VExact p x⁻¹ (-a) := by
  rw [VExact, norm_inv, hx, ← Real.rpow_neg p_pos.le]

theorem VBound.div (hx : VBound p x a) (hy : VExact p y b) :
    VBound p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem VExact.cancel_left (hx : VExact p x a) (h : VBound p (x * y) (a + b)) :
    VBound p y b := by
  simpa only [mul_div_cancel_left₀ _ hx.ne, add_sub_cancel_left] using h.div hx

theorem VExact.pow (hx : VExact p x a) (n : ℕ) : VExact p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem VExact.of_log (hx : x ≠ 0) : VExact p x (-log ‖x‖ / log p) := by
  rw [VExact, Real.rpow_def_of_pos p_pos, neg_div, neg_neg, mul_div_cancel₀ _
    (Real.log_pos p_one).ne', Real.exp_log (norm_pos_iff.mpr hx)]

theorem VExact.exists (hx : x ≠ 0) : ∃ a, VExact p x a :=
  ⟨_, VExact.of_log hx⟩

theorem VExact.of_pow {n : ℕ} (hx : VExact p (x^n) a) (hn : n ≠ 0) :
    VExact p x (a/n) := by
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (x:=x)
    (fun h => hx.ne (by rw [h, zero_pow hn]))
  rw [hx.unique (hb.pow n), mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  exact hb

theorem VBound.coe {x : PadicAlgCl p} (h : VBound p x a) :
    VBound p (x : ℂ_[p]) a := by simpa [VBound] using h

theorem VExact.coe {x : PadicAlgCl p} (h : VExact p x a) :
    VExact p (x : ℂ_[p]) a := by simpa [VExact] using h

theorem VExact.padic {x : ℚ_[p]} (hx : x ≠ 0) :
    VExact p (algebraMap ℚ_[p] (PadicAlgCl p) x) x.valuation := by
  rw [VExact, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hx,
    ← Int.cast_neg, Real.rpow_intCast]

theorem VExact.natCast {n : ℕ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValNat p n) := by
  simpa only [map_natCast, Padic.valuation_natCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.self : VExact p (p : PadicAlgCl p) 1 := by
  simpa only [padicValNat.self hp.out.one_lt, Nat.cast_one] using
    VExact.natCast (p:=p) hp.out.ne_zero

theorem VExact.prime {q : ℕ} (hq : Nat.Prime q) :
    VExact p (q : PadicAlgCl p) (if p = q then 1 else 0) := by
  split
  next h => subst q; exact VExact.self
  next h =>
    have hv : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr h)
    simpa only [hv, Nat.cast_zero] using VExact.natCast (p:=p) hq.ne_zero

end OAI.NumberTheory.Beal

-- inlined from OAI.NumberTheory.Beal.Jets.Algebra
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b c d e f : ℝ}

/-! ## Fixed jet, linear proxy for the derivative -/

theorem VBound.congr {K : Type*} [Norm K] {x y : K} {p : ℕ}
    (hx : VBound p x a) (h : y = x) : VBound p y a := h.symm ▸ hx

namespace Jet

/-- Value and linear proxy for its jet at a given precision. -/
structure Proxy (j : Jet p) (x : PadicAlgCl p) (dx : ℂ_[p]) (a : ℝ) : Prop where
  val : VBound p x a
  err : VBound p (j.D x - dx) a

theorem D_zero (j : Jet p) : j.D 0 = 0 := by
  simpa using j.add 0 0

theorem D_one (j : Jet p) : VBound p (j.D 1) 0 := by
  simpa [VBound, PadicComplex.coe_eq] using j.mul 1 1

theorem add_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y a) :
    VBound p (j.D (x + y) - j.D x - j.D y) a :=
  (j.add x y).trans (max_le hx hy)

theorem mul_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (j.D (x * y) - x * j.D y - y * j.D x) (a + b) := by
  have h := j.mul x y
  rw [← norm_mul] at h
  exact h.trans (hx.mul hy)

theorem proxy (j : Jet p) (hx : VBound p x a) : j.Proxy x (j.D x) a :=
  ⟨hx, by rw [sub_self]; exact VBound.zero⟩

namespace Proxy

variable {j : Jet p} {dx dy : ℂ_[p]}

theorem one : j.Proxy 1 0 0 :=
  ⟨VExact.one.bound, by rw [sub_zero]; exact j.D_one⟩

theorem add (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x+y) (dx+dy) a := by
  refine ⟨hx.val.add hy.val, ?_⟩
  apply (((j.add_err hx.val hy.val).add hx.err).add hy.err).congr
  ring

theorem neg (hx : j.Proxy x dx a) : j.Proxy (-x) (-dx) a := by
  refine ⟨hx.val.neg, ?_⟩
  have h := j.add_err hx.val.neg hx.val
  rw [neg_add_cancel, D_zero] at h
  apply ((h.add hx.err).neg).congr
  ring

theorem mul (hx : j.Proxy x dx a) (hy : j.Proxy y dy b) :
    j.Proxy (x*y) (x*dy+y*dx) (a+b) := by
  refine ⟨hx.val.mul hy.val, ?_⟩
  apply (((j.mul_err hx.val hy.val).add (hx.val.coe.mul hy.err)).add
    (hx.err.mul hy.val.coe)).congr
  ring

theorem der_iff (hx : j.Proxy x dx a) (h : b ≤ a) :
    VBound p (j.D x) b ↔ VBound p dx b := by
  constructor
  · intro hD
    simpa using hD.sub (hx.err.mono h)
  · intro hd
    simpa using (hx.err.mono h).add hd

theorem pow (hx : j.Proxy x dx a) (n : ℕ) :
    j.Proxy (x^n) (n * (x : ℂ_[p])^(n-1) * dx) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, Nat.cast_succ, add_mul _ _ a, one_mul a, Nat.add_sub_cancel]
    convert ih.mul hx using 1
    simp only [PadicComplex.coe_eq, map_pow]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem inv (hx : j.Proxy x dx a) (he : VExact p x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[p])⁻¹^2 * dx) (-a) := by
  have hv := he.inv.bound
  refine ⟨hv, ?_⟩
  have h := hx.mul (j.proxy hv)
  rw [mul_inv_cancel₀ he.ne, add_neg_cancel] at h
  apply he.coe.cancel_left
  rw [add_neg_cancel]
  apply ((h.der_iff le_rfl).mp j.D_one).congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := he.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

end Proxy

end Jet

/-! ## Rules for uniform bounds -/

theorem JExact.bound (hx : JExact x a d) : JBound x a d :=
  ⟨hx.val.bound, hx.der⟩

theorem JBound.exact (hx : JBound x a d) (h : VExact p x b) : JExact x b d :=
  ⟨h, hx.der⟩

theorem JBound.mono (hx : JBound x a d) (h : b ≤ a) (h' : e ≤ d) : JBound x b e :=
  ⟨hx.val.mono h, fun j => (hx.der j).mono h'⟩

theorem JExact.mono (hx : JExact x a d) (h : e ≤ d) : JExact x a e :=
  ⟨hx.val, fun j => (hx.der j).mono h⟩

theorem JBound.der_val (hx : JBound x a d) : VBound p x d := by
  let j : Jet p := {
    D := fun x => (x : ℂ_[p])
    add := by
      intro x y
      simp only [PadicComplex.coe_eq, map_add, add_sub_cancel_left, sub_self, norm_zero]
      positivity
    mul := by
      intro x y
      simp only [PadicComplex.coe_eq, map_mul, sub_self, zero_sub, norm_neg, norm_mul,
        norm_algebraMap']
      exact (mul_comm ..).le
  }
  simpa [VBound, j] using hx.der j

theorem JExact.le (hx : JExact x a d) : d ≤ a :=
  hx.val.bound_iff.mp hx.bound.der_val

theorem JBound.zero : JBound (0 : PadicAlgCl p) a d :=
  ⟨VBound.zero, fun j => by rw [j.D_zero]; exact VBound.zero⟩

theorem JExact.one : JExact (1 : PadicAlgCl p) 0 0 :=
  ⟨VExact.one, Jet.D_one⟩

theorem JBound.add (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x+y) a d := by
  refine ⟨hx.val.add hy.val, fun j => ?_⟩
  have h := (j.proxy hx.der_val).add (j.proxy hy.der_val)
  exact (h.der_iff le_rfl).mpr ((hx.der j).add (hy.der j))

theorem JBound.neg (hx : JBound x a d) : JBound (-x) a d :=
  ⟨hx.val.neg, fun j =>
    ((j.proxy hx.der_val).neg.der_iff le_rfl).mpr (hx.der j).neg⟩

theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d :=
  hx.bound.neg.exact hx.val.neg

theorem JBound.sub (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x-y) a d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem JBound.mul (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x*y) (a+b) (min (a+e) (b+d)) := by
  refine ⟨hx.val.mul hy.val, fun j => ?_⟩
  have h := (j.proxy hx.val).mul (j.proxy hy.der_val)
  exact (h.der_iff (min_le_left ..)).mpr
    ((hx.val.coe.mul (hy.der j)).add_min (hy.val.coe.mul (hx.der j)))

theorem JExact.mul (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x*y) (a+b) (min (a+e) (b+d)) :=
  (hx.bound.mul hy.bound).exact (hx.val.mul hy.val)

theorem JExact.inv (hx : JExact x a d) : JExact x⁻¹ (-a) (d - 2*a) := by
  refine ⟨hx.val.inv, fun j => ?_⟩
  rw [((j.proxy hx.val.bound).inv hx.val).der_iff (by linarith [hx.le])]
  exact (((hx.val.coe.inv.pow 2).neg.bound).mul (hx.der j)).mono (by push_cast; linarith)

theorem JBound.mul_loss (hx : JBound x a (a-d)) (hy : JBound y b (b-d)) :
    JBound (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JExact.div (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem JExact.mul_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono (le_min (by linarith) (by linarith))

theorem JExact.pow_loss (hx : JExact x a (a-d)) (n : ℕ) :
    JExact (x^n) (n*a) (n*a-d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one.mono (by linarith [hx.le])
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul_loss hx

theorem JExact.of_pow {n : ℕ} (hx : JExact (x^n) a (a-d))
    (hn : VExact p (n : PadicAlgCl p) b) : JExact x (a/n) (a/n-d-b) := by
  have hn0 : n ≠ 0 := by exact_mod_cast hn.ne
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have he := hx.val.of_pow hn0
  refine ⟨he, fun j => ?_⟩
  have hf := hn.coe.mul (he.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast] at hf
  apply hf.cancel_left
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, mul_div_cancel₀ _ hnR]
  have hproxy := (j.proxy he.bound).pow n
  rw [mul_div_cancel₀ _ hnR] at hproxy
  exact ((hproxy.der_iff hx.le).mp (hx.der j)).mono (by linarith)

end OAI.NumberTheory.Beal

-- inlined from OAI.NumberTheory.Beal.Jets.Cast
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

theorem JBound.natCast (n : ℕ) : JBound (n : PadicAlgCl p) 0 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add JExact.one.bound

theorem JBound.intCast (n : ℤ) : JBound (n : PadicAlgCl p) 0 0 := by
  cases n with
  | ofNat n => simpa using (natCast (p:=p) n)
  | negSucc n => simpa using (natCast (p:=p) (n+1)).neg

theorem JExact.self : JExact (p : PadicAlgCl p) 1 (1-1) := by
  rw [sub_self]
  exact (JBound.natCast p).exact VExact.self

theorem JExact.natCast {n : ℕ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValNat p n) (padicValNat p n - 1 : ℝ) := by
  refine ⟨VExact.natCast hn, ?_⟩
  generalize hm : padicValNat p n = m
  obtain ⟨k,hk⟩ : p^m ∣ n := hm ▸ pow_padicValNat_dvd
  rw [hk, Nat.cast_mul, Nat.cast_pow]
  have h := (self (p:=p)).pow_loss m
  have h' := h.bound.mul_loss ((JBound.natCast k).mono le_rfl (by norm_num))
  rw [mul_one, add_zero] at h'
  exact h'.der

theorem JExact.intCast {n : ℤ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValInt p n) (padicValInt p n - 1 : ℝ) := by
  cases n with
  | ofNat n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n) (by simpa using hn))
  | negSucc n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n+1) (by omega)).neg

end OAI.NumberTheory.Beal

-- inlined from OAI.NumberTheory.Beal.Cyclic.PrimeSum
/-! Convenience lemmas for prime sums and valuations. -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Function

namespace HasPrimeSum

variable {f g : Nat.Primes → ℝ} {x y : ℝ}

end HasPrimeSum

variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}

lemma _root_.OAI.NumberTheory.Beal.VExact.padVal (h : VExact p x c) : padVal x = c := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [Cyclic.padVal, h, log_rpow (by linarith), neg_mul, neg_neg,
      mul_div_cancel_right₀ _ (log_pos hp').ne']

end OAI.NumberTheory.Beal.Cyclic

-- inlined from OAI.NumberTheory.Beal.Cyclic.DegreeSix
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

inductive ShortWeight : ℕ → ℝ → Prop where
  | four : ShortWeight 4 0.22362
  | five : ShortWeight 5 0.25609
  | seven : ShortWeight 7 0.28297
  | eleven : ShortWeight 11 0.29906

inductive LongWeight : ℕ → ℝ → Prop where
  | four : LongWeight 4 0.08986
  | five : LongWeight 5 0.11453
  | seven : LongWeight 7 0.13496
  | eleven : LongWeight 11 0.14718

structure DegreeSix : Prop where
  bound {A J C a b : ℕ} {i j : ℝ} :
    PrimitiveSum A J C → ShortWeight a i → LongWeight b j →
    Full a A → Full b J → Full 3 C →
    i * log A + j * log J ≤ max (logHt A J C / 3) 10 + 2.333

end OAI.NumberTheory.Beal.Cyclic

-- inlined from OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Shape Real

namespace DegreeSix

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

/-! ## Constants -/

def w (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0

lemma two (p : Nat.Primes) : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (w p) :=
  VExact.prime Nat.prime_two

/-! ## Active primes -/

variable {s : Bool} {m M : ℝ}

/-! ## Inactive primes -/

/-! ## Local calculations -/

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

lemma int_exact (p : Nat.Primes) (hx : X.natAbs = A) (ha : 0 < A) :
    JExact (X : PadicAlgCl p.val) (A.factorization p.val) ((A.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property, ← hx]
  exact JExact.intCast (by omega)

/-! ## Archimedean estimate -/

/-! ## Envelope -/

end DegreeSix

open DegreeSix

end OAI.NumberTheory.Beal.Cyclic

-- inlined from HeightBridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace OAI.NumberTheory.Beal.Cyclic.Brocard
open Shape DegreeSix Real

variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}

lemma unitRoot (hX : X.natAbs = A) (ha : 0 < A) (hx : x^2 = X)
    (pa : A.factorization p.val = 0) (p2 : p.val ≠ 2) : JExact x 0 0 := by
  have hh := int_exact p hX ha
  rw [pa, Nat.cast_zero] at hh
  have hu : JExact (x^2) 0 (0-0) := by
    rw [hx, sub_zero]
    exact (JBound.intCast X).exact hh.val
  simpa [w, p2] using hu.of_pow (two p)

end OAI.NumberTheory.Beal.Cyclic.Brocard

section
open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.DegreeSix OAI.NumberTheory.Beal.Cyclic.Brocard Real
variable {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ} {A J : ℕ}
set_option maxHeartbeats 800000 in
theorem solution (h : PrimitiveSum A J 1)
    (h2 : 1 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3)
    (hX : X.natAbs = A) (hY : Y.natAbs = J)
    (hd : Y-X = (1:ℕ)) (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p 4 ((y+x)/(y-x)) (contribution A J p) ∧ hex.padMin (y+x) (y-x) = 0 := by
  obtain ⟨hr, ht, near, far⟩ := jets (p:=p) h hX hY hd hx hy
  refine ⟨?_, by rw [padMin,hr.padVal,ht.padVal,min_self,mul_zero]⟩
  have hp3 : p.val = 3 → 5 ≤ A.factorization p.val + J.factorization p.val := by
    intro hp; rwa [hp]
  unfold contribution
  by_cases pa : p.val ∣ A
  · have pj : ¬p.val ∣ J := fun hj =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hj)
    rw [Nat.factorization_eq_zero_of_not_dvd pj] at hp3 ⊢
    rw [show gain p false 0 = 0 from rfl, add_zero]
    exact marked true (p.property.factorization_pos_of_dvd h.a_pos.ne' pa)
      (by simpa using hp3) near
  have pa' := Nat.factorization_eq_zero_of_not_dvd pa
  rw [pa'] at hp3 ⊢
  rw [show gain p true 0 = 0 from rfl, zero_add]
  by_cases pj : p.val ∣ J
  · exact marked false (p.property.factorization_pos_of_dvd h.b_pos.ne' pj)
      (by simpa using hp3) far
  have pj' := Nat.factorization_eq_zero_of_not_dvd pj
  have p3 : p.val ≠ 3 := by rw [pj'] at hp3; omega
  have p2 : p.val ≠ 2 := by
    intro pe; rw [pe] at pa' pj'; omega
  have hu := (unitRoot hX h.a_pos hx pa' p2).bound
  have hv := (unitRoot hY h.b_pos hy pj' p2).bound
  have hz : JExact ((y+x)/(y-x)) 0 (0-0) := by
    simpa using ((hv.add hu).exact hr).div ((hv.sub hu).exact ht)
  rw [pj', show gain p false 0 = 0 from rfl]
  exact Local.inactive hz le_rfl (by norm_num [vd,wild,n,p3])

end
