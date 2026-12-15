-- Prove2me | solution 1 for XYSort.band_sampling
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T21:04:33.619987+00:00
-- url     : https://prove2.me/submissions/ef8aa08e-6981-4a16-ab2b-3032819ea5bf

import Definitions.hex_5b.hex_2d.Def_XYRecords
import Definitions.hex_77.hex_ad.Def_XYSample
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Theorems.hex_ea.hex_52.Thm_XYSort_sample
import Theorems.hex_ba.hex_fd.Thm_XYSort_heavy_scale
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
## Sampling rank bands in X + Y sorting, Claim 6.3

A fixed-size sample is encoded by the zero coordinates of a uniformly
chosen labeling conditioned on its number of zeros. The probability bound
is simultaneous over all admissible integer sums and all record lists.
This allows both to be chosen after seeing the sample.

The proof uses the matching sample estimate and the heavy scale theorem.
-/

namespace XYSort.BandSampling
open Finset Filter

/-! ### Sample and growth parameters -/

def ell (n : ℕ) := Nat.clog 2 (2*n)

def Lpar (n : ℕ) := (ell n)^2

theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

def sampleDenom (n : ℕ) := Lpar n ^ 4

def sampleLength (n : ℕ) := (n^2+1)/sampleDenom n

def scales (n : ℕ) := Nat.clog 2 (sampleLength n)

theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

noncomputable def samples (n d : ℕ) [NeZero d] :=
  univ.filter fun x : Cell n → Fin d => sampleSize x = (n^2+1)/d

/-! ### An exponential form of the matching sample estimate -/

theorem sample_exp_bound {d m F k N b u : ℕ} (hd : 2 ≤ d)
    (hsamp : (2*d^2)^m * b ≤ F * 2^k * (2*d^2 - 1)^m * (N+1) * u) :
    (b : ℝ) ≤ (F : ℝ) * (N+1) * Real.exp ((k:ℝ)*Real.log 2 - m/(2*(d:ℝ)^2)) * u := by
  have hh : 1 ≤ 2*d^2 := by
    have : 0 < d := by omega
    exact Nat.succ_le_of_lt (by positivity)
  let a : ℝ := 2*(d:ℝ)^2
  have ha : 1 ≤ a := by unfold a; exact_mod_cast hh
  have hp : 0 < a := by linarith
  have hw : (a-1)^m ≤ Real.exp (-(m:ℝ) / a) * a^m := by
    rw [show -(m:ℝ) / a = (m:ℝ) * (-1/a) by ring, Real.exp_nat_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    calc
      _ = (-1/a + 1) * a := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp.le
  have cast := (Nat.cast_le (α := ℝ)).mpr hsamp
  push_cast [Nat.cast_sub hh] at cast
  change a^m * (b:ℝ) ≤ (F:ℝ) * 2^k * (a-1)^m * (N+1) * u at cast
  apply (mul_le_mul_iff_of_pos_left (pow_pos hp m)).mp
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2), ← neg_div]
  calc
    _ ≤ _ := cast
    _ ≤ (F:ℝ) * 2^k * (Real.exp (-(m:ℝ) / a) * a^m) * (N+1) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)) (by positivity)
    _ = _ := by unfold a; ring

/-! ### Counting scale tables by the row and column sums of directed scales -/

section
variable {n d : ℕ}

def scaleTable (A B : Fin n → ℤ) (p q : Cell n) : ℕ :=
  Nat.log 2 (val A B p - val A B q).natAbs

private def shiftScale (A B : Fin n → ℤ) (p q : Cell n) : ℕ :=
  Nat.log 2 (val A B p - val A B q).toNat

private def decodeScale (f : Cell n → Cell n → ℕ) (p q : Cell n) := f p q + f q p

private theorem decode_shiftScale (A B : Fin n → ℤ) :
    decodeScale (shiftScale A B) = scaleTable A B := by
  funext p q
  unfold decodeScale scaleTable shiftScale
  rcases le_total (val A B p) (val A B q) with h|h
  · rw [show (val A B p - val A B q).toNat = 0 by omega,
      show (val A B q - val A B p).toNat = (val A B p - val A B q).natAbs by omega]
    simp
  · rw [show (val A B q - val A B p).toNat = 0 by omega,
      show (val A B p - val A B q).toNat = (val A B p - val A B q).natAbs by omega]
    simp

private def marg (r : Cell n → ℕ) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => ∑ j, r (i,j), fun j => ∑ i, r (i,j))

private theorem marg_sum (r : Cell n → ℕ) (A B : Fin n → ℤ) :
    ∑ p, val A B p * (r p : ℤ) =
      (∑ i, A i * ((marg r).1 i : ℤ)) + ∑ j, B j * ((marg r).2 j : ℤ) := by
  simp only [marg, Fintype.sum_prod_type, val, add_mul, sum_add_distrib, Nat.cast_sum, mul_sum]
  rw [sum_comm (f := fun i j => B j * (r (i,j) : ℤ))]

private def lhsCounts (f : Cell n → Cell n → ℕ) (p : Cell n) := ∑ q, f p q

private def rhsCounts (f : Cell n → Cell n → ℕ) (q : Cell n) := ∑ p, f p q

private theorem scale_sum (f : Cell n → Cell n → ℕ) (A B : Fin n → ℤ) :
    (∑ p, ∑ q, (val A B p - val A B q) * (f p q : ℤ)) =
      (∑ p, val A B p * (lhsCounts f p : ℤ)) -
      (∑ q, val A B q * (rhsCounts f q : ℤ)) := by
  simp only [lhsCounts, rhsCounts, sub_mul, sum_sub_distrib, Nat.cast_sum, mul_sum]
  rw [sum_comm (f := fun p q => val A B q * (f p q : ℤ))]

private theorem scale_inj (A B C D : Fin n → ℤ)
    (h₁ : marg (lhsCounts (shiftScale A B)) = marg (lhsCounts (shiftScale C D)))
    (h₂ : marg (rhsCounts (shiftScale A B)) = marg (rhsCounts (shiftScale C D))) :
    shiftScale A B = shiftScale C D := by
  let f := shiftScale A B
  let g := shiftScale C D
  have eq (X Y : Fin n → ℤ) :
      ∑ p, ∑ q, (val X Y p - val X Y q) * ((f p q : ℤ) - g p q) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [scale_sum,scale_sum,marg_sum,marg_sum,marg_sum,marg_sum]
    unfold f g
    rw [h₁,h₂,sub_self]
  let L (p q : Cell n) :=
    ((val A B p - val A B q) - (val C D p - val C D q)) * ((f p q : ℤ) - g p q)
  have sum0 : ∑ p, ∑ q, L p q = 0 := by
    simp only [L,sub_mul,sum_sub_distrib] at eq ⊢
    rw [eq,eq,sub_zero]
  have strict (p q : Cell n) (h : f p q ≠ g p q) : 0 < L p q := by
    rcases lt_or_gt_of_ne h with h'|h'
    · have hd : val A B p - val A B q < val C D p - val C D q := by
        by_contra! e
        exact h'.not_ge (Nat.log_mono_right (Int.toNat_le_toNat e))
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hd) (sub_neg.mpr (by exact_mod_cast h'))
    · have hd : val C D p - val C D q < val A B p - val A B q := by
        by_contra! e
        exact h'.not_ge (Nat.log_mono_right (Int.toNat_le_toNat e))
      exact mul_pos (sub_pos.mpr hd) (sub_pos.mpr (by exact_mod_cast h'))
  have nn (p q : Cell n) : 0 ≤ L p q := by
    by_cases h : f p q = g p q
    · simp [L,h]
    · exact (strict p q h).le
  funext p q
  by_contra h
  have lo := single_le_sum (s := univ) (f := fun p => ∑ q, L p q)
    (fun i _ => sum_nonneg (fun j _ => nn i j)) (mem_univ p)
  exact (strict p q h).not_ge ((single_le_sum (fun j _ => nn p j) (mem_univ q)).trans
    (lo.trans_eq sum0))

private noncomputable def dirTables (n d : ℕ) : Finset (Cell n → Cell n → ℕ) := by
  classical
  exact (univ.image fun f : Cell n → Cell n → Fin (d+1) => fun p q => (f p q).val).filter
    (fun f => ∃ A B : Fin n → ℤ, f = shiftScale A B)

noncomputable def scaleTables (n d : ℕ) : Finset (Cell n → Cell n → ℕ) := by
  classical
  exact (dirTables n d).image decodeScale

theorem scaleTable_mem (A B : Fin n → ℤ)
    (h : ∀ p q, (val A B p - val A B q).natAbs < 2^d) :
    scaleTable A B ∈ scaleTables n d := by
  classical
  unfold scaleTables
  refine mem_image.mpr ⟨shiftScale A B,?_,decode_shiftScale A B⟩
  have hd (p q : Cell n) : shiftScale A B p q < d + 1 := by
    unfold shiftScale
    by_cases hz : (val A B p - val A B q).toNat = 0
    · simp [hz]
    apply Nat.lt_succ_of_le
    apply Nat.le_of_lt
    apply Nat.log_lt_of_lt_pow hz
    have := h p q
    omega
  unfold dirTables
  exact mem_filter.mpr ⟨mem_image.mpr
    ⟨fun p q => ⟨shiftScale A B p q, hd p q⟩,mem_univ _,rfl⟩,A,B,rfl⟩

private theorem small_marg (r : Cell n → ℕ) (h : ∀ p, r p ≤ n^2*d) (a : Fin n → Cell n) :
    ∑ i, r (a i) < n^3*d+1 := by
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _ : Fin n, n^2*d := sum_le_sum fun i _ => h _
    _ = n^3*d := by simp; ring

private abbrev PairCode (n d : ℕ) :=
  (Fin n → Fin (n^3*d+1)) × (Fin n → Fin (n^3*d+1))

private def margCode (r : Cell n → ℕ) (h : ∀ p, r p ≤ n^2*d) : PairCode n d :=
  (fun i => ⟨(marg r).1 i, small_marg r h (fun j => (i,j))⟩,
   fun j => ⟨(marg r).2 j, small_marg r h (fun i => (i,j))⟩)

private theorem margCode_eq {r s : Cell n → ℕ} {hr : ∀ p, r p ≤ n^2*d}
    {hs : ∀ p, s p ≤ n^2*d} (e : margCode r hr = margCode s hs) : marg r = marg s :=
  Prod.ext (funext fun i => congrArg Fin.val (congrFun (congrArg Prod.fst e) i))
    (funext fun j => congrArg Fin.val (congrFun (congrArg Prod.snd e) j))

theorem scaleTables_card (n d : ℕ) :
    (scaleTables n d).card ≤ (n^3*d+1)^(4*n) := by
  classical
  have bd (f : dirTables n d) (p q : Cell n) : f.val p q ≤ d := by
    have hf := f.property
    unfold dirTables at hf
    obtain ⟨g,_,hg⟩ := mem_image.mp (mem_filter.mp hf).1
    rw [← hg]
    exact Nat.le_of_lt_succ (g p q).isLt
  have sb (r : Cell n → ℕ) (h : ∀ p, r p ≤ d) : ∑ p, r p ≤ n^2*d := by
    calc
      _ ≤ ∑ _ : Cell n, d := sum_le_sum fun i _ => h _
      _ = n^2*d := by simp [Cell,Fintype.card_prod,pow_two]
  let encode : dirTables n d → PairCode n d × PairCode n d := fun f =>
    (margCode (lhsCounts f.val) (fun p => sb _ (bd f p)),
     margCode (rhsCounts f.val) (fun q => sb _ (fun p => bd f p q)))
  have inj : Function.Injective encode := by
    intro f g e
    have h₁ : marg (lhsCounts f.val) = marg (lhsCounts g.val) :=
      margCode_eq (hr := fun p => sb _ (bd f p)) (hs := fun p => sb _ (bd g p)) (congrArg Prod.fst e)
    have h₂ : marg (rhsCounts f.val) = marg (rhsCounts g.val) :=
      margCode_eq (hr := fun q => sb _ (fun p => bd f p q)) (hs := fun q => sb _ (fun p => bd g p q)) (congrArg Prod.snd e)
    have hf := f.property
    have hg := g.property
    unfold dirTables at hf hg
    obtain ⟨A,B,he⟩ := (mem_filter.mp hf).2
    obtain ⟨C,D,he'⟩ := (mem_filter.mp hg).2
    apply Subtype.ext
    rw [he,he'] at h₁ h₂ ⊢
    exact scale_inj A B C D h₁ h₂
  unfold scaleTables
  apply card_image_le.trans
  rw [show 4*n = n+n+(n+n) by ring]
  simpa [PairCode,Fintype.card_prod,Fintype.card_fun,pow_add] using
    Fintype.card_le_of_injective encode inj

end

/-! ### Scale retention on matchings and bounds on the number of retained scales -/

section
variable {n L : ℕ}

/-- A matching as used in the sampling lemma defines an involution fixing
every unmatched cell. Its active set has two vertices for each edge. -/
theorem matching_involution (M : Finset (Cell n × Cell n)) (hm : IsMatching M) :
    ∃ f : Cell n → Cell n, Function.Involutive f ∧ (active f).card = 2*M.card ∧
      ∀ x ∈ active f, (x,f x) ∈ M ∨ (f x,x) ∈ M := by
  classical
  let R (x y : Cell n) := (x,y) ∈ M ∨ (y,x) ∈ M
  have symm {x y} (h : R x y) : R y x := h.symm
  have ne {x y} (h : R x y) : x ≠ y := by
    rcases h with h|h
    · exact hm.1 _ h
    · exact (hm.1 _ h).symm
  have unique {x y z} (hxy : R x y) (hxz : R x z) : y = z := by
    rcases hxy with h|h <;> rcases hxz with k|k
    · exact congrArg Prod.snd (show (x,y) = (x,z) from
        by_contra fun e => (hm.2 _ h _ k e).1 rfl)
    · have e : (x,y) = (z,x) := by_contra fun e => (hm.2 _ h _ k e).2.1 rfl
      exact ((hm.1 _ h) ((congrArg Prod.snd e).symm)).elim
    · have e : (y,x) = (x,z) := by_contra fun e => (hm.2 _ h _ k e).2.2.1 rfl
      exact ((hm.1 _ h) (congrArg Prod.fst e)).elim
    · exact congrArg Prod.fst (show (y,x) = (z,x) from
        by_contra fun e => (hm.2 _ h _ k e).2.2.2 rfl)
  let f (x : Cell n) := if h : ∃ y, R x y then h.choose else x
  have maps {x y} (h : R x y) : f x = y := by
    have ht : ∃ z, R x z := ⟨y,h⟩
    rw [show f x = ht.choose from dif_pos ht]
    exact unique ht.choose_spec h
  have partner (x) (hx : f x ≠ x) : R x (f x) := by
    by_cases h : ∃ y, R x y
    · rw [show f x = h.choose from dif_pos h]
      exact h.choose_spec
    · exact (hx (dif_neg h)).elim
  have invol : Function.Involutive f := by
    intro x
    by_cases hx : f x = x
    · rw [hx,hx]
    exact maps (symm (partner _ hx))
  refine ⟨f,invol,?_,fun x hx => partner x (mem_filter.mp hx).2⟩
  have left : Set.InjOn Prod.fst (M : Set (Cell n × Cell n)) := by
    intro e he d hd hed
    exact by_contra fun h => (hm.2 _ he _ hd h).1 hed
  have right : Set.InjOn Prod.snd (M : Set (Cell n × Cell n)) := by
    intro e he d hd hed
    exact by_contra fun h => (hm.2 _ he _ hd h).2.2.2 hed
  have dis : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨d,hd,eq⟩ := mem_image.mp hy
    by_cases h : e = d
    · subst d
      exact hm.1 _ he eq.symm
    exact (hm.2 _ he _ hd h).2.1 eq.symm
  have activeEq : active f = M.image Prod.fst ∪ M.image Prod.snd := by
    ext x
    constructor
    · intro hx
      rcases partner x (mem_filter.mp hx).2 with h|h
      · exact mem_union_left _ (mem_image_of_mem Prod.fst h)
      · exact mem_union_right _ (mem_image_of_mem Prod.snd h)
    · intro hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hx
        exact (maps (Or.inl h : R x y)).trans_ne (ne (Or.inl h : R x y)).symm
      · obtain ⟨⟨y,x⟩,h,rfl⟩ := mem_image.mp hx
        exact (maps (Or.inr h : R x y)).trans_ne (ne (Or.inr h : R x y)).symm
  rw [activeEq,card_union_of_disjoint dis,card_image_of_injOn left,card_image_of_injOn right,
    two_mul]

theorem scaleTable_symm (A B : Fin n → ℤ) (p q : Cell n) :
    scaleTable A B p q = scaleTable A B q p := by
  unfold scaleTable
  congr 1
  omega

/-- A sufficiently large matching whose scales were recorded at both
endpoints must have a retained scale at one of them. -/
theorem matched_scale (hn : 0 < n) (hL : 16 * Nat.clog 2 n < L)
    (A B : Fin n → ℤ) (hinj : Function.Injective (val A B))
    (M : Finset (Cell n × Cell n)) (hm : IsMatching M)
    (hsize : n^2 ≤ L^9 * (2*M.card)) (records : Cell n → List ℕ)
    (hrec : ∀ e ∈ M, scaleTable A B e.1 e.2 ∈ records e.1 ∧
                      scaleTable A B e.1 e.2 ∈ records e.2) :
    ∃ e ∈ M, kept records (L^10) e.1 (scaleTable A B e.1 e.2) ∨
             kept records (L^10) e.2 (scaleTable A B e.1 e.2) := by
  obtain ⟨f,hf,hcard,hpair⟩ := matching_involution M hm
  have hv : ∀ x ∈ active f, val A B x ≠ val A B (f x) :=
    fun x hx h => (mem_filter.mp hx).2 (hinj h).symm
  have hr (x) (hx : x ∈ active f) : color A B f x ∈ records x := by
    change scaleTable A B x (f x) ∈ records x
    rcases hpair _ hx with h|h
    · exact (hrec _ h).1
    rw [scaleTable_symm]
    exact (hrec _ h).2
  obtain ⟨x,hx,keep⟩ := heavy_scale hn hL A B f hf hv (by rwa [hcard]) records hr
  change kept records (L^10) x (scaleTable A B x (f x)) at keep
  rcases hpair _ hx with h|h
  · exact ⟨_,h,Or.inl keep⟩
  rw [scaleTable_symm] at keep
  exact ⟨_,h,Or.inr keep⟩

/-- Scales surviving the frequency threshold on one line. Repetitions count
toward the threshold, but there is just one output per retained scale. -/
def lineScales (records : Fin n → List ℕ) (r : ℕ) : Finset ℕ :=
  (univ.biUnion fun i => (records i).toFinset).filter
    fun s => n ≤ 4 * r^2 * (∑ i, (records i).count s)

def rowScales (records : Cell n → List ℕ) (r : ℕ) (i : Fin n) : Finset ℕ :=
  lineScales (fun j => records (i,j)) r

def columnScales (records : Cell n → List ℕ) (r : ℕ) (j : Fin n) : Finset ℕ :=
  lineScales (fun i => records (i,j)) r

theorem mem_lineScales (hn : 0 < n) (records : Fin n → List ℕ) (r s : ℕ) :
    s ∈ lineScales records r ↔ n ≤ 4 * r^2 * (∑ i, (records i).count s) := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  by_contra hnone
  have hz : ∑ i, (records i).count s = 0 := by
    refine sum_eq_zero fun i hi => List.count_eq_zero_of_not_mem (fun hs => ?_)
    exact hnone (mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr hs⟩)
  rw [hz,mul_zero] at h
  exact hn.not_ge h

theorem kept_iff_scales (hn : 0 < n) (records : Cell n → List ℕ)
    (r : ℕ) (e : Cell n) (s : ℕ) :
    kept records r e s ↔ s ∈ rowScales records r e.1 ∨ s ∈ columnScales records r e.2 := by
  rw [rowScales,columnScales,mem_lineScales hn,mem_lineScales hn]
  rfl

private theorem sum_counts_le (S : Finset ℕ) (l : List ℕ) :
    ∑ s ∈ S, l.count s ≤ l.length := by
  rw [← l.sum_toFinset_count_eq_length]
  calc
    _ = ∑ s ∈ S.filter (· ∈ l.toFinset), l.count s := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi h
      exact List.count_eq_zero_of_not_mem (fun hm =>
        h (mem_filter.mpr ⟨hi,List.mem_toFinset.mpr hm⟩))
    _ ≤ _ := sum_le_sum_of_subset (fun _ hi => (mem_filter.mp hi).2)

theorem lineScales_card (hn : 0 < n) (records : Fin n → List ℕ)
    (r : ℕ) {D : ℕ} (hlen : ∀ i, (records i).length ≤ D) :
    (lineScales records r).card ≤ 4 * r^2 * D := by
  let S := lineScales records r
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n * S.card = ∑ _s ∈ S, n := by simp [Nat.mul_comm]
    _ ≤ ∑ s ∈ S, 4 * r^2 * (∑ i, (records i).count s) :=
      sum_le_sum (fun s hs => (mem_lineScales hn records r s).mp hs)
    _ = 4 * r^2 * ∑ i, ∑ s ∈ S, (records i).count s := by rw [← mul_sum,sum_comm]
    _ ≤ 4 * r^2 * ∑ _i : Fin n, D := Nat.mul_le_mul_left _
      (sum_le_sum fun i _ => (sum_counts_le S (records i)).trans (hlen i))
    _ = n * (4 * r^2 * D) := by simp; ring

/-- Three possible scales for each of at most six times L² neighbours
produce at most 72 L²² distinct retained scales on any row or column. -/
theorem scale_lists_card (hn : 0 < n) (records : Cell n → List ℕ)
    (hlen : ∀ e, (records e).length ≤ 18*L^2) (i : Fin n) :
    (rowScales records (L^10) i).card ≤ 72*L^22 ∧
    (columnScales records (L^10) i).card ≤ 72*L^22 := by
  rw [show 72*L^22 = 4 * (L^10)^2 * (18*L^2) by ring]
  exact ⟨lineScales_card hn (fun j => records (i,j)) _ (fun _ => hlen _),
         lineScales_card hn (fun j => records (j,i)) _ (fun _ => hlen _)⟩

end

/-! ### Finding a matching among cells separated by the required rank distances -/

private theorem band_gap {x y s t : ℕ} (ht : 0 < t) (lt : x < y)
    (same : x/t = y/t) (modEq : x%s = y%s) : x+s ≤ y ∧ y ≤ x+t := by
  constructor
  · have h := Nat.mod_add_div x s
    have k := Nat.mod_add_div y s
    have hdiv : x/s < y/s := by
      by_contra! hle
      have := Nat.mul_le_mul_left s hle
      omega
    have step := Nat.mul_le_mul_left s (show x/s+1 ≤ y/s from hdiv)
    rw [Nat.mul_succ] at step
    omega
  · have h := Nat.mod_add_div x t
    rw [same] at h
    have k := Nat.mod_add_div y t
    have := Nat.mod_lt y ht
    omega

/-- If more than L⁵ positions per band remain on average, two entries share a
band number and a residue modulo L⁵. Their difference is in the required range. -/
private theorem band_pair {V : Type} {N L : ℕ} (a : V → ℕ)
    (ha : Function.Injective a) (bound : ∀ x, a x < N) (S : Finset V) (hL : 0 < L)
    (hs : (N/L^6+1)*L^5 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ a x + L^5 ≤ a y ∧ a y ≤ a x + L^6 := by
  let B := range (N/L^6+1) ×ˢ range (L^5)
  let f (x : V) := (a x / L^6, a x % L^5)
  have small : B.card < S.card := by simpa only [B,card_product,card_range] using hs
  have maps : Set.MapsTo f S B := by
    intro x _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (bound x).le)),mem_range.mpr (Nat.mod_lt _ (pow_pos hL _))⟩
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small maps
  obtain ⟨same,rem⟩ := Prod.mk.inj eq
  rcases lt_or_gt_of_ne (ha.ne ne) with h|h
  · exact ⟨x,hx,y,hy,ne,band_gap (pow_pos hL _) h same rem⟩
  · exact ⟨y,hy,x,hx,ne.symm,band_gap (pow_pos hL _) h same.symm rem.symm⟩

/-- The deterministic matching used in Claim 6.3. Each step removes two
vertices, and the remaining set is still large enough for the next step. -/
theorem band_matching {V : Type} [Fintype V] [DecidableEq V] {N L m : ℕ}
    (a : V → ℕ) (ha : Function.Injective a) (bound : ∀ x, a x < N) (S : Finset V)
    (hL : 0 < L) (hs : 2*m + (N/L^6+1)*L^5 < S.card) :
    ∃ M : Finset (V × V), IsMatching M ∧ M.card = m ∧
      ∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ S ∧ a p.1 + L^5 ≤ a p.2 ∧ a p.2 ≤ a p.1 + L^6 := by
  induction m generalizing S with
  | zero => exact ⟨∅,by simp [IsMatching],rfl,by simp⟩
  | succ m ih =>
    obtain ⟨x,hx,y,hy,ne,lo,up⟩ := band_pair a ha bound S hL (by omega)
    have hy' : y ∈ S.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
    obtain ⟨M,matched,card,good⟩ := ih ((S.erase x).erase y) (by
      rw [card_erase_of_mem hy',card_erase_of_mem hx]
      omega)
    have fresh (p : V × V) (hp : p ∈ M) :
        x ≠ p.1 ∧ x ≠ p.2 ∧ y ≠ p.1 ∧ y ≠ p.2 := by
      obtain ⟨hp1,hp2,_⟩ := good p hp
      simp only [mem_erase] at hp1 hp2
      exact ⟨hp1.2.1.symm,hp2.2.1.symm,hp1.1.symm,hp2.1.symm⟩
    have new : (x,y) ∉ M := fun h => (fresh _ h).1 rfl
    refine ⟨insert (x,y) M,⟨?_,?_⟩,by rw [card_insert_of_notMem new,card],?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact ne
      · exact matched.1 p hp
    · intro p hp q hq hn
      rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
      · exact (hn rfl).elim
      · exact fresh q hq
      · obtain ⟨b,c,d,e⟩ := fresh p hp
        exact ⟨b.symm,d.symm,c.symm,e.symm⟩
      · exact matched.2 p hp q hq hn
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact ⟨hx,hy,lo,up⟩
      · obtain ⟨hp1,hp2,h⟩ := good p hp
        simp only [mem_erase] at hp1 hp2
        exact ⟨hp1.2.2,hp2.2.2,h⟩

/-! ### All possible sets of missed cells for a fixed input ranking -/

section
variable {n L : ℕ}

def band (a : Cell n → ℕ) (L : ℕ) (x y : Cell n) : Prop :=
  (a x + L^5 ≤ a y ∧ a y ≤ a x + L^6) ∨ (a y + L^5 ≤ a x ∧ a x ≤ a y + L^6)

noncomputable def missedCells (a : Cell n → ℕ) (L : ℕ)
    (f : Cell n → Cell n → ℕ) (test : Cell n → ℕ → Prop) := by
  classical
  exact univ.filter fun x => ¬ ∃ y, band a L x y ∧ test x (f x y)

theorem missed_iff {a : Cell n → ℕ} {f : Cell n → Cell n → ℕ} {test : Cell n → ℕ → Prop}
    {x : Cell n} : x ∈ missedCells a L f test ↔ ¬ ∃ y, band a L x y ∧ test x (f x y) := by
  classical
  simp [missedCells]

abbrev ScaleListCode (n L : ℕ) := Fin n → Fin (72*L^22) → Fin (n^2+2)

abbrev ScaleCode (n L : ℕ) := ScaleListCode n L × ScaleListCode n L

def scaleTest (c : ScaleCode n L) (p : Cell n) (s : ℕ) : Prop :=
  (∃ j, (c.1 p.1 j).val = s) ∨ ∃ j, (c.2 p.2 j).val = s

theorem list_code (S : Fin n → Finset ℕ) (size : ∀ i, (S i).card ≤ 72*L^22) :
    ∃ C : ScaleListCode n L, ∀ i s, s ≤ n^2 → ((∃ j, (C i j).val = s) ↔ s ∈ S i) := by
  classical
  let v := fun i (j : Fin (72*L^22)) =>
    if hj : j.val < (S i).card then ((S i).equivFin.symm ⟨j,hj⟩).val else n^2+1
  refine ⟨fun i j => ⟨min (v i j) (n^2+1),by omega⟩,?_⟩
  intro i s hs
  constructor
  · rintro ⟨j,h⟩
    change min (v i j) (n^2+1) = s at h
    have e : v i j = s := by omega
    unfold v at e
    split at e
    · rw [← e]
      exact Subtype.property _
    · omega
  · intro h
    let k := (S i).equivFin ⟨s,h⟩
    let j : Fin (72*L^22) := ⟨k.val,k.isLt.trans_le (size i)⟩
    refine ⟨j,?_⟩
    have eq : v i j = s := by
      unfold v
      rw [dif_pos (show j.val < (S i).card from k.isLt)]
      exact congrArg Subtype.val ((S i).equivFin.symm_apply_apply ⟨s,h⟩)
    change min (v i j) (n^2+1) = s
    omega

noncomputable def bandFamily (a : Cell n → ℕ) (L : ℕ) : Finset (Finset (Cell n)) := by
  classical
  exact (scaleTables n (n^2) ×ˢ (univ : Finset (ScaleCode n L))).image
    fun c => missedCells a L c.1 (scaleTest c.2)

theorem bandFamily_bound (a : Cell n → ℕ) (hn : 2 ≤ n) (hl : 0 < L) :
    (bandFamily a L).card ≤ n^(500*n*L^22) := by
  classical
  have h₁ : n^3*n^2 + 1 ≤ n^6 := by
    rw [← pow_add]
    have hp : 0 < n^(3+2) := by positivity
    rw [show (6:ℕ) = 3+2+1 by decide,pow_succ n (3+2)]
    nlinarith
  have h₂ : n^2+2 ≤ n^3 := by
    rw [pow_succ]; nlinarith [Nat.pow_le_pow_left hn 2]
  unfold bandFamily
  apply card_image_le.trans
  rw [card_product,card_univ]
  have c : Fintype.card (ScaleCode n L) = (n^2+2)^(144*n*L^22) := by
    simp only [ScaleCode,ScaleListCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      ← pow_mul,← pow_add]
    congr 1
    ring
  rw [c]
  calc
    _ ≤ (n^6)^(4*n) * (n^3)^(144*n*L^22) :=
      Nat.mul_le_mul ((scaleTables_card _ _).trans (Nat.pow_le_pow_left h₁ _))
        (Nat.pow_le_pow_left h₂ _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      have := Nat.le_mul_of_pos_right n (show 0 < L^22 by positivity)
      nlinarith

theorem bandFamily_mem (a : Cell n → ℕ) (A B : Fin n → ℤ)
    (bits : ∀ p q, (val A B p - val A B q).natAbs < 2^(n^2))
    (R C : Fin n → Finset ℕ) (size : ∀ i, (R i).card ≤ 72*L^22 ∧ (C i).card ≤ 72*L^22)
    (test : Cell n → ℕ → Prop) (eq : ∀ x s, test x s ↔ s ∈ R x.1 ∨ s ∈ C x.2) :
    missedCells a L (scaleTable A B) test ∈ bandFamily a L := by
  classical
  obtain ⟨r,hr⟩ := list_code R (fun i => (size i).1)
  obtain ⟨c,hc⟩ := list_code C (fun i => (size i).2)
  refine mem_image.mpr ⟨(scaleTable A B,(r,c)),mem_product.mpr
    ⟨scaleTable_mem A B bits,mem_univ _⟩,?_⟩
  have e (x y : Cell n) : scaleTest (r,c) x (scaleTable A B x y) ↔
      test x (scaleTable A B x y) := by
    have small : scaleTable A B x y ≤ n^2 :=
      (Nat.log_mono_right (bits x y).le).trans (Nat.log_pow (by decide : 1 < 2) _).le
    exact (or_congr (hr _ _ small) (hc _ _ small)).trans (eq _ _).symm
  ext x
  simp only [missed_iff,e]

end

/-! ### One sample guarantee for all integer and record lists -/

section
variable {n d L : ℕ} [NeZero d]

def orderedBand (a : Cell n → ℕ) (L : ℕ) (S : Finset (Cell n)) (p : Cell n × Cell n) :=
  p.1 ∈ S ∧ p.2 ∈ S ∧ a p.1 + L^5 ≤ a p.2 ∧ a p.2 ≤ a p.1 + L^6

/-- Fix one matching per possible set of missed cells *before* looking at the
sample. The resulting guarantee is simultaneous over the whole family. -/
theorem band_sample (a : Cell n → ℕ) (ha : Function.Injective a) (rangeA : ∀ x, a x < n^2)
    (hl : 0 < L) (hd : 2 ≤ d) (m k : ℕ) :
    let Ω := samples n d
    0 < Ω.card ∧ ∃ B ⊆ Ω,
      (B.card:ℝ) / Ω.card ≤ ((bandFamily a L).card:ℝ) * ((n:ℝ)^2+1) *
        Real.exp ((k:ℝ)*Real.log 2 - m/(2*(d:ℝ)^2)) ∧
      ∀ x ∈ Ω, x ∉ B → ∀ S ∈ bandFamily a L,
      2*m + (n^2/L^6+1)*L^5 < S.card →
        ∃ M, IsMatching M ∧ k ≤ M.card ∧ ∀ p ∈ M,
          orderedBand a L S p ∧ x p.1 = 0 ∧ x p.2 = 0 := by
  classical
  intro Ω
  let G := (bandFamily a L).filter fun S => 2*m + (n^2/L^6+1)*L^5 < S.card
  have wit (S) (hs : S ∈ G) := band_matching (m := m) a ha rangeA S hl (mem_filter.mp hs).2
  choose! pick hp using wit
  let C := G.image pick
  have hC : ∀ M ∈ C, IsMatching M ∧ M.card = m := by
    intro M hM
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hM
    exact ⟨(hp S hs).1,(hp S hs).2.1⟩
  have hc : C.card ≤ (bandFamily a L).card := card_image_le.trans (card_filter_le _ _)
  have pop : Fintype.card (Cell n) = n^2 := by simp [Cell,Fintype.card_prod,sq]
  have sam := sample hd m k C hC
  rw [pop] at sam
  obtain ⟨hpos,hbound⟩ := sam
  let B := failures d ((n^2+1)/d) k C
  have h' : (2*d^2)^m * B.card ≤ (bandFamily a L).card * 2^k *
      (2*d^2 - 1)^m * (n^2+1) * Ω.card := hbound.trans (by gcongr; exact Subset.rfl)
  have bnd := sample_exp_bound hd h'
  rw [Nat.cast_pow (α := ℝ) n 2] at bnd
  refine ⟨hpos,B,fun x h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩,
    (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr bnd,?_⟩
  intro x hx good S hs hlarge
  have hg : S ∈ G := mem_filter.mpr ⟨hs,hlarge⟩
  have hM := (hp S hg).1
  have many : k ≤ retained (pick S) x := by
    by_contra! ht
    apply good
    simp only [B,failures,mem_filter,mem_univ,true_and]
    exact ⟨(mem_filter.mp hx).2,pick S,mem_image_of_mem _ hg,ht⟩
  let R := (pick S).filter fun p => x p.1 = 0 ∧ x p.2 = 0
  have sub : R ⊆ pick S := filter_subset _ _
  exact ⟨R,⟨fun p h => hM.1 p (sub h),fun p h q h' => hM.2 p (sub h) q (sub h')⟩,
    many,fun p h => ⟨(hp S hg).2.2 _ (sub h),(mem_filter.mp h).2⟩⟩

/-- The matching on the sample forces a recorded scale to be retained
at one of its endpoints. The table and lists can both depend on x. -/
theorem band_coverage {a : Cell n → ℕ} {x : Cell n → Fin d} (hn : 0 < n)
    (hl : 16*Nat.clog 2 n < L) (m k : ℕ) (hk : n^2 ≤ L^9 * (2*k))
    (ok : ∀ S ∈ bandFamily a L, 2*m + (n^2/L^6+1)*L^5 < S.card →
      ∃ M, IsMatching M ∧ k ≤ M.card ∧ ∀ p ∈ M, orderedBand a L S p ∧ x p.1 = 0 ∧ x p.2 = 0)
    (A B : Fin n → ℤ) (hi : Function.Injective (val A B))
    (bits : ∀ p q, (val A B p - val A B q).natAbs < 2^(n^2))
    (R : Cell n → List ℕ) (hlen : ∀ e, (R e).length ≤ 18*L^2)
    (hrec : ∀ p q, x p = 0 → x q = 0 → band a L p q → scaleTable A B p q ∈ R p) :
    (missedCells a L (scaleTable A B) (kept R (L^10))).card ≤ 2*m + (n^2/L^6+1)*L^5 := by
  classical
  by_contra! hlarge
  have mem := bandFamily_mem a A B bits _ _ (scale_lists_card hn R hlen)
    _ (kept_iff_scales hn R (L^10))
  obtain ⟨M,hm,many,valid⟩ := ok _ mem hlarge
  have size : n^2 ≤ L^9 * (2*M.card) :=
    hk.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ many))
  have pair (p) (hp : p ∈ M) : band a L p.1 p.2 ∧ band a L p.2 p.1 :=
    ⟨Or.inl (valid p hp).1.2.2,Or.inr (valid p hp).1.2.2⟩
  have recs (p) (hp : p ∈ M) :
      scaleTable A B p.1 p.2 ∈ R p.1 ∧ scaleTable A B p.1 p.2 ∈ R p.2 := by
    obtain ⟨_,h1,h2⟩ := valid p hp
    refine ⟨hrec _ _ h1 h2 (pair p hp).1,?_⟩
    rw [scaleTable_symm]
    exact hrec _ _ h2 h1 (pair p hp).2
  obtain ⟨p,hp,keep⟩ := matched_scale hn hl A B hi M hm size R recs
  rcases keep with kept₁|kept₂
  · exact missed_iff.mp (valid p hp).1.1 ⟨_,(pair p hp).1,kept₁⟩
  · rw [scaleTable_symm] at kept₂
    exact missed_iff.mp (valid p hp).1.2.1 ⟨_,(pair p hp).2,kept₂⟩

end

/-! ### Choosing the matching size and estimating the probability of failure -/

def bandK (n : ℕ) := n^2 / (Lpar n)^9 + 1

def bandM (n : ℕ) := 4 * bandK n * (sampleDenom n)^2

def bandLimit (n : ℕ) := 2 * bandM n + (n^2 / (Lpar n)^6 + 1) * (Lpar n)^5

/-- The matching threshold and the unmatched remainder together cost
at most 20 n²/L entries. The retained matching exceeds the threshold
needed for the contradiction with the sparse matching bound. -/
theorem band_budget :
    ∀ᶠ n : ℕ in atTop, bandLimit n ≤ 20*n^2/Lpar n ∧
      n^2 ≤ (Lpar n)^9 * (2 * bandK n) ∧ 16 * Nat.clog 2 n < Lpar n := by
  filter_upwards [eventually_ge_atTop (2^17),eventually_polylog 1 18 (by decide)]
    with n hn small
  have np : 0 < n := by omega
  have he : 17 ≤ ell n := by
    rw [← Nat.clog_pow 2 17 (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have hp : 0 < ell n := by omega
  have hl : 0 < Lpar n := by unfold Lpar; positivity
  have h9 : (Lpar n)^9 ≤ n^2 := by
    rw [Lpar,← pow_mul]
    rw [one_mul] at small
    exact small.trans (by nlinarith)
  have h6 := (Nat.pow_le_pow_right hl (show 6 ≤ 9 by decide)).trans h9
  refine ⟨?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hl).mpr
    have p := Nat.div_mul_le_self (n^2) ((Lpar n)^9)
    have q := Nat.div_mul_le_self (n^2) ((Lpar n)^6)
    calc
      _ = 8*((n^2 / (Lpar n)^9)*(Lpar n)^9 + (Lpar n)^9) +
          (n^2 / (Lpar n)^6)*(Lpar n)^6 + (Lpar n)^6 := by
        unfold bandLimit bandM bandK sampleDenom
        ring
      _ ≤ _ := by omega
  · have h : n^2 < bandK n * (Lpar n)^9 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    rw [mul_comm] at h
    exact h.le.trans (Nat.mul_le_mul_left _ (by omega))
  · have hc : Nat.clog 2 n ≤ ell n := Nat.clog_mono_right 2 (by omega)
    unfold Lpar
    nlinarith

theorem bandK_lower :
    ∀ᶠ n : ℕ in atTop, 520*n*(Lpar n)^22*ell n ≤ bandK n := by
  filter_upwards [eventually_polylog 520 63 (by decide),eventually_ge_atTop 2] with n h hn
  have he := (parameter_bounds hn).1
  have hp : 0 < ell n := by omega
  apply le_trans _ (Nat.le_succ _)
  apply (Nat.le_div_iff_mul_le (by unfold Lpar; positivity)).mpr
  calc
    _ = n * (520 * (ell n)^63) := by unfold Lpar; ring
    _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ h

/-- Union bound for the possible graphs in Claim 6.3. -/
theorem band_probability :
    ∀ᶠ n : ℕ in atTop, ∀ F : ℕ, F ≤ n^(500*n*(Lpar n)^22) →
      (F : ℝ) * ((n:ℝ)^2+1) * Real.exp ((bandK n:ℝ) * Real.log 2 -
        (bandM n:ℝ)/(2*(sampleDenom n:ℝ)^2)) ≤ 1/(n:ℝ)^9 := by
  filter_upwards [bandK_lower,eventually_ge_atTop 2] with n large hn
  intro F hF
  let a := 500*n*(Lpar n)^22
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  obtain ⟨he,hd,_,hlog⟩ := parameter_bounds hn
  have dp : 0 < sampleDenom n := by omega
  have ep : 0 < ell n := by omega
  have extra : a + 12 ≤ 520*n*(Lpar n)^22 := by
    have one : 0 < n * (Lpar n)^22 := by unfold Lpar; positivity
    unfold a
    rw [mul_assoc,mul_assoc 520]
    omega
  have cap : ((a+12:ℕ):ℝ) * ell n ≤ (bandK n:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (ell n) extra).trans large
  have cost : ((a+12:ℕ):ℝ) * Real.log n ≤ (bandK n:ℝ) :=
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans cap
  have ratio : (bandM n:ℝ)/(2*(sampleDenom n:ℝ)^2) = 2*bandK n := by
    unfold bandM
    push_cast
    field_simp
    ring
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have tail : Real.exp ((bandK n:ℝ)*Real.log 2 -
      (bandM n:ℝ)/(2*(sampleDenom n:ℝ)^2)) ≤ ((n:ℝ)^(a+12))⁻¹ := by
    rw [ratio,← Real.exp_log (pow_pos hp (a+12)),Real.log_pow,← Real.exp_neg,
      Real.exp_le_exp]
    linarith only [cost,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (bandK n)) h2]
  have count : (F:ℝ) * ((n:ℝ)^2+1) ≤ (n:ℝ)^(a+3) := by
    rw [pow_add]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast hF
    · nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (n:ℝ))]
  apply (mul_le_mul count tail (by positivity) (by positivity)).trans
  rw [show a+12 = a+3+9 by omega,pow_add _ (a+3)]
  exact le_of_eq (by field_simp)

end XYSort.BandSampling

open XYSort.BandSampling
open XYSort Finset Filter

theorem solution :
    ∀ᶠ n : ℕ in atTop,
      let L := (Nat.clog 2 (2*n))^2
      let d := L^4
      ∃ _inst : NeZero d, ∀ a : Cell n → ℕ, Function.Injective a → (∀ p, a p < n^2) →
        let Ω := univ.filter fun x : Cell n → Fin d => sampleSize x = (n^2+1)/d
        let inBand := fun p q : Cell n =>
          (a p + L^5 ≤ a q ∧ a q ≤ a p + L^6) ∨ (a q + L^5 ≤ a p ∧ a p ≤ a q + L^6)
        0 < Ω.card ∧
        ∃ bad ⊆ Ω, (bad.card : ℝ) / Ω.card ≤ 1 / (n:ℝ)^9 ∧
          ∀ x ∈ Ω, x ∉ bad → ∀ A B : Fin n → ℤ, Function.Injective (val A B) →
          (∀ p q, (val A B p - val A B q).natAbs < 2^(n^2)) →
          let scale := fun p q => Nat.log 2 (val A B p - val A B q).natAbs
          ∀ R : Cell n → List ℕ, (∀ p, (R p).length ≤ 18*L^2) →
          (∀ p q, x p = 0 → x q = 0 → inBand p q → scale p q ∈ R p) →
          ∃ missed : Finset (Cell n), missed.card ≤ 20*n^2/L ∧
            ∀ p ∉ missed, ∃ q, inBand p q ∧ kept R (L^10) p (scale p q) := by
  filter_upwards [band_budget,band_probability,eventually_ge_atTop 2] with n budget prob hn
  intro L d
  have hd : 2 ≤ d := (parameter_bounds hn).2.1
  let inst : NeZero d := ⟨by omega⟩
  refine ⟨inst,?_⟩
  intro a ha bound Ω inBand
  obtain ⟨limit,hk,hl⟩ := budget
  have lp : 0 < Lpar n := Nat.zero_le _ |>.trans_lt hl
  obtain ⟨pos,bad,sub,fail,ok⟩ := band_sample a ha bound lp hd (bandM n) (bandK n)
  refine ⟨pos,bad,sub,fail.trans (prob _ (bandFamily_bound a hn lp)),?_⟩
  intro x hx outside A B hi bits scale R len recs
  have size := (band_coverage (by omega) hl (bandM n) (bandK n) hk
    (ok x hx outside) A B hi bits R len recs).trans limit
  refine ⟨_,size,?_⟩
  intro p hp
  exact of_not_not (fun h => hp (missed_iff.mpr h))
