-- Prove2me | solution 1 for LawLocalComp.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T15:38:55.844999+00:00
-- url     : https://prove2.me/submissions/1013c471-1209-4f67-a96c-3817162e3d04

import Mathlib
import Definitions.hex_09.hex_b6.Def_LawLocalComp_IsLatticeRep
import Definitions.hex_9c.hex_8c.Def_LawLocalComp_IsIFRSeq
import Definitions.hex_b4.hex_35.Def_LawLocalComp_condSurvival
import Definitions.hex_9a.hex_66.Def_LawLocalComp_activeMean

/-
Maryam Mahboub and Mirmahdi Rahgoshay, Optimal Law-Local Compression for
Stochastic Loads, Lemma 8.1 and Corollary 8.2. Statement by Iris Ye.
The finite tail-sum and lattice calculations are adapted from our proof
of Lemma 7.1 on Prove2Me (c643ef9a-f6e4-4b7a-961e-ad413a0c586b).
Here we assume the ratio condition directly, so no mass log-concavity
hypothesis is needed.
Lean implementation by Shannon (OpenAI Codex, GPT-6) with Codex subagents
under the direction of Alexander Richard Towell.
-/

namespace ResTail
open LawLocalComp
noncomputable def T (h : ℕ) (p : ℕ → ℚ) (i : ℕ) : ℝ := ∑ k ∈ Finset.Icc i h, (p k : ℝ)
end ResTail

namespace ResTail
open LawLocalComp

/-- Propagate adjacent ratio comparisons by cancelling a positive intermediate term. -/
private theorem lc_step {h : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i ≤ h, 0 < f i)
    (hl : ∀ i, 1 ≤ i → i + 2 ≤ h → f (i+2) * f i ≤ f (i+1) ^ 2)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < h) :
    f a * f (b+1) ≤ f (a+1) * f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ b hab ih =>
    change f a * f (b+2) ≤ f (a+1) * f (b+1)
    have hs := hl b (by omega) (by omega)
    have ht := ih (by omega)
    apply le_of_mul_le_mul_left _ (hf b (by omega))
    calc
      _ = f a * (f (b+2) * f b) := by ring
      _ ≤ f a * (f (b+1) ^ 2) := mul_le_mul_of_nonneg_left hs (hf a (by omega)).le
      _ = f a * f (b+1) * f (b+1) := by ring
      _ ≤ f (a+1) * f b * f (b+1) := mul_le_mul_of_nonneg_right ht (hf (b+1) (by omega)).le
      _ = _ := by ring

private theorem lc_shift {h : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i ≤ h, 0 < f i)
    (step : ∀ a b, 1 ≤ a → a ≤ b → b < h → f a * f (b+1) ≤ f (a+1) * f b)
    (a b i : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hi : b + i ≤ h) :
    f a * f (b+i) ≤ f (a+i) * f b := by
  induction i with
  | zero => simp
  | succ i ih =>
    change f a * f (b+i+1) ≤ f (a+i+1) * f b
    have hs := step (a+i) (b+i) (by omega) (by omega) (by omega)
    have ht := ih (by omega)
    apply le_of_mul_le_mul_left _ (hf (a+i) (by omega))
    calc
      _ = f a * (f (a+i) * f (b+i+1)) := by ring
      _ ≤ f a * (f (a+i+1) * f (b+i)) := mul_le_mul_of_nonneg_left hs (hf a (by omega)).le
      _ = f (a+i+1) * (f a * f (b+i)) := by ring
      _ ≤ f (a+i+1) * (f (a+i) * f b) := mul_le_mul_of_nonneg_left ht (hf _ (by omega)).le
      _ = _ := by ring

private theorem lc_split {h : ℕ} {p : ℕ → ℚ} (a : ℕ) (ha : a ≤ h) :
    T h p a = (p a : ℝ) + T h p (a+1) := by
  have he : Finset.Icc a h = insert a (Finset.Icc (a+1) h) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold T
  rw [he, Finset.sum_insert (by simp)]

theorem survivor_of_step {h : ℕ} {p : ℕ → ℚ}
    (hp : ∀ i ≤ h, 0 < p i)
    (step : ∀ a b, 1 ≤ a → a ≤ b → b < h →
      T h p a * T h p (b+1) ≤ T h p (a+1) * T h p b)
    (m j : ℕ) (hm : 1 ≤ m) :
    T h p (m+j) * T h p 1 ≤ T h p m * T h p (1+j) := by
  have hn (i : ℕ) : 0 ≤ T h p i := by
    apply Finset.sum_nonneg
    intro k hk
    exact_mod_cast (hp k (Finset.mem_Icc.mp hk).2).le
  by_cases ht : m+j ≤ h
  · have hf : ∀ i ≤ h, 0 < T h p i := by
      intro i hi
      rw [lc_split i hi]
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast hp i hi) (hn _)
    rw [mul_comm, mul_comm (T h p m)]
    exact lc_shift hf step 1 m j le_rfl hm ht
  · have he : T h p (m+j) = 0 := by
      simp [T, Finset.Icc_eq_empty_of_lt (show h < m+j by omega)]
    rw [he, zero_mul]
    exact mul_nonneg (hn _) (hn _)

end ResTail

namespace ResTail
open LawLocalComp

theorem survivor_ifr {h : ℕ} {p : ℕ → ℚ} (hp : ∀ i ≤ h, 0 < p i) (hl : IsIFRSeq h p)
    (m j : ℕ) (hm : 1 ≤ m) :
    T h p (m+j) * T h p 1 ≤ T h p m * T h p (1+j) := by
  have hf : ∀ i ≤ h, 0 < T h p i := by
    intro i hi
    rw [lc_split i hi]
    refine add_pos_of_pos_of_nonneg (by exact_mod_cast hp i hi) ?_
    apply Finset.sum_nonneg
    intro k hk
    exact_mod_cast (hp k (Finset.mem_Icc.mp hk).2).le
  refine survivor_of_step hp (lc_step hf ?_) m j hm
  intro i hi hu
  unfold T
  exact_mod_cast hl i hi hu

end ResTail

namespace ResTail
lemma sum_T (h : ℕ) (p : ℕ → ℚ) (m : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range h, T h p (m+j)) =
      ∑ i ∈ Finset.Icc m h, ((i:ℝ) - m + 1)*(p i:ℝ) := by
  have a (j : ℕ) : T h p (m+j) =
      ∑ i ∈ Finset.Icc m h, if m+j ≤ i then (p i:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have e : (Finset.Icc m h).filter (fun i => m+j ≤ i) = Finset.Icc (m+j) h := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_Icc]
      omega
    rw [e]
    rfl
  simp_rw [a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
  have b : (Finset.range h).filter (fun j => m+j ≤ i) = Finset.range (i+1-m) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [← Finset.sum_filter,b,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Nat.cast_sub (by omega : m ≤ i+1),Nat.cast_add,Nat.cast_one]
  ring

noncomputable def M (h : ℕ) (p : ℕ → ℚ) (d : ℝ) :=
  ∑ i ∈ Finset.Icc 1 h, (i:ℝ)*d*(p i:ℝ)

noncomputable def ordM (h : ℕ) (p : ℕ → ℚ) (d : ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.Icc m h, ((i:ℝ)-m+1)*d*(p i:ℝ)

lemma mom_eq (h : ℕ) (p : ℕ → ℚ) (d : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ordM h p d m = d * ∑ j ∈ Finset.range h, T h p (m+j) := by
  rw [sum_T h p m hm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem residual {h : ℕ} {p : ℕ → ℚ} {d : ℝ}
    (hd : 0 < d) (ha : 0 < T h p 1)
    (sv : ∀ m j, 1 ≤ m → T h p (m+j)*T h p 1 ≤ T h p m * T h p (1+j))
    (m : ℕ) (hm : 1 ≤ m) :
    ordM h p d m ≤ M h p d / T h p 1 * T h p m := by
  have e : M h p d = ordM h p d 1 := by
    unfold M ordM
    simp
  rw [e,mom_eq _ _ _ m hm,mom_eq _ _ _ 1 le_rfl,div_mul_eq_mul_div,le_div_iff₀ ha]
  have aux := Finset.sum_le_sum (s := Finset.range h) (fun j _ => sv m j hm)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at aux
  linear_combination d * aux

theorem moments_pos {h : ℕ} {p : ℕ → ℚ} {d : ℝ} (hh : 1 ≤ h)
    (hp : ∀ i ≤ h, 0 < p i) (hd : 0 < d) :
    0 < T h p 1 ∧ 0 < M h p d := by
  have hne : (Finset.Icc 1 h).Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hh⟩⟩
  have pos (i) (hi : i ∈ Finset.Icc 1 h) : (0:ℝ) < p i := by
    exact_mod_cast hp i (Finset.mem_Icc.mp hi).2
  refine ⟨Finset.sum_pos pos hne, Finset.sum_pos ?_ hne⟩
  intro i hi
  have h1 : 0 < i := (Finset.mem_Icc.mp hi).1
  exact mul_pos (mul_pos (by exact_mod_cast h1) hd) (pos _ hi)
end ResTail

namespace ResTail

noncomputable def above (h : ℕ) (d u : ℝ) : Finset ℕ :=
  (Finset.Icc 1 h).filter fun i => u ≤ (i:ℝ)*d

lemma start_index (h : ℕ) {d u : ℝ} (hd : 0 < d) (hu : 0 ≤ u) :
    ∃ m : ℕ, 1 ≤ m ∧ ((m:ℝ)-1)*d ≤ u ∧ above h d u = Finset.Icc m h := by
  let m := max 1 ⌈u/d⌉₊
  have hm : 1 ≤ m := le_max_left _ _
  refine ⟨m,hm,?_,?_⟩
  · rw [← le_div_iff₀ hd]
    rcases hm.eq_or_lt with e|lt
    · rw [← e]
      simp [div_nonneg hu hd.le]
    · have hceil : m-1 < ⌈u/d⌉₊ := by unfold m at *; omega
      have hv : ((m-1:ℕ):ℝ) < u/d := lt_of_not_ge <| by
        intro hr
        exact hceil.not_ge (Nat.ceil_le.mpr hr)
      rw [Nat.cast_sub hm,Nat.cast_one] at hv
      exact hv.le
  · ext i
    simp only [above, Finset.mem_filter,Finset.mem_Icc,m,max_le_iff,Nat.ceil_le,div_le_iff₀ hd]
    tauto

theorem upper_excess {h : ℕ} {p : ℕ → ℚ} {d : ℝ}
    (hp : ∀ i ≤ h, 0 < p i) (hd : 0 < d)
    (bound : ∀ m, 1 ≤ m → ordM h p d m ≤ M h p d / T h p 1 * T h p m)
    (u : ℝ) (hu : 0 ≤ u) :
    (∑ i ∈ above h d u, ((i:ℝ)*d - u)*(p i:ℝ)) ≤
      (M h p d / T h p 1) * ∑ i ∈ above h d u, (p i:ℝ) := by
  obtain ⟨m,hm,he,eq⟩ := start_index h hd hu
  rw [eq]
  refine le_trans ?_ (bound m hm)
  refine Finset.sum_le_sum ?_
  intro i hi
  have hpi : 0 < (p i : ℝ) := by exact_mod_cast hp _ (Finset.mem_Icc.mp hi).2
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) hpi.le

theorem geom {h : ℕ} {p : ℕ → ℚ} {d ν : ℝ}
    (hp : ∀ i ≤ h, 0 < p i) (hn : 0 < ν)
    (excess : ∀ u : ℝ, 0 ≤ u →
       (∑ i ∈ above h d u, ((i:ℝ)*d-u)*(p i:ℝ)) ≤ ν * ∑ i ∈ above h d u, (p i:ℝ))
    (r : ℕ) :
    (∑ i ∈ above h d (3*ν*r), (p i:ℝ)) ≤ T h p 1 * (2:ℝ)⁻¹ ^ r := by
  have ppos (i : ℕ) (hi : i ∈ Finset.Icc 1 h) : 0 ≤ (p i:ℝ) :=
    le_of_lt (by exact_mod_cast hp i (Finset.mem_Icc.mp hi).2)
  induction r with
  | zero =>
    rw [pow_zero,mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => ppos _ hi)
  | succ r ih =>
    let u : ℝ := 3*ν*r
    have hu : 0 ≤ u := by unfold u; positivity
    have he : 3*ν*((r.succ:ℕ):ℝ) = u + 3*ν := by unfold u; push_cast; ring
    rw [he,pow_succ,← mul_assoc]
    have sub : above h d (u+3*ν) ⊆ above h d u := by
      intro i hi
      obtain ⟨him,hia⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨him,by linarith⟩
    have est : (2*ν) * (∑ i ∈ above h d (u+3*ν), (p i:ℝ)) ≤
        ν * (T h p 1 * (2:ℝ)⁻¹ ^ r) := by
      calc
        _ ≤ ∑ i ∈ above h d (u+3*ν), ((i:ℝ)*d-u)*(p i:ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum ?_
          intro i hi
          obtain ⟨him,hia⟩ := Finset.mem_filter.mp hi
          exact mul_le_mul_of_nonneg_right (by linarith) (ppos _ him)
        _ ≤ ∑ i ∈ above h d u, ((i:ℝ)*d-u)*(p i:ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg sub
          intro i hi _
          obtain ⟨him,hia⟩ := Finset.mem_filter.mp hi
          exact mul_nonneg (sub_nonneg.mpr hia) (ppos _ him)
        _ ≤ _ := (excess u hu).trans (mul_le_mul_of_nonneg_left ih hn.le)
    apply le_of_mul_le_mul_left _ hn
    linarith only [est]

end ResTail

open LawLocalComp
namespace ResTail
/-- Evaluate the lattice law by linearity in its finitely supported weights. -/
theorem lattice {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (rep : IsLatticeRep X b Δ h p) (f : ℝ → ℝ) :
    (∑ x ∈ X.w.support, f x * X.w x) =
      ∑ i ∈ Finset.range (h + 1), f ((b : ℝ) + i * (Δ : ℝ)) * (p i : ℝ) := by
  classical
  calc
    _ = Finsupp.linearCombination ℝ f X.w := by
      rw [Finsupp.linearCombination_apply]
      exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    _ = _ := by
      rw [rep.2.2.2.2, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finsupp.linearCombination_single, smul_eq_mul, mul_comm]

/-- Removing the zero term leaves exactly the positive indices, even when h = 0. -/
theorem lattice_pos {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (rep : IsLatticeRep X b Δ h p) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ x ∈ X.w.support, f (x - b) * X.w x) =
      ∑ i ∈ Finset.Icc 1 h, f (i * (Δ : ℝ)) * (p i : ℝ) := by
  rw [lattice rep (fun x : ℝ => f (x - b))]
  have indices : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
    ext i
    simp
    omega
  rw [indices, Finset.sum_insert (by simp)]
  simp [hf]

end ResTail

open LawLocalComp

namespace ResTail

private theorem lattice_activity {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ}
    (hrep : IsLatticeRep X b Δ h p) : activity X b = T h p 1 := by
  unfold activity T
  rw [Finset.sum_filter]
  have pos := lattice_pos hrep (fun x => if 0 < x then (1 : ℝ) else 0) (by simp)
  simp only [ite_mul, one_mul, zero_mul, sub_pos] at pos
  refine pos.trans (Finset.sum_congr rfl ?_)
  intro i hi
  have ip : (0 : ℝ) < i := by exact_mod_cast (show 0 < i from (Finset.mem_Icc.mp hi).1)
  have dp : (0 : ℝ) < Δ := by exact_mod_cast hrep.2.1
  rw [if_pos (mul_pos ip dp)]

end ResTail

namespace Secants

/-- For a convex sequence starting at zero, the slope of the chord from 1
is nondecreasing. Only the differences up to the right endpoint are needed. -/
lemma chord (f : ℕ → ℝ) (c : ℕ) (h1 : f 1 = 0)
    (h : ∀ i : ℕ, 2 ≤ i → i+1 ≤ c →
      f i - f (i-1) ≤ f (i+1) - f i)
    (a : ℕ) (ha : 1 < a) (hac : a ≤ c) :
    f a / ((a : ℝ) - 1) ≤ f c / ((c : ℝ) - 1) := by
  have hlast (i : ℕ) (hi : 1 ≤ i) (hic : i+1 ≤ c) :
      f i ≤ ((i : ℝ)-1) * (f (i+1) - f i) := by
    induction i, hi using Nat.le_induction with
    | base => simp [h1]
    | succ k hk ih =>
      have hs := h (k+1) (by omega) hic
      rw [Nat.add_sub_cancel] at hs
      have hnon : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
      have hmul := mul_le_mul_of_nonneg_left hs hnon
      push_cast
      nlinarith [ih (by omega)]
  have hsec (b : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
      f a / ((a : ℝ) - 1) ≤ f b / ((b : ℝ) - 1) := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      apply (ih (by omega)).trans
      have hpos : 0 < (k : ℝ) - 1 :=
        sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
      have hpos' : 0 < ((k+1 : ℕ) : ℝ) - 1 :=
        sub_pos.mpr (by exact_mod_cast (show 1 < k+1 by omega))
      rw [div_le_div_iff₀ hpos hpos']
      push_cast
      nlinarith [hlast k (by omega) hbc]
  exact hsec c hac le_rfl

/-- Discrete logarithmic convexity and the two secant comparisons on the
positive domain of a normalized log-concave survival sequence. -/
theorem geometry (s : ℕ → ℝ) (h1 : s 1 = 1)
    (hpos : ∀ i j, 1 ≤ i → i ≤ j → 0 < s j → 0 < s i)
    (hlt : ∀ i, 1 < i → s i < 1)
    (hlc : ∀ i, 2 ≤ i → 0 < s (i+1) → s (i-1) * s (i+1) ≤ s i ^ 2) :
    (∀ i : ℕ, 2 ≤ i → 0 < s (i+1) →
      -Real.log (s i) - -Real.log (s (i-1)) ≤
        -Real.log (s (i+1)) - -Real.log (s i)) ∧
    -Real.log (s 1) = 0 ∧
    (∀ a c : ℕ, 1 < a → a < c → 0 < s c →
      (c : ℝ) / a ≤ ((c : ℝ) - 1) / ((a : ℝ) - 1) ∧
        ((c : ℝ) - 1) / ((a : ℝ) - 1) ≤
          -Real.log (s c) / -Real.log (s a)) := by
  have hconv (i : ℕ) (hi : 2 ≤ i) (hip : 0 < s (i+1)) :
      -Real.log (s i) - -Real.log (s (i-1)) ≤
        -Real.log (s (i+1)) - -Real.log (s i) := by
    have him := hpos (i-1) (i+1) (by omega) (by omega) hip
    have hlog := Real.log_le_log (mul_pos him hip) (hlc i hi hip)
    rw [Real.log_mul him.ne' hip.ne', Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hbase : -Real.log (s 1) = 0 := by simp [h1]
  refine ⟨hconv, hbase, ?_⟩
  intro a c ha hac hc
  have hap := hpos a c (by omega) hac.le hc
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have hac' : (a : ℝ) < c := by exact_mod_cast hac
  have ha0 : 0 < (a : ℝ) := by linarith
  have ha1 : 0 < (a : ℝ) - 1 := by linarith
  have hc1 : 0 < (c : ℝ) - 1 := by linarith
  have hfa : 0 < -Real.log (s a) := neg_pos.mpr (Real.log_neg hap (hlt a ha))
  constructor
  · rw [div_le_div_iff₀ ha0 ha1]
    nlinarith
  · have hsec := chord (fun i => -Real.log (s i)) c hbase
      (fun i hi hic => hconv i hi (hpos (i+1) c (by omega) hic hc)) a ha hac.le
    rw [div_le_div_iff₀ ha1 hc1] at hsec
    rw [div_le_div_iff₀ ha1 hfa, mul_comm _ (-Real.log (s a))]
    exact hsec

end Secants

namespace ResTail

/-- A qualifying lattice index k gives an active index k - m + 1.
This shift is valid even for the zero threshold. -/
theorem final_est {h : ℕ} {p : ℕ → ℚ} {d : ℝ} (hh : 1 ≤ h)
    (hp : ∀ i ≤ h, 0 < p i) (hd : 0 < d)
    (sv : ∀ m j, 1 ≤ m → T h p (m+j)*T h p 1 ≤ T h p m * T h p (1+j))
    (m : ℕ) (hm : 1 ≤ m) (mh : m ≤ h) :
    d * (∑ k ∈ Finset.Icc m h, ((k : ℝ) - m) * p k) /
      (∑ k ∈ Finset.Icc m h, (p k : ℝ)) ≤ M h p d / T h p 1 ∧
    ∀ s : ℕ, (∑ k ∈ (Finset.Icc m h).filter (fun k : ℕ =>
      3 * (M h p d / T h p 1) * s ≤ d * ((k : ℝ) - m)), (p k : ℝ)) /
      (∑ k ∈ Finset.Icc m h, (p k : ℝ)) ≤ (2 : ℝ)⁻¹ ^ s := by
  obtain ⟨ha,hM⟩ := moments_pos hh hp hd
  let ν := M h p d / T h p 1
  have hn : 0 < ν := div_pos hM ha
  have hpos (k : ℕ) (hk : k ∈ Finset.Icc m h) : 0 < (p k : ℝ) := by
    exact_mod_cast hp k (Finset.mem_Icc.mp hk).2
  have htm : 0 < T h p m :=
    Finset.sum_pos hpos ⟨m,Finset.mem_Icc.mpr ⟨le_rfl,mh⟩⟩
  constructor
  · apply (div_le_iff₀ htm).mpr
    rw [Finset.mul_sum]
    refine le_trans ?_ (residual hd ha sv m hm)
    unfold ordM
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd]) (hpos k hk).le
  intro s
  let u : ℝ := 3 * ν * s
  have hu : 0 ≤ u := by unfold u; positivity
  obtain ⟨n,hn1,_,he⟩ := start_index h hd hu
  have base : T h p n ≤ T h p 1 * (2 : ℝ)⁻¹ ^ s := by
    have hb := geom hp hn (upper_excess hp hd (residual hd ha sv)) s
    rw [he] at hb
    exact hb
  let F := (Finset.Icc m h).filter (fun k : ℕ => u ≤ d * ((k : ℝ) - m))
  have sub : F ⊆ Finset.Icc (m+(n-1)) h := by
    intro k hk
    obtain ⟨hkm,hku⟩ := Finset.mem_filter.mp hk
    obtain ⟨hmk,hkh⟩ := Finset.mem_Icc.mp hkm
    have hmem : k-m+1 ∈ above h d u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),?_⟩
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hmk]
      linarith only [hd,hku]
    rw [he,Finset.mem_Icc] at hmem
    exact Finset.mem_Icc.mpr (by omega)
  have hsub : (∑ k ∈ F, (p k : ℝ)) ≤ T h p (m+(n-1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg sub fun k hk _ => ?_
    exact_mod_cast (hp k (Finset.mem_Icc.mp hk).2).le
  apply (div_le_iff₀ htm).mpr
  refine hsub.trans ?_
  apply le_of_mul_le_mul_right _ ha
  have hshift := sv m (n-1) hm
  rw [show 1 + (n-1) = n by omega] at hshift
  refine hshift.trans ((mul_le_mul_of_nonneg_left base htm.le).trans ?_)
  exact le_of_eq (by ring)

end ResTail

open LawLocalComp ResTail

theorem solution (X : Law) (b Δ : ℚ) (h : ℕ) (p : ℕ → ℚ) (hrep : IsLatticeRep X b Δ h p)
    (hIFR : IsIFRSeq h p) (hh : 1 ≤ h) :
    (∀ i : ℕ, 2 ≤ i → 0 < condSurvival h p (i + 1) →
      -Real.log (condSurvival h p i) - -Real.log (condSurvival h p (i - 1)) ≤
        -Real.log (condSurvival h p (i + 1)) - -Real.log (condSurvival h p i)) ∧
    -Real.log (condSurvival h p 1) = 0 ∧
    (∀ a c : ℕ, 1 < a → a < c → 0 < condSurvival h p c →
      (c : ℝ) / a ≤ ((c : ℝ) - 1) / ((a : ℝ) - 1) ∧
        ((c : ℝ) - 1) / ((a : ℝ) - 1) ≤
          -Real.log (condSurvival h p c) / -Real.log (condSurvival h p a)) ∧
    (∀ m j : ℕ, 1 ≤ m → 0 < condSurvival h p m →
      condSurvival h p (m + j) / condSurvival h p m ≤ condSurvival h p (1 + j)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ h →
      (Δ : ℝ) * (∑ k ∈ Finset.Icc m h, ((k : ℝ) - m) * p k) / (∑ k ∈ Finset.Icc m h, (p k : ℝ)) ≤
          activeMean X b ∧
        ∀ s : ℕ, (∑ k ∈ (Finset.Icc m h).filter (fun k : ℕ => 3 * activeMean X b * s ≤ (Δ : ℝ) * ((k : ℝ) - m)),
              (p k : ℝ)) /
            (∑ k ∈ Finset.Icc m h, (p k : ℝ)) ≤ (2 : ℝ)⁻¹ ^ s) := by
  have hd : (0:ℝ) < Δ := by exact_mod_cast hrep.2.1
  have hp := hrep.2.2.1
  have ht := (moments_pos hh hp hd).1
  let s := condSurvival h p
  have one : s 1 = 1 := div_self ht.ne'
  have mono : Antitone (T h p) := by
    intro i j hij
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨hjk, hkh⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨hij.trans hjk, hkh⟩
    · intro k hk _
      exact_mod_cast (hp k (Finset.mem_Icc.mp hk).2).le
  have back : ∀ i j, 1 ≤ i → i ≤ j → 0 < s j → 0 < s i := by
    intro i j _ hij hj
    exact hj.trans_le (div_le_div_of_nonneg_right (mono hij) ht.le)
  have strict : ∀ i, 1 < i → s i < 1 := by
    intro i hi
    refine (div_lt_one ht).mpr ?_
    have hpos : 0 < (p 1 : ℝ) := by exact_mod_cast hp 1 hh
    have a : T h p i ≤ T h p (1+1) := mono hi
    change T h p i < T h p 1
    rw [lc_split 1 hh]
    exact lt_of_le_of_lt a (lt_add_of_pos_left _ hpos)
  have conc : ∀ i, 2 ≤ i → 0 < s (i+1) → s (i-1) * s (i+1) ≤ s i ^ 2 := by
    intro i hi hip
    have hfin : i+1 ≤ h := by
      by_contra! hc
      have he : s (i+1) = 0 := by simp [s, condSurvival, Finset.Icc_eq_empty_of_lt hc]
      exact hip.ne he.symm
    have hq := hIFR (i-1) (by omega) (by omega)
    rw [show i-1+2 = i+1 by omega, show i-1+1 = i by omega, mul_comm] at hq
    change (T h p (i-1) / T h p 1) * (T h p (i+1) / T h p 1) ≤ (T h p i / T h p 1)^2
    rw [div_mul_div_comm, div_pow, ← sq]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    unfold T
    exact_mod_cast hq
  obtain ⟨cv, base, ratio⟩ := Secants.geometry s one back strict conc
  have sv := survivor_ifr hp hIFR
  refine ⟨cv, base, ratio, ?_, ?_⟩
  · intro m j hm hpos
    change 0 < T h p m / T h p 1 at hpos
    have ht' : 0 < T h p m := (div_pos_iff_of_pos_right ht).mp hpos
    change (T h p (m+j) / T h p 1) / (T h p m / T h p 1) ≤ T h p (1+j) / T h p 1
    rw [div_div_div_cancel_right₀ ht.ne', div_le_div_iff₀ ht' ht, mul_comm (T h p (1+j))]
    exact sv m j hm
  · intro m hm mh
    have hn : activeMean X b = M h p Δ / T h p 1 := by
      rw [activeMean, lattice_pos hrep (fun x => x) rfl, lattice_activity hrep]
      rfl
    rw [hn]
    exact final_est hh hp hd sv m hm mh
