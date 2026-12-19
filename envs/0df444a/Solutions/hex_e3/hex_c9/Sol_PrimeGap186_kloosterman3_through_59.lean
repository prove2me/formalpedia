-- Prove2me | solution 1 for PrimeGap186.kloosterman3_through_59
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:36:18.518722+00:00
-- url     : https://prove2.me/submissions/a249977a-0aaa-4812-be58-d661c22d8fa2

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_58.hex_a3.Thm_PrimeGap186_kloosterman3_through_37
namespace PrimeGap186
variable {p : ℕ} [Fact p.Prime]

def phaseHist (c s : ZMod p) : ℕ :=
  ∑ u : ZMod p, ∑ v : ZMod p, if u*v*(s-u-v)=c then 1 else 0

def phaseConv (d : ZMod p → ℕ) (s : ZMod p) : ℕ :=
  ∑ u : ZMod p, d u * d (s-u)

private theorem phaseExpansion (c a : ZMod p) (ha : a ≠ 0) :
    normalizedKloosterman3 p (a^3*c) = (p : ℂ)⁻¹ *
      ∑ s : ZMod p, (phaseHist c s : ℂ) * ZMod.stdAddChar (s*a) := by
  unfold normalizedKloosterman3
  congr 1
  simp only [phaseHist, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm (f := fun s u => ∑ v : ZMod p,
    if u*v*(s-u-v)=c then ZMod.stdAddChar (s*a) else 0)]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ ?_
  intro u
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ ?_
  intro v
  refine Fintype.sum_equiv ((Equiv.addRight (-(u+v))).trans (Equiv.mulLeft₀ a ha)) _ _ ?_
  intro s
  change _ = if a*u*(a*v)*(a*(s + -(u+v))) = a^3*c then
    ZMod.stdAddChar (a*u + a*v + a*(s + -(u+v))) else 0
  rw [show a*u*(a*v)*(a*(s + -(u+v))) = a^3*(u*v*(s-u-v)) by ring,
      show a*u + a*v + a*(s + -(u+v)) = s*a by ring]
  simp only [mul_right_inj' (pow_ne_zero 3 ha)]

private theorem convExpansion (d : ZMod p → ℕ) (a : ZMod p) :
    (∑ s : ZMod p, (d s : ℂ) * ZMod.stdAddChar (s*a)) ^ 2 =
      ∑ s : ZMod p, (phaseConv d s : ℂ) * ZMod.stdAddChar (s*a) := by
  rw [sq, Finset.sum_mul]
  simp only [phaseConv, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ ?_
  intro v
  change _ = (d u : ℂ) * (d (v+u-u) : ℂ) * ZMod.stdAddChar ((v+u)*a)
  rw [add_sub_cancel_right, add_mul, AddChar.map_add_eq_mul]
  ring
open scoped ComplexConjugate
private theorem phase_orth (u v : ZMod p) (a b : ℂ) :
    (∑ c : ZMod p, (ZMod.stdAddChar (u * c) * a) *
      conj (ZMod.stdAddChar (v * c) * b)) =
    if u = v then (p : ℂ) * (a * conj b) else 0 := by
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  calc
    _ = ∑ c : ZMod p, ψ (c * (u - v)) * (a * conj b) := by
      apply Finset.sum_congr rfl
      intro c _
      dsimp [ψ]
      rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_mul_mul_comm,
        ← AddChar.map_add_eq_mul]
      rw [mul_sub, mul_comm c u, mul_comm c v, sub_eq_add_neg]
    _ = _ := by
      rw [← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
      by_cases h : u = v
      · subst v
        simp only [sub_self, if_true, ZMod.card]
      · have hi : u - v ≠ 0 := sub_ne_zero.mpr (h)
        rw [if_neg hi, if_neg h, Nat.cast_zero, zero_mul]

private theorem phase_energy (f : ZMod p → ℂ) :
    ∑ c : ZMod p, ‖∑ u : ZMod p, ZMod.stdAddChar (u * c) * f u‖ ^ 2 =
      (p : ℝ) * ∑ u, ‖f u‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp_rw [phase_orth]
  simp [Complex.mul_conj]

private theorem spectrum (p : ℕ) [Fact p.Prime] (f : ZMod p → ℂ) (a : ZMod p)
    (ha : a ≠ -a) (hf : ∀ s, (starRingEnd ℂ) (f s) = f s) :
    2 * ‖∑ s, ZMod.stdAddChar (s*a) * f s‖ ^ 2 ≤ (p : ℝ) * ∑ s, ‖f s‖ ^ 2 := by
  let g (x : ZMod p) := ∑ s, ZMod.stdAddChar (s*x) * f s
  have he : g (-a) = (starRingEnd ℂ) (g a) := by
    simp only [g, mul_neg, AddChar.map_neg_eq_conj, map_sum, map_mul, hf]
  have h : ∑ x ∈ ({a,-a} : Finset (ZMod p)), ‖g x‖^2 ≤ ∑ x, ‖g x‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair ha, he, Complex.norm_conj, ← two_mul] at h
  exact h.trans_eq (phase_energy f)

theorem fourthCheck (c a : ZMod p) (m : ℤ) (ha : a ≠ 0) (hn : a ≠ -a)
    (d : ZMod p → ℕ) (hd : ∀ s, phaseHist c s = d s)
    (h : (p : ℤ) * (∑ s, ((phaseConv d s : ℤ) - m)^2) ≤ 162 * (p : ℤ)^4) :
    ‖normalizedKloosterman3 p (a^3*c)‖ ≤ 3 := by
  let f (s : ZMod p) : ℂ := (phaseConv d s : ℂ) - m
  have hf : ∀ s, (starRingEnd ℂ) (f s) = f s := by intro s; simp [f]
  have z : ∑ s : ZMod p, ZMod.stdAddChar (s*a) = 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), if_neg ha, Nat.cast_zero]
  let S := ∑ s : ZMod p, (d s : ℂ) * ZMod.stdAddChar (s*a)
  have he : (∑ s, ZMod.stdAddChar (s*a) * f s) = S^2 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, z, zero_mul, sub_zero]
    rw [convExpansion]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hx := spectrum p f a hn hf
  rw [he, norm_pow] at hx
  have hf2 (s : ZMod p) : ‖f s‖^2 = ((phaseConv d s : ℝ) - m)^2 := by
    have e : f s = (((phaseConv d s : ℝ) - m : ℝ) : ℂ) := by simp [f]
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hf2] at hx
  have hh : (p : ℝ) * (∑ s, ((phaseConv d s : ℝ) - m)^2) ≤ 162 * (p : ℝ)^4 := by exact_mod_cast h
  have hs : ‖S‖ ≤ 3 * (p : ℝ) := by
    by_contra! hgt
    have hg := pow_lt_pow_left₀ hgt (by positivity) (by decide : 4 ≠ 0)
    linarith [hx.trans hh]
  rw [phaseExpansion c a ha, show phaseHist c = d from funext hd, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by exact_mod_cast (Fact.out : Nat.Prime p).pos : (0 : ℝ) < p), mul_comm]
  exact hs
end PrimeGap186
namespace PrimeGap186
variable {p : ℕ} [Fact p.Prime]
private theorem belowBase (b : ℕ) (_hb : 0 < b) (f : ℕ → ℕ) (hf : ∀ i, f i < b)
    (n : ℕ) : (∑ i ∈ Finset.range n, f i * b^i) < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hn := Nat.mul_le_mul_right (b^n) (hf n)
    rw [Nat.succ_mul, mul_comm b] at hn
    omega

private theorem digitsUnique (b : ℕ) (hb : 0 < b) (f g : ℕ → ℕ)
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b) (n : ℕ)
    (eq : (∑ i ∈ Finset.range n, f i * b^i) = ∑ i ∈ Finset.range n, g i * b^i) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at eq
    have h1 := belowBase b hb f hf n
    have h2 := belowBase b hb g hg n
    have en : f n = g n := by
      rcases lt_trichotomy (f n) (g n) with h|h|h
      · have z := Nat.mul_le_mul_right (b^n) h
        rw [Nat.succ_mul] at z
        omega
      · exact h
      · have z := Nat.mul_le_mul_right (b^n) h
        rw [Nat.succ_mul] at z
        omega
    rw [en] at eq
    intro i hi
    by_cases h : i = n
    · exact h.symm ▸ en
    · exact ih (Nat.add_right_cancel eq) i (by omega)
private def packedFastSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i a => a + f i) n

private theorem packedFastField (f : ZMod p → ℕ) (g : ℕ → ℕ)
    (h : ∀ x : ZMod p, f x = g x.val) : (∑ x, f x) = packedFastSum g p := by
  have e (k : ℕ) : packedFastSum g k = ∑ i ∈ Finset.range k, g i := by
    induction k with
    | zero => simp [packedFastSum]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl
  rw [e]
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ (fun x _ => h x)
  · exact fun x _ => Finset.mem_range.mpr x.val_lt
  · exact fun x _ y _ hxy => ZMod.val_injective p hxy
  · intro b hb
    exact ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩

private theorem digitsField (b : ℕ) (hb : 0 < b) (f g : ZMod p → ℕ)
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b)
    (eq : (∑ i, f i * b^i.val) = ∑ i, g i * b^i.val) :
    ∀ i, f i = g i := by
  have E (w : ZMod p → ℕ) : (∑ i, w i * b^i.val) =
      ∑ i ∈ Finset.range p, w i * b^i := by
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · exact fun x _ => Finset.mem_range.mpr x.val_lt
    · exact fun x _ y _ hxy => ZMod.val_injective p hxy
    · intro a ha
      exact ⟨(a : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩
    · intro a _
      rw [ZMod.natCast_zmod_val]
  rw [E, E] at eq
  intro i
  simpa using digitsUnique b hb (fun n => f n) (fun n => g n) (fun n => hf n)
    (fun n => hg n) p eq i.val i.val_lt

private theorem packHist (c : ZMod p) (hc : c ≠ 0) (b : ℕ) :
    (∑ s, phaseHist c s * b^s.val) = ∑ u : ZMod p, ∑ v : ZMod p,
      if u*v = 0 then 0 else b^(c/(u*v)+u+v).val := by
  simp only [phaseHist, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : u*v = 0
  · simp [h, Ne.symm hc]
  have e (s : ZMod p) : u*v*(s-u-v) = c ↔ s = c/(u*v)+u+v := by
    rw [mul_comm (u*v), ← eq_div_iff h, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_right_comm]
  simp_rw [e]
  simp [h]
private def packedSum (p c b : ℕ) (inv : ℕ → ℕ) : ℕ :=
  packedFastSum (fun u => packedFastSum (fun v =>
    if (u*v)%p = 0 then 0 else b^((c*inv ((u*v)%p)+u+v)%p)) p) p

private theorem packedCorrect (c : ZMod p) (hc : c ≠ 0) (b : ℕ) (inv : ℕ → ℕ)
    (hinv : ∀ x : ZMod p, x ≠ 0 → x * (inv x.val : ZMod p) = 1) :
    (∑ s, phaseHist c s * b^s.val) = packedSum p c.val b inv := by
  rw [packHist c hc]
  unfold packedSum
  apply packedFastField
  intro u
  apply packedFastField
  intro v
  rw [← ZMod.val_mul]
  by_cases h : u*v = 0
  · simp [h]
  have hi : (inv (u*v).val : ZMod p) = (u*v)⁻¹ :=
    eq_inv_of_mul_eq_one_right (hinv _ h)
  have he : c/(u*v)+u+v = ((c.val*inv (u*v).val+u.val+v.val : ℕ) : ZMod p) := by
    simp [hi, div_eq_mul_inv]
  rw [if_neg h, if_neg (by simpa using h : (u*v).val ≠ 0), he, ZMod.val_natCast]

private theorem tableCheck (c : ZMod p) (hc : c ≠ 0) (b : ℕ) (hb : p*p < b)
    (inv : ℕ → ℕ) (hinv : ∀ x : ZMod p, x ≠ 0 → x * (inv x.val : ZMod p) = 1)
    (d : ZMod p → ℕ) (hd : ∀ i, d i < b)
    (he : packedSum p c.val b inv = ∑ s, d s * b^s.val) :
    ∀ s, phaseHist c s = d s := by
  apply digitsField b (by omega) _ _ _ hd ((packedCorrect c hc b inv hinv).trans he)
  intro s
  apply lt_of_le_of_lt _ hb
  calc
    _ ≤ ∑ _u : ZMod p, ∑ _v : ZMod p, (1 : ℕ) := by
      unfold phaseHist
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      split <;> simp
    _ = _ := by simp [ZMod.card]
end PrimeGap186
namespace PrimeGap186
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
private instance fp41 : Fact (Nat.Prime 41) := ⟨by decide⟩
private def inv41 (x : ℕ) : ℕ := [0, 1, 21, 14, 31, 33, 7, 6, 36, 32, 37, 15, 24, 19, 3, 11, 18, 29, 16, 13, 39, 2, 28, 25, 12, 23, 30, 38, 22, 17, 26, 4, 9, 5, 35, 34, 8, 10, 27, 20, 40][x]?.getD 0
private theorem inverse41 : ∀ x : ZMod 41, x ≠ 0 → x * (inv41 x.val : ZMod 41) = 1 := by decide +kernel
private def d41_1 (s : ZMod 41) : ℕ := [39, 39, 45, 40, 48, 33, 36, 51, 45, 33, 39, 30, 42, 39, 27, 39, 48, 33, 39, 33, 27, 42, 45, 36, 30, 36, 33, 45, 45, 42, 30, 42, 48, 33, 36, 39, 39, 45, 45, 51, 33][s.val]?.getD 0
private theorem hist41_1 : ∀ s : ZMod 41, phaseHist 1 s = d41_1 s := by
  apply tableCheck 1 (by decide) 4096 (by decide) inv41 inverse41 d41_1
  · decide +kernel
  · decide +kernel
private theorem test41_1 (x : ZMod 41) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 41 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 62439 hx hn d41_1 hist41_1
  decide +kernel
private theorem run41 (c : ZMod 41) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 41 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 41, c ≠ 0 → ∃ x : ZMod 41, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  · rw [h]; exact test41_1 x hx hn
private instance fp43 : Fact (Nat.Prime 43) := ⟨by decide⟩
private def inv43 (x : ℕ) : ℕ := [0, 1, 22, 29, 11, 26, 36, 37, 27, 24, 13, 4, 18, 10, 40, 23, 35, 38, 12, 34, 28, 41, 2, 15, 9, 31, 5, 8, 20, 3, 33, 25, 39, 30, 19, 16, 6, 7, 17, 32, 14, 21, 42][x]?.getD 0
private theorem inverse43 : ∀ x : ZMod 43, x ≠ 0 → x * (inv43 x.val : ZMod 43) = 1 := by decide +kernel
private def d43_1 (s : ZMod 43) : ℕ := [33, 42, 42, 40, 33, 33, 42, 33, 33, 42, 33, 42, 42, 33, 51, 33, 33, 33, 40, 42, 51, 51, 40, 42, 33, 51, 51, 51, 42, 42, 33, 51, 51, 51, 51, 33, 42, 33, 33, 42, 51, 51, 33][s.val]?.getD 0
private theorem hist43_1 : ∀ s : ZMod 43, phaseHist 1 s = d43_1 s := by
  apply tableCheck 1 (by decide) 4096 (by decide) inv43 inverse43 d43_1
  · decide +kernel
  · decide +kernel
private theorem test43_1 (x : ZMod 43) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 43 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 72365 hx hn d43_1 hist43_1
  decide +kernel
private def d43_3 (s : ZMod 43) : ℕ := [54, 45, 39, 42, 48, 33, 45, 33, 33, 45, 51, 45, 39, 39, 45, 48, 51, 51, 42, 42, 30, 33, 42, 45, 48, 33, 45, 45, 42, 39, 33, 45, 30, 45, 30, 39, 45, 33, 39, 42, 33, 45, 33][s.val]?.getD 0
private theorem hist43_3 : ∀ s : ZMod 43, phaseHist 3 s = d43_3 s := by
  apply tableCheck 3 (by decide) 4096 (by decide) inv43 inverse43 d43_3
  · decide +kernel
  · decide +kernel
private theorem test43_3 (x : ZMod 43) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 43 (x^3*3)‖ ≤ 3 := by
  apply fourthCheck 3 x 72365 hx hn d43_3 hist43_3
  decide +kernel
private def d43_7 (s : ZMod 43) : ℕ := [36, 42, 45, 39, 51, 33, 42, 45, 33, 39, 30, 39, 45, 45, 36, 51, 30, 30, 39, 48, 36, 42, 39, 39, 51, 42, 45, 45, 48, 45, 33, 36, 36, 45, 36, 45, 42, 45, 45, 48, 42, 36, 45][s.val]?.getD 0
private theorem hist43_7 : ∀ s : ZMod 43, phaseHist 7 s = d43_7 s := by
  apply tableCheck 7 (by decide) 4096 (by decide) inv43 inverse43 d43_7
  · decide +kernel
  · decide +kernel
private theorem test43_7 (x : ZMod 43) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 43 (x^3*7)‖ ≤ 3 := by
  apply fourthCheck 7 x 72365 hx hn d43_7 hist43_7
  decide +kernel
private theorem run43 (c : ZMod 43) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 43 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 43, c ≠ 0 → ∃ x : ZMod 43, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1 ∨ c = x^3*3 ∨ c = x^3*7) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  rcases h with h | h | h
  · rw [h]; exact test43_1 x hx hn
  · rw [h]; exact test43_3 x hx hn
  · rw [h]; exact test43_7 x hx hn
private instance fp47 : Fact (Nat.Prime 47) := ⟨by decide⟩
private def inv47 (x : ℕ) : ℕ := [0, 1, 24, 16, 12, 19, 8, 27, 6, 21, 33, 30, 4, 29, 37, 22, 3, 36, 34, 5, 40, 9, 15, 45, 2, 32, 38, 7, 42, 13, 11, 44, 25, 10, 18, 43, 17, 14, 26, 41, 20, 39, 28, 35, 31, 23, 46][x]?.getD 0
private theorem inverse47 : ∀ x : ZMod 47, x ≠ 0 → x * (inv47 x.val : ZMod 47) = 1 := by decide +kernel
private def d47_1 (s : ZMod 47) : ℕ := [45, 42, 48, 46, 42, 57, 54, 54, 33, 45, 39, 57, 36, 48, 45, 57, 45, 33, 36, 42, 51, 51, 51, 42, 33, 51, 48, 51, 39, 45, 48, 45, 39, 54, 45, 39, 51, 48, 39, 45, 33, 45, 45, 42, 39, 36, 57][s.val]?.getD 0
private theorem hist47_1 : ∀ s : ZMod 47, phaseHist 1 s = d47_1 s := by
  apply tableCheck 1 (by decide) 4096 (by decide) inv47 inverse47 d47_1
  · decide +kernel
  · decide +kernel
private theorem test47_1 (x : ZMod 47) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 47 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 95265 hx hn d47_1 hist47_1
  decide +kernel
private theorem run47 (c : ZMod 47) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 47 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 47, c ≠ 0 → ∃ x : ZMod 47, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  · rw [h]; exact test47_1 x hx hn
private instance fp53 : Fact (Nat.Prime 53) := ⟨by decide⟩
private def inv53 (x : ℕ) : ℕ := [0, 1, 27, 18, 40, 32, 9, 38, 20, 6, 16, 29, 31, 49, 19, 46, 10, 25, 3, 14, 8, 48, 41, 30, 42, 17, 51, 2, 36, 11, 23, 12, 5, 45, 39, 50, 28, 43, 7, 34, 4, 22, 24, 37, 47, 33, 15, 44, 21, 13, 35, 26, 52][x]?.getD 0
private theorem inverse53 : ∀ x : ZMod 53, x ≠ 0 → x * (inv53 x.val : ZMod 53) = 1 := by decide +kernel
private def d53_1 (s : ZMod 53) : ℕ := [51, 51, 39, 52, 54, 45, 45, 45, 45, 60, 57, 51, 57, 51, 63, 45, 51, 60, 57, 57, 63, 57, 45, 57, 57, 60, 45, 45, 48, 63, 48, 45, 54, 42, 42, 48, 57, 42, 54, 42, 63, 60, 39, 57, 39, 57, 48, 51, 54, 60, 42, 39, 45][s.val]?.getD 0
private theorem hist53_1 : ∀ s : ZMod 53, phaseHist 1 s = d53_1 s := by
  apply tableCheck 1 (by decide) 4096 (by decide) inv53 inverse53 d53_1
  · decide +kernel
  · decide +kernel
private theorem test53_1 (x : ZMod 53) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 53 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 137955 hx hn d53_1 hist53_1
  decide +kernel
private theorem run53 (c : ZMod 53) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 53 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 53, c ≠ 0 → ∃ x : ZMod 53, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  · rw [h]; exact test53_1 x hx hn
private instance fp59 : Fact (Nat.Prime 59) := ⟨by decide⟩
private def inv59 (x : ℕ) : ℕ := [0, 1, 30, 20, 15, 12, 10, 17, 37, 46, 6, 43, 5, 50, 38, 4, 48, 7, 23, 28, 3, 45, 51, 18, 32, 26, 25, 35, 19, 57, 2, 40, 24, 34, 33, 27, 41, 8, 14, 56, 31, 36, 52, 11, 55, 21, 9, 54, 16, 53, 13, 22, 42, 49, 47, 44, 39, 29, 58][x]?.getD 0
private theorem inverse59 : ∀ x : ZMod 59, x ≠ 0 → x * (inv59 x.val : ZMod 59) = 1 := by decide +kernel
private def d59_1 (s : ZMod 59) : ℕ := [57, 63, 63, 58, 45, 63, 66, 66, 63, 54, 69, 51, 48, 48, 42, 69, 57, 54, 57, 51, 45, 51, 48, 54, 69, 60, 60, 54, 69, 57, 69, 60, 51, 57, 63, 51, 57, 60, 45, 57, 45, 60, 69, 72, 54, 51, 51, 66, 57, 45, 63, 66, 57, 57, 48, 57, 45, 57, 63][s.val]?.getD 0
private theorem hist59_1 : ∀ s : ZMod 59, phaseHist 1 s = d59_1 s := by
  apply tableCheck 1 (by decide) 4096 (by decide) inv59 inverse59 d59_1
  · decide +kernel
  · decide +kernel
private theorem test59_1 (x : ZMod 59) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 59 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 191805 hx hn d59_1 hist59_1
  decide +kernel
private theorem run59 (c : ZMod 59) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 59 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 59, c ≠ 0 → ∃ x : ZMod 59, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  · rw [h]; exact test59_1 x hx hn

end PrimeGap186
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (hc : c ≠ 0) (hp : p ≤ 59) : ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ) := by
  by_cases h : p ≤ 37
  · exact kloosterman3_through_37 p c hc h
  have cases' : ∀ r ∈ Finset.range 60, r.Prime → 37 < r → r = 41 ∨ r = 43 ∨ r = 47 ∨ r = 53 ∨ r = 59 := by decide +kernel
  rcases cases' p (Finset.mem_range.mpr (by omega)) Fact.out (by omega) with rfl | rfl | rfl | rfl | rfl
  · exact run41 c hc
  · exact run43 c hc
  · exact run47 c hc
  · exact run53 c hc
  · exact run59 c hc
