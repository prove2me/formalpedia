-- Prove2me | solution 1 for PrimeGap186.kloosterman3_through_71
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:38:43.646022+00:00
-- url     : https://prove2.me/submissions/b67708d2-81c5-403c-9be7-81cbd1bbc5c2

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_e3.hex_c9.Thm_PrimeGap186_kloosterman3_through_59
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
theorem eighthCheck (c a : ZMod p) (m : ℤ) (ha : a ≠ 0) (hn : a ≠ -a)
    (d : ZMod p → ℕ) (hd : ∀ s, phaseHist c s = d s)
    (e : ZMod p → ℕ) (heq : phaseConv d = e)
    (h : (p : ℤ) * (∑ s, ((phaseConv e s : ℤ) - m)^2) ≤ 13122 * (p : ℤ)^8) :
    ‖normalizedKloosterman3 p (a^3*c)‖ ≤ 3 := by
  let f (s : ZMod p) : ℂ := (phaseConv e s : ℂ) - m
  have hf : ∀ s, (starRingEnd ℂ) (f s) = f s := by intro s; simp [f]
  have z : ∑ s : ZMod p, ZMod.stdAddChar (s*a) = 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), if_neg ha, Nat.cast_zero]
  let S := ∑ s : ZMod p, (d s : ℂ) * ZMod.stdAddChar (s*a)
  have he : (∑ s, ZMod.stdAddChar (s*a) * f s) = S^4 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, z, zero_mul, sub_zero]
    rw [show S^4 = (S^2)^2 by ring, convExpansion, heq, convExpansion]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hx := spectrum p f a hn hf
  rw [he, norm_pow] at hx
  have hf2 (s : ZMod p) : ‖f s‖^2 = ((phaseConv e s : ℝ) - m)^2 := by
    have e : f s = (((phaseConv e s : ℝ) - m : ℝ) : ℂ) := by simp [f]
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hf2] at hx
  have hh : (p : ℝ) * (∑ s, ((phaseConv e s : ℝ) - m)^2) ≤ 13122 * (p : ℝ)^8 := by exact_mod_cast h
  have hs : ‖S‖ ≤ 3 * (p : ℝ) := by
    by_contra! hgt
    have hg := pow_lt_pow_left₀ hgt (by positivity) (by decide : 8 ≠ 0)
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
private instance fp61 : Fact (Nat.Prime 61) := ⟨by decide⟩
private def inv61 (x : ℕ) : ℕ := [0, 1, 31, 41, 46, 49, 51, 35, 23, 34, 55, 50, 56, 47, 48, 57, 42, 18, 17, 45, 58, 32, 25, 8, 28, 22, 54, 52, 24, 40, 59, 2, 21, 37, 9, 7, 39, 33, 53, 36, 29, 3, 16, 44, 43, 19, 4, 13, 14, 5, 11, 6, 27, 38, 26, 10, 12, 15, 20, 30, 60][x]?.getD 0
private theorem inverse61 : ∀ x : ZMod 61, x ≠ 0 → x * (inv61 x.val : ZMod 61) = 1 := by decide +kernel
private def d61_1 (s : ZMod 61) : ℕ := [60, 51, 60, 58, 51, 51, 69, 51, 60, 69, 60, 51, 69, 51, 51, 69, 51, 69, 69, 58, 51, 51, 51, 60, 51, 51, 60, 69, 51, 51, 51, 60, 69, 60, 69, 51, 60, 60, 69, 58, 69, 60, 51, 60, 60, 60, 69, 51, 51, 69, 69, 69, 51, 69, 60, 60, 69, 69, 51, 51, 51][s.val]?.getD 0
private theorem hist61_1 : ∀ s : ZMod 61, phaseHist 1 s = d61_1 s := by
  apply tableCheck 1 (by decide) 16384 (by decide) inv61 inverse61 d61_1
  · decide +kernel
  · decide +kernel
private theorem test61_1 (x : ZMod 61) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 61 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 212459 hx hn d61_1 hist61_1
  decide +kernel
private def e61_2 (s : ZMod 61) : ℕ := [210843, 211905, 213291, 212040, 212013, 212013, 212949, 212661, 211527, 212337, 211527, 214128, 211374, 211905, 214119, 211374, 211500, 212949, 213633, 212040, 211500, 214128, 211941, 213219, 212661, 211500, 213291, 212472, 211266, 214128, 212661, 211581, 211977, 213291, 211374, 211266, 213786, 211581, 212949, 212040, 211977, 213786, 211941, 211527, 213219, 213786, 212472, 211905, 214119, 212472, 211977, 213633, 212013, 213633, 211581, 213219, 212337, 212337, 211941, 211266, 214119][s.val]?.getD 0
private def d61_2 (s : ZMod 61) : ℕ := [45, 69, 45, 51, 57, 57, 72, 63, 66, 57, 66, 57, 69, 69, 54, 69, 63, 72, 48, 51, 63, 57, 51, 66, 63, 63, 45, 45, 69, 57, 63, 57, 72, 45, 69, 69, 54, 57, 72, 51, 72, 54, 51, 66, 66, 54, 45, 69, 54, 45, 72, 48, 57, 48, 57, 66, 57, 57, 51, 69, 54][s.val]?.getD 0
private theorem hist61_2 : ∀ s : ZMod 61, phaseHist 2 s = d61_2 s := by
  apply tableCheck 2 (by decide) 16384 (by decide) inv61 inverse61 d61_2
  · decide +kernel
  · decide +kernel
private theorem test61_2 (x : ZMod 61) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 61 (x^3*2)‖ ≤ 3 := by
  apply eighthCheck 2 x 2753468852459 hx hn d61_2 hist61_2 e61_2
  · funext s
    exact (by decide +kernel : ∀ t, phaseConv d61_2 t = e61_2 t) s
  decide +kernel
private def d61_4 (s : ZMod 61) : ℕ := [72, 66, 57, 60, 63, 63, 45, 60, 51, 69, 51, 60, 69, 66, 66, 69, 51, 45, 63, 60, 51, 60, 57, 54, 60, 51, 57, 57, 57, 60, 60, 69, 54, 57, 69, 57, 48, 69, 45, 60, 54, 48, 57, 51, 54, 48, 57, 66, 66, 57, 54, 63, 63, 63, 69, 54, 69, 69, 57, 57, 66][s.val]?.getD 0
private theorem hist61_4 : ∀ s : ZMod 61, phaseHist 4 s = d61_4 s := by
  apply tableCheck 4 (by decide) 16384 (by decide) inv61 inverse61 d61_4
  · decide +kernel
  · decide +kernel
private theorem test61_4 (x : ZMod 61) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 61 (x^3*4)‖ ≤ 3 := by
  apply fourthCheck 4 x 212459 hx hn d61_4 hist61_4
  decide +kernel
private theorem run61 (c : ZMod 61) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 61 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 61, c ≠ 0 → ∃ x : ZMod 61, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1 ∨ c = x^3*2 ∨ c = x^3*4) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  rcases h with h | h | h
  · rw [h]; exact test61_1 x hx hn
  · rw [h]; exact test61_2 x hx hn
  · rw [h]; exact test61_4 x hx hn
private instance fp67 : Fact (Nat.Prime 67) := ⟨by decide⟩
private def inv67 (x : ℕ) : ℕ := [0, 1, 34, 45, 17, 27, 56, 48, 42, 15, 47, 61, 28, 31, 24, 9, 21, 4, 41, 60, 57, 16, 64, 35, 14, 59, 49, 5, 12, 37, 38, 13, 44, 65, 2, 23, 54, 29, 30, 55, 62, 18, 8, 53, 32, 3, 51, 10, 7, 26, 63, 46, 58, 43, 36, 39, 6, 20, 52, 25, 19, 11, 40, 50, 22, 33, 66][x]?.getD 0
private theorem inverse67 : ∀ x : ZMod 67, x ≠ 0 → x * (inv67 x.val : ZMod 67) = 1 := by decide +kernel
private def d67_1 (s : ZMod 67) : ℕ := [60, 51, 69, 64, 69, 69, 69, 69, 60, 69, 78, 69, 69, 69, 69, 78, 60, 78, 51, 78, 64, 69, 78, 51, 78, 60, 78, 60, 60, 51, 69, 60, 51, 78, 78, 78, 60, 51, 69, 60, 69, 69, 69, 69, 64, 51, 60, 51, 78, 69, 69, 69, 78, 51, 60, 60, 60, 51, 69, 60, 69, 60, 60, 51, 51, 69, 69][s.val]?.getD 0
private theorem hist67_1 : ∀ s : ZMod 67, phaseHist 1 s = d67_1 s := by
  apply tableCheck 1 (by decide) 16384 (by decide) inv67 inverse67 d67_1
  · decide +kernel
  · decide +kernel
private theorem test67_1 (x : ZMod 67) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 67 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 283205 hx hn d67_1 hist67_1
  decide +kernel
private def d67_2 (s : ZMod 67) : ℕ := [81, 69, 57, 51, 63, 57, 72, 57, 57, 69, 78, 57, 60, 60, 63, 66, 69, 75, 63, 66, 51, 72, 78, 60, 75, 60, 75, 63, 57, 69, 57, 57, 72, 66, 75, 78, 63, 69, 57, 63, 72, 69, 60, 69, 51, 72, 63, 60, 75, 63, 69, 57, 75, 63, 60, 60, 69, 72, 57, 63, 69, 63, 69, 63, 60, 69, 57][s.val]?.getD 0
private theorem hist67_2 : ∀ s : ZMod 67, phaseHist 2 s = d67_2 s := by
  apply tableCheck 2 (by decide) 16384 (by decide) inv67 inverse67 d67_2
  · decide +kernel
  · decide +kernel
private theorem test67_2 (x : ZMod 67) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 67 (x^3*2)‖ ≤ 3 := by
  apply fourthCheck 2 x 283205 hx hn d67_2 hist67_2
  decide +kernel
private def d67_4 (s : ZMod 67) : ℕ := [54, 51, 63, 69, 66, 57, 81, 63, 75, 57, 54, 57, 63, 63, 66, 57, 72, 57, 54, 57, 69, 81, 54, 69, 57, 69, 57, 63, 75, 51, 69, 75, 63, 57, 78, 54, 75, 51, 69, 75, 81, 72, 63, 72, 69, 63, 63, 69, 78, 66, 72, 57, 78, 54, 69, 69, 72, 63, 63, 75, 57, 63, 72, 54, 69, 57, 69][s.val]?.getD 0
private theorem hist67_4 : ∀ s : ZMod 67, phaseHist 4 s = d67_4 s := by
  apply tableCheck 4 (by decide) 16384 (by decide) inv67 inverse67 d67_4
  · decide +kernel
  · decide +kernel
private theorem test67_4 (x : ZMod 67) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 67 (x^3*4)‖ ≤ 3 := by
  apply fourthCheck 4 x 283205 hx hn d67_4 hist67_4
  decide +kernel
private theorem run67 (c : ZMod 67) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 67 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 67, c ≠ 0 → ∃ x : ZMod 67, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1 ∨ c = x^3*2 ∨ c = x^3*4) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  rcases h with h | h | h
  · rw [h]; exact test67_1 x hx hn
  · rw [h]; exact test67_2 x hx hn
  · rw [h]; exact test67_4 x hx hn
private instance fp71 : Fact (Nat.Prime 71) := ⟨by decide⟩
private def inv71 (x : ℕ) : ℕ := [0, 1, 36, 24, 18, 57, 12, 61, 9, 8, 64, 13, 6, 11, 66, 19, 40, 46, 4, 15, 32, 44, 42, 34, 3, 54, 41, 50, 33, 49, 45, 55, 20, 28, 23, 69, 2, 48, 43, 51, 16, 26, 22, 38, 21, 30, 17, 68, 37, 29, 27, 39, 56, 67, 25, 31, 52, 5, 60, 65, 58, 7, 63, 62, 10, 59, 14, 53, 47, 35, 70][x]?.getD 0
private theorem inverse71 : ∀ x : ZMod 71, x ≠ 0 → x * (inv71 x.val : ZMod 71) = 1 := by decide +kernel
private def d71_1 (s : ZMod 71) : ℕ := [69, 72, 63, 70, 84, 69, 69, 78, 75, 75, 72, 81, 69, 84, 69, 63, 69, 66, 72, 66, 81, 72, 63, 75, 57, 66, 69, 54, 72, 57, 54, 60, 81, 57, 69, 81, 57, 60, 57, 81, 66, 66, 78, 63, 63, 81, 57, 75, 57, 81, 75, 63, 69, 75, 78, 81, 78, 57, 84, 54, 63, 69, 60, 60, 63, 69, 75, 75, 69, 69, 69][s.val]?.getD 0
private theorem hist71_1 : ∀ s : ZMod 71, phaseHist 1 s = d71_1 s := by
  apply tableCheck 1 (by decide) 16384 (by decide) inv71 inverse71 d71_1
  · decide +kernel
  · decide +kernel
private theorem test71_1 (x : ZMod 71) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 71 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 338169 hx hn d71_1 hist71_1
  decide +kernel
private theorem run71 (c : ZMod 71) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 71 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 71, c ≠ 0 → ∃ x : ZMod 71, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  · rw [h]; exact test71_1 x hx hn

end PrimeGap186
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (hc : c ≠ 0) (hp : p ≤ 71) : ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ) := by
  by_cases h : p ≤ 59
  · exact kloosterman3_through_59 p c hc h
  have cases' : ∀ r ∈ Finset.range 72, r.Prime → 59 < r → r = 61 ∨ r = 67 ∨ r = 71 := by decide +kernel
  rcases cases' p (Finset.mem_range.mpr (by omega)) Fact.out (by omega) with rfl | rfl | rfl
  · exact run61 c hc
  · exact run67 c hc
  · exact run71 c hc
