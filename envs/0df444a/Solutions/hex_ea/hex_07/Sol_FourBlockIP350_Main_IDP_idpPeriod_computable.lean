-- Prove2me | solution 1 for FourBlockIP350.Main.IDP.idpPeriod_computable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:27:41.333052+00:00
-- url     : https://prove2.me/submissions/51445c66-02e0-48e3-a762-4802e26e9c4c

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_6e.hex_3b.Def_FourBlockIP350_Main_BinaryEncoding
import Definitions.hex_7c.hex_f5.Def_FourBlockIP350_Main_IDPPeriod
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Theorems.hex_0a.hex_15.Thm_FourBlockIP350_Main_Bridge_computablePair_of_poly

namespace FourBlockIP350.IDPC

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic FourBlockIP350.Main

/-! ## Primitive polynomial-time operations -/

@[fun_prop] theorem nat_div_poly : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_gcd_poly : Poly (fun x : ℕ × ℕ => Nat.gcd x.1 x.2) := ⟨PolyProgram.natGcd⟩
@[fun_prop] theorem nat_bits_poly : Poly (fun x : ℕ => x.bits) := ⟨PolyProgram.natAsList⟩

theorem enc_nat_length (n : ℕ) : (enc n).length = n.size := by
  show n.bits.length = n.size
  exact Nat.size_eq_bits_len n

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h

theorem size_succ_le (b : ℕ) : (b + 1).size ≤ b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self b
  omega

/-! ## Reading self-delimiting naturals -/

open QMCNumericRuntime in
/-- Read one `encNat` word from the front of a bit list. -/
def rd (xs : List Bool) : ℕ × List Bool :=
  (bitValue ((xs.drop (inputWidth xs + 1)).take (inputWidth xs)).reverse,
    xs.drop (inputWidth xs + 1 + inputWidth xs))

open QMCNumericRuntime in
@[fun_prop] theorem rd_poly : Poly rd := by
  unfold rd
  have hd : Poly (fun xs : List Bool => xs.drop (inputWidth xs + 1)) :=
    Poly.comp (f := fun x : List Bool × ℕ => x.1.drop x.2) parser_drop_poly
      (g := fun xs : List Bool => (xs, inputWidth xs + 1)) (by fun_prop)
  have ht : Poly (fun xs : List Bool =>
      (xs.drop (inputWidth xs + 1)).take (inputWidth xs)) :=
    Poly.comp parser_take_poly (Poly.pair hd inputWidth_poly)
  have hr : Poly (fun xs : List Bool =>
      ((xs.drop (inputWidth xs + 1)).take (inputWidth xs)).reverse) :=
    Poly.comp parser_reverse_poly ht
  exact Poly.pair (Poly.comp bitValue_poly hr)
    (Poly.comp (f := fun x : List Bool × ℕ => x.1.drop x.2) parser_drop_poly
      (g := fun xs : List Bool => (xs, inputWidth xs + 1 + inputWidth xs)) (by fun_prop))

open QMCNumericRuntime in
theorem bitValue_ofFn_testBit : ∀ (w a : ℕ),
    bitValue (List.ofFn fun i : Fin w => a.testBit i) = a % 2 ^ w := by
  intro w
  induction w with
  | zero => intro a; simp [bitValue, Nat.mod_one]
  | succ w ih =>
    intro a
    rw [List.ofFn_succ, bitValue]
    have h1 : (List.ofFn fun i : Fin w => a.testBit (i.succ : ℕ)) =
        List.ofFn fun i : Fin w => (a / 2).testBit i := by
      congr 1; funext i; simp [Fin.val_succ, Nat.testBit_succ]
    rw [h1, ih (a / 2)]
    simp only [Fin.val_zero, Nat.testBit_zero]
    rw [pow_succ, mul_comm (2 ^ w) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem bin_reverse (w a : ℕ) :
    (IntMul.bin w a).reverse = List.ofFn fun i : Fin w => a.testBit i := by
  apply List.ext_getElem
  · simp [IntMul.bin]
  · intro i h1 h2
    simp only [IntMul.bin, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    simp at h1 h2
    omega

theorem rd_encNat (a : ℕ) (r : List Bool) : rd (encNat a ++ r) = (a, r) := by
  have he : encNat a ++ r = List.replicate a.size true ++ false :: (IntMul.bin a.size a ++ r) := by
    unfold encNat; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  have hw : QMCNumericRuntime.inputWidth (encNat a ++ r) = a.size := by
    rw [he]; exact QMCNumericRuntime.inputWidth_prefix _ _
  unfold rd
  rw [hw]
  have hd : (encNat a ++ r).drop (a.size + 1) = IntMul.bin a.size a ++ r := by
    rw [he, show List.replicate a.size true ++ false :: (IntMul.bin a.size a ++ r) =
      (List.replicate a.size true ++ [false]) ++ (IntMul.bin a.size a ++ r) by simp]
    exact List.drop_left' (by simp)
  have hlen : (IntMul.bin a.size a).length = a.size := by simp [IntMul.bin]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hd, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      bin_reverse, bitValue_ofFn_testBit]
    exact Nat.mod_eq_of_lt (Nat.lt_size_self a)
  · simp only
    rw [show a.size + 1 + a.size = (a.size + 1) + a.size by rfl, ← List.drop_drop, hd,
      List.drop_append_of_le_length (by omega)]
    simp [hlen]

theorem rd_encNat' (a : ℕ) : rd (encNat a) = (a, []) := by
  simpa using rd_encNat a []

/-! ## Writing `encNat` -/

def encN (P : ℕ) : List Bool := P.bits.map (fun _ => true) ++ false :: P.bits.reverse

@[fun_prop] theorem encN_poly : Poly encN := by
  unfold encN
  fun_prop

open QMCNumericRuntime in
theorem bitValue_inj : ∀ (l m : List Bool), l.length = m.length → bitValue l = bitValue m → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: m, h, hv => by
    simp only [bitValue] at hv
    have hab : a = b := by
      have := congrArg (fun n => n % 2) hv
      cases a <;> cases b <;> simp [Bool.toNat] at this ⊢ <;> omega
    subst hab
    have : bitValue l = bitValue m := by cases a <;> simp [Bool.toNat] at hv <;> omega
    rw [bitValue_inj l m (by simpa using h) this]

theorem bits_eq_bin_reverse (P : ℕ) : P.bits = (IntMul.bin P.size P).reverse := by
  apply bitValue_inj
  · simp [IntMul.bin, Nat.size_eq_bits_len]
  · rw [QMCNumericRuntime.bitValue_bits, bin_reverse, bitValue_ofFn_testBit,
      Nat.mod_eq_of_lt (Nat.lt_size_self P)]

theorem encN_eq (P : ℕ) : encN P = encNat P := by
  unfold encN encNat
  have hs : P.bits.length = P.size := Nat.size_eq_bits_len P
  rw [bits_eq_bin_reverse P, List.reverse_reverse]
  have hm : (List.map (fun _ => true) (IntMul.bin P.size P).reverse) = List.replicate P.size true := by
    rw [List.map_const', List.length_reverse]; simp [IntMul.bin]
  rw [hm]
  simp

/-! ## Loops bounded by the padding -/

def rngL (e : ℕ) (p : List Unit) : List ℕ := (List.range p.length).filter (fun i => decide (i < e))

theorem rngL_eq {e : ℕ} {p : List Unit} (h : e ≤ p.length) : rngL e p = List.range e := by
  unfold rngL
  rw [show p.length = e + (p.length - e) by omega, List.range_add, List.filter_append]
  rw [List.filter_eq_self.2 (by intro a ha; simpa using ha)]
  rw [List.filter_eq_nil_iff.2 (by intro a ha; simp at ha ⊢; omega)]
  simp

@[fun_prop] theorem rngL_poly : Poly (fun x : ℕ × List Unit => rngL x.1 x.2) := by
  unfold rngL
  apply Poly.list_filter (f := fun (x : ℕ × List Unit) (i : ℕ) => decide (i < x.1))
    (as := fun x : ℕ × List Unit => List.range x.2.length)
  · fun_prop
  · exact Poly.comp (f := fun xs : List Unit => List.range xs.length)
      (g := fun x : ℕ × List Unit => x.2) Poly.list_indices Poly.snd

def powL (x : ℕ × ℕ × List Unit) : ℕ := (rngL x.2.1 x.2.2).foldl (fun acc _ => acc * x.1) 1

theorem foldl_mul_const (m : ℕ) : ∀ (l : List ℕ) (c : ℕ),
    l.foldl (fun acc _ => acc * m) c = c * m ^ l.length
  | [], c => by simp
  | _ :: l, c => by
    rw [List.foldl_cons, foldl_mul_const m l, List.length_cons, pow_succ]; ring

theorem powL_eq {m e : ℕ} {p : List Unit} (h : e ≤ p.length) : powL (m, e, p) = m ^ e := by
  unfold powL; simp only; rw [rngL_eq h, foldl_mul_const]; simp

@[fun_prop] theorem powL_poly : Poly powL := by
  unfold powL
  apply FptBridge.poly_foldl_grow (op := fun (x : ℕ × ℕ × List Unit) (acc : ℕ) (_ : ℕ) => acc * x.1)
    (xs := fun x => rngL x.2.1 x.2.2) (g0 := fun _ => 1)
  · fun_prop
  · exact Poly.comp rngL_poly (Poly.comp Poly.snd Poly.identity)
  · fun_prop
  · intro a g b
    show (enc (g * a.1)).length ≤ (enc g).length + 0 * _ + Polynomial.X.eval (enc a).length
    rw [enc_nat_length, enc_nat_length, Polynomial.eval_X, zero_mul, add_zero]
    have h1 := size_mul_le g a.1
    have h2 : a.1.size ≤ (enc a).length := by
      show a.1.size ≤ (encodePair enc enc a).length
      rw [encodePair_length, enc_nat_length]; omega
    omega

def lcmL (x : ℕ × List Unit) : ℕ :=
  (rngL x.1 x.2).foldl (fun acc i => acc * (i + 1) / Nat.gcd acc (i + 1)) 1

theorem lcm_range : ∀ K : ℕ,
    (List.range K).foldl (fun acc i => acc * (i + 1) / Nat.gcd acc (i + 1)) 1 = idpLcm K
  | 0 => by simp [idpLcm]
  | K + 1 => by
    rw [List.range_succ, List.foldl_append, lcm_range K]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold idpLcm
    rw [show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by
      ext x; simp; omega, Finset.lcm_insert]
    simp only [id]
    rw [lcm_eq_nat_lcm, Nat.lcm_comm]
    rfl

theorem lcmL_eq {K : ℕ} {p : List Unit} (h : K ≤ p.length) : lcmL (K, p) = idpLcm K := by
  unfold lcmL; simp only; rw [rngL_eq h, lcm_range]

@[fun_prop] theorem lcmL_poly : Poly lcmL := by
  unfold lcmL
  apply FptBridge.poly_foldl_grow
    (op := fun (_ : ℕ × List Unit) (acc : ℕ) (i : ℕ) => acc * (i + 1) / Nat.gcd acc (i + 1))
    (xs := fun x => rngL x.1 x.2) (g0 := fun _ => 1)
  · fun_prop
  · exact rngL_poly
  · fun_prop
  · intro a g b
    show (enc (g * (b + 1) / Nat.gcd g (b + 1))).length ≤
      (enc g).length + 1 * (2 * (enc b).length + 1) + (0 : Polynomial ℕ).eval (enc a).length
    rw [enc_nat_length, enc_nat_length, enc_nat_length, Polynomial.eval_zero, add_zero, one_mul]
    have h1 := size_le_of_le (Nat.div_le_self (g * (b + 1)) (Nat.gcd g (b + 1)))
    have h2 := size_mul_le g (b + 1)
    have h3 := size_succ_le b
    omega

/-! ## The dilation factor -/

def perL (k Δ : ℕ) (p : List Unit) : ℕ :=
  (powL (2 * (4 * k + 1) * powL (2 * (k + k) * Δ + 1, k + k, p) + 1, k, p) *
      lcmL (powL (2 * (4 * k + 1) * powL (2 * (k + k) * Δ + 1, k + k, p) + 1, k, p), p)) *
    ((powL (2 * (4 * k + 1) * Δ + 1, k, p) * lcmL (powL (2 * (4 * k + 1) * Δ + 1, k, p), p)) * 1)

theorem padd {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp Poly.nat_add (Poly.pair hf hg)

theorem pmul {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp Poly.nat_mul (Poly.pair hf hg)

def pU (x : (ℕ × ℕ) × List Unit) : ℕ :=
  powL (2 * (x.1.1 + x.1.1) * x.1.2 + 1, x.1.1 + x.1.1, x.2)

def pK1 (x : (ℕ × ℕ) × List Unit) : ℕ := powL (2 * (4 * x.1.1 + 1) * pU x + 1, x.1.1, x.2)

def pK2 (x : (ℕ × ℕ) × List Unit) : ℕ := powL (2 * (4 * x.1.1 + 1) * x.1.2 + 1, x.1.1, x.2)

theorem hk_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.1.1) :=
  Poly.comp (f := fun y : ℕ × ℕ => y.1) (g := fun x : (ℕ × ℕ) × List Unit => x.1) Poly.fst Poly.fst

theorem hd_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.1.2) :=
  Poly.comp (f := fun y : ℕ × ℕ => y.2) (g := fun x : (ℕ × ℕ) × List Unit => x.1) Poly.snd Poly.fst

theorem hp_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.2) := Poly.snd

theorem pU_poly : Poly pU := by
  have hB : Poly (fun x : (ℕ × ℕ) × List Unit => 2 * (x.1.1 + x.1.1) * x.1.2 + 1) :=
    padd (pmul (pmul (Automatic.Poly.const 2) (padd hk_poly hk_poly)) hd_poly) (Automatic.Poly.const 1)
  have hP : Poly (fun x : (ℕ × ℕ) × List Unit =>
      (2 * (x.1.1 + x.1.1) * x.1.2 + 1, x.1.1 + x.1.1, x.2)) :=
    Poly.pair hB (Poly.pair (padd hk_poly hk_poly) hp_poly)
  show Poly (fun x : (ℕ × ℕ) × List Unit =>
    powL (2 * (x.1.1 + x.1.1) * x.1.2 + 1, x.1.1 + x.1.1, x.2))
  exact Poly.comp powL_poly hP

theorem pK1_poly : Poly pK1 := by
  have hB : Poly (fun x : (ℕ × ℕ) × List Unit => 2 * (4 * x.1.1 + 1) * pU x + 1) :=
    padd (pmul (pmul (Automatic.Poly.const 2) (padd (pmul (Automatic.Poly.const 4) hk_poly) (Automatic.Poly.const 1))) pU_poly)
      (Automatic.Poly.const 1)
  have hP : Poly (fun x : (ℕ × ℕ) × List Unit => (2 * (4 * x.1.1 + 1) * pU x + 1, x.1.1, x.2)) :=
    Poly.pair hB (Poly.pair hk_poly hp_poly)
  show Poly (fun x : (ℕ × ℕ) × List Unit => powL (2 * (4 * x.1.1 + 1) * pU x + 1, x.1.1, x.2))
  exact Poly.comp powL_poly hP

theorem pK2_poly : Poly pK2 := by
  have hB : Poly (fun x : (ℕ × ℕ) × List Unit => 2 * (4 * x.1.1 + 1) * x.1.2 + 1) :=
    padd (pmul (pmul (Automatic.Poly.const 2) (padd (pmul (Automatic.Poly.const 4) hk_poly) (Automatic.Poly.const 1))) hd_poly)
      (Automatic.Poly.const 1)
  have hP : Poly (fun x : (ℕ × ℕ) × List Unit => (2 * (4 * x.1.1 + 1) * x.1.2 + 1, x.1.1, x.2)) :=
    Poly.pair hB (Poly.pair hk_poly hp_poly)
  show Poly (fun x : (ℕ × ℕ) × List Unit => powL (2 * (4 * x.1.1 + 1) * x.1.2 + 1, x.1.1, x.2))
  exact Poly.comp powL_poly hP

theorem perL_poly : Poly (fun x : (ℕ × ℕ) × List Unit => perL x.1.1 x.1.2 x.2) := by
  show Poly (fun x : (ℕ × ℕ) × List Unit =>
    (pK1 x * lcmL (pK1 x, x.2)) * ((pK2 x * lcmL (pK2 x, x.2)) * 1))
  have h1 : Poly (fun x : (ℕ × ℕ) × List Unit => lcmL (pK1 x, x.2)) :=
    Poly.comp lcmL_poly (Poly.pair pK1_poly hp_poly)
  have h2 : Poly (fun x : (ℕ × ℕ) × List Unit => lcmL (pK2 x, x.2)) :=
    Poly.comp lcmL_poly (Poly.pair pK2_poly hp_poly)
  exact pmul (pmul pK1_poly h1) (pmul (pmul pK2_poly h2) (Automatic.Poly.const 1))

def kap (a b : ℕ) : ℕ := 32 * ((a + b + 2) * (a + b + 2) * (a + b + 2) * (a + b + 2))

def kf (w : List Bool) : ℕ := kap (rd w).1 (rd (rd w).2).1

theorem r1_poly : Poly (fun w : List Bool => (rd w).1) :=
  Poly.comp (f := fun y : ℕ × List Bool => y.1) Poly.fst rd_poly

theorem r2_poly : Poly (fun w : List Bool => (rd (rd w).2).1) :=
  Poly.comp (f := fun y : ℕ × List Bool => y.1) Poly.fst
    (Poly.comp rd_poly (Poly.comp (f := fun y : ℕ × List Bool => y.2) Poly.snd rd_poly))

theorem kf_poly : Poly kf := by
  have hs : Poly (fun w : List Bool => (rd w).1 + (rd (rd w).2).1 + 2) :=
    padd (padd r1_poly r2_poly) (Automatic.Poly.const 2)
  exact pmul (Automatic.Poly.const 32) (pmul (pmul (pmul hs hs) hs) hs)

def fF (x : List Bool × List Unit) : List Bool :=
  encN (perL (rd x.1).1 (rd (rd x.1).2).1 x.2)

theorem fF_poly : Poly fF := by
  have a1 : Poly (fun x : List Bool × List Unit => (rd x.1).1) :=
    Poly.comp (f := fun w : List Bool => (rd w).1) r1_poly Poly.fst
  have a2 : Poly (fun x : List Bool × List Unit => (rd (rd x.1).2).1) :=
    Poly.comp (f := fun w : List Bool => (rd (rd w).2).1) r2_poly Poly.fst
  have : Poly (fun x : List Bool × List Unit =>
      (((rd x.1).1, (rd (rd x.1).2).1), x.2)) := Poly.pair (Poly.pair a1 a2) Poly.snd
  have h2 : Poly (fun x : List Bool × List Unit => perL (rd x.1).1 (rd (rd x.1).2).1 x.2) :=
    Poly.comp (f := fun x : (ℕ × ℕ) × List Unit => perL x.1.1 x.1.2 x.2)
      (g := fun x : List Bool × List Unit => (((rd x.1).1, (rd (rd x.1).2).1), x.2)) perL_poly this
  exact Poly.comp (f := encN)
    (g := fun x : List Bool × List Unit => perL (rd x.1).1 (rd (rd x.1).2).1 x.2) encN_poly h2

/-! ## Size bounds: the padding is long enough -/

theorem two_pow_ge (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le

theorem K1_le (k Δ : ℕ) :
    (2 * (4 * k + 1) * (2 * (k + k) * Δ + 1) ^ (k + k) + 1) ^ k ≤ 2 ^ kap k Δ := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (k + k) * Δ + 1 := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨U, hU0⟩ : ∃ U, U = B ^ (k + k) := ⟨_, rfl⟩
  have hU : U ≤ 2 ^ (B * (k + k)) := by
    rw [hU0, pow_mul]; exact Nat.pow_le_pow_left (two_pow_ge B) _
  have hU1 : 1 ≤ U := by rw [hU0]; exact Nat.one_le_pow _ _ (by omega)
  rw [← hU0]
  have hA : 2 * (4 * k + 1) * U + 1 ≤ 2 ^ (8 * k + 3 + B * (k + k)) := by
    have h8 := two_pow_ge (8 * k + 3)
    have e : 2 * (4 * k + 1) * U + 1 ≤ (8 * k + 3) * U := by nlinarith
    calc 2 * (4 * k + 1) * U + 1 ≤ (8 * k + 3) * U := e
      _ ≤ 2 ^ (8 * k + 3) * 2 ^ (B * (k + k)) := Nat.mul_le_mul h8 hU
      _ = 2 ^ (8 * k + 3 + B * (k + k)) := (pow_add _ _ _).symm
  calc (2 * (4 * k + 1) * U + 1) ^ k ≤ (2 ^ (8 * k + 3 + B * (k + k))) ^ k :=
        Nat.pow_le_pow_left hA _
    _ = 2 ^ ((8 * k + 3 + B * (k + k)) * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ kap k Δ := by
        apply Nat.pow_le_pow_right (by norm_num)
        unfold kap
        rw [hB]
        have hk : k ≤ k + Δ + 2 := by omega
        have hd : Δ ≤ k + Δ + 2 := by omega
        obtain ⟨s, hs⟩ : ∃ s, s = k + Δ + 2 := ⟨_, rfl⟩
        rw [← hs]; rw [← hs] at hk hd
        have hs1 : 1 ≤ s := by omega
        have e1 : k * k ≤ s * s := Nat.mul_le_mul hk hk
        have e2 : k * k * k * Δ ≤ s * s * s * s :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 hk) hd
        have e0 : s ≤ s * s := Nat.le_mul_of_pos_left s hs1
        have e3 : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ hs1
        have e4 : s * s * s ≤ s * s * s * s := Nat.le_mul_of_pos_right _ hs1
        have ex : (8 * k + 3 + (2 * (k + k) * Δ + 1) * (k + k)) * k =
            8 * (k * k * k * Δ) + 10 * (k * k) + 3 * k := by ring
        rw [ex]
        omega

theorem K2_le (k Δ : ℕ) : (2 * (4 * k + 1) * Δ + 1) ^ k ≤ 2 ^ kap k Δ := by
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * (4 * k + 1) * Δ + 1 := ⟨_, rfl⟩
  rw [← hA]
  calc A ^ k ≤ (2 ^ A) ^ k := Nat.pow_le_pow_left (two_pow_ge A) _
    _ = 2 ^ (A * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ kap k Δ := by
        apply Nat.pow_le_pow_right (by norm_num)
        unfold kap
        rw [hA]
        have hk : k ≤ k + Δ + 2 := by omega
        have hd : Δ ≤ k + Δ + 2 := by omega
        obtain ⟨s, hs⟩ : ∃ s, s = k + Δ + 2 := ⟨_, rfl⟩
        rw [← hs]; rw [← hs] at hk hd
        have hs1 : 1 ≤ s := by omega
        have e1 : k * k ≤ s * s := Nat.mul_le_mul hk hk
        have e2 : k * k * Δ ≤ s * s * s := Nat.mul_le_mul e1 hd
        have e5 : k * Δ ≤ s * s := Nat.mul_le_mul hk hd
        have e0 : s ≤ s * s := Nat.le_mul_of_pos_left s hs1
        have e3 : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ hs1
        have e4 : s * s * s ≤ s * s * s * s := Nat.le_mul_of_pos_right _ hs1
        have ex : (2 * (4 * k + 1) * Δ + 1) * k = 8 * (k * k * Δ) + 2 * (k * Δ) + k := by ring
        rw [ex]
        omega

theorem kk_le (k Δ : ℕ) : k + k ≤ 2 ^ kap k Δ := by
  have := two_pow_ge (kap k Δ)
  have : k + k ≤ kap k Δ := by
    unfold kap
    obtain ⟨s, hs⟩ : ∃ s, s = k + Δ + 2 := ⟨_, rfl⟩
    rw [← hs]
    have hs1 : 1 ≤ s := by omega
    have e0 : s ≤ s * s := Nat.le_mul_of_pos_left s hs1
    have e3 : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ hs1
    have e4 : s * s * s ≤ s * s * s * s := Nat.le_mul_of_pos_right _ hs1
    omega
  omega

theorem perL_eq (k Δ : ℕ) : perL k Δ (List.replicate (2 ^ kap k Δ) ()) = idpPeriod k Δ := by
  have hl : (List.replicate (2 ^ kap k Δ) ()).length = 2 ^ kap k Δ := List.length_replicate
  have hkk := kk_le k Δ
  unfold perL idpPeriod
  rw [powL_eq (by omega), powL_eq (by omega), powL_eq (by omega),
    lcmL_eq (by have := K1_le k Δ; omega), lcmL_eq (by have := K2_le k Δ; omega)]

end FourBlockIP350.IDPC

open FourBlockIP350.IDPC in
theorem solution : FourBlockIP350.Main.ComputablePairFunction FourBlockIP350.Main.idpPeriod := by
  apply FourBlockIP350.Main.Bridge.computablePair_of_poly FourBlockIP350.Main.idpPeriod
    (fun x => kap x.1 x.2) kf kf_poly
  · intro a b
    unfold kf
    rw [rd_encNat, rd_encNat']
  · exact fF_poly
  · intro a b
    unfold fF
    rw [rd_encNat, rd_encNat']
    simp only
    rw [perL_eq, encN_eq]
