-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.initFromInput_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:59:18.906651+00:00
-- url     : https://prove2.me/submissions/2d73a6ae-abc9-4355-834e-a2d070a28fec

import Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
import Definitions.hex_3b.hex_f6.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_TidyNormalForm
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_e3.hex_c1.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Bounds
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS.PPC
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open FacilityIncompatibilities.UniformMatroid.LS
def rnStep (s : List Bool × ℕ × ℕ × Bool) : List Bool × ℕ × ℕ × Bool :=
  if (s.2.2.2 && s.1.headD false && decide (2 ≤ s.1.length)) = true then
    (s.1.drop 2, s.2.1 + (if s.1.getD 1 false = true then s.2.2.1 else 0), 2 * s.2.2.1, true)
  else (s.1, s.2.1, s.2.2.1, false)
lemma rnStep_inactive (k : ℕ) (w : List Bool) (a p : ℕ) :
    rnStep^[k] (w, a, p, false) = (w, a, p, false) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; simpa [rnStep] using ih
lemma rnStep_iter (k : ℕ) : ∀ (w : List Bool) (acc pw : ℕ), w.length ≤ 2 * k →
    (rnStep^[k] (w, acc, pw, true)).1.drop 1 = (readNat w).2 ∧
    (rnStep^[k] (w, acc, pw, true)).2.1 = acc + pw * (readNat w).1 := by
  induction k with
  | zero =>
    intro w acc pw h
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [readNat]
  | succ k ih =>
    intro w acc pw h
    rw [Function.iterate_succ_apply]
    match w with
    | [] => simp [rnStep, rnStep_inactive, readNat]
    | false :: rest => simp [rnStep, rnStep_inactive, readNat]
    | [true] => simp [rnStep, rnStep_inactive, readNat]
    | true :: bit :: rest =>
      have h' : rest.length ≤ 2 * k := by simp at h; omega
      have hs : rnStep (true :: bit :: rest, acc, pw, true) =
          (rest, acc + (if bit = true then pw else 0), 2 * pw, true) := by simp [rnStep]
      rw [hs]
      obtain ⟨h1, h2⟩ := ih rest _ _ h'
      refine ⟨by rw [h1]; simp [readNat], ?_⟩
      rw [h2]; cases bit <;> simp [readNat] <;> ring
theorem readNat_eq (w : List Bool) : readNat w =
    ((rnStep^[w.length] (w, 0, 1, true)).2.1, (rnStep^[w.length] (w, 0, 1, true)).1.drop 1) := by
  obtain ⟨h1, h2⟩ := rnStep_iter w.length w 0 1 (by omega)
  rw [h1, h2]; simp
abbrev RNE : List Bool × ℕ × ℕ × Bool ↪ List Bool := encPair encBits (encPair encNat (encPair encNat encBool))
theorem rnStep_pt : ComputableTidilyInPolyTime rnStep RNE RNE := by
  unfold rnStep
  apply ite_decide
  · fun_prop
  · fun_prop
  · fun_prop
lemma bl_add_le (a b : ℕ) : (a + b).bits.length ≤ max a.bits.length b.bits.length + 1 := by
  simp only [Nat.size_eq_bits_len]; exact Nat.size_add_le_max _ _
lemma bl_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  simp only [Nat.size_eq_bits_len]; exact Nat.size_le_size h
lemma bl_two_mul (a : ℕ) : (2 * a).bits.length ≤ a.bits.length + 1 := by
  have := bl_add_le a a; rw [two_mul]; omega
lemma rnStep_inv (s : List Bool × ℕ × ℕ × Bool) (L i : ℕ)
    (h : s.1.length ≤ L ∧ s.2.1 < s.2.2.1 ∧ s.2.2.1 ≤ 2 ^ i) :
    (rnStep s).1.length ≤ L ∧ (rnStep s).2.1 < (rnStep s).2.2.1 ∧ (rnStep s).2.2.1 ≤ 2 ^ (i + 1) := by
  obtain ⟨w, acc, pw, act⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hp : 2 * pw ≤ 2 ^ (i + 1) := by rw [pow_succ]; omega
  unfold rnStep
  by_cases hc : (act && w.headD false && decide (2 ≤ w.length)) = true
  · rw [if_pos hc]
    dsimp only
    refine ⟨by simp; omega, ?_, hp⟩
    by_cases hb : w.getD 1 false = true
    · rw [if_pos hb]; omega
    · rw [if_neg hb]; omega
  · rw [if_neg hc]
    exact ⟨h1, h2, le_trans h3 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
lemma bl_le_of_lt_pow {a i : ℕ} (h : a ≤ 2 ^ i) : a.bits.length ≤ i + 1 := by
  rw [Nat.size_eq_bits_len]
  rw [Nat.size_le]
  calc a ≤ 2 ^ i := h
    _ < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
def iterRN (w : List Bool) : List Bool × ℕ × ℕ × Bool := rnStep^[w.length] (w, 0, 1, true)
theorem iterRN_pt : ComputableTidilyInPolyTime iterRN encBits RNE := by
  have h := iterate_spec (encIn := encBits) (encState := RNE) (count := fun w : List Bool => w.length)
    (init := fun w => (w, 0, 1, true)) (step := rnStep) (length encBool) (by fun_prop) rnStep_pt
    (fun w i s => s.1.length ≤ w.length ∧ s.2.1 < s.2.2.1 ∧ s.2.2.1 ≤ 2 ^ i)
    (fun w => by simp) (fun w i s _ hs => rnStep_inv s w.length i hs)
    (size := fun w => 6 * w.length + 20)
    (PolyBounded.add (PolyBounded.mul (PolyBounded.const 6) (by simpa using PolyBounded.self)) (PolyBounded.const 20))
    (fun w i s hi hs => by
      obtain ⟨w', acc, pw, act⟩ := s
      obtain ⟨h1, h2, h3⟩ := hs
      simp only at h1 h2 h3
      have hp := bl_le_of_lt_pow h3
      have ha := bl_le_of_lt_pow (h2.le.trans h3)
      simp only [RNE, length_encPair, encNat_apply, encBool_apply, List.length_cons, List.length_nil,
        encBits, Function.Embedding.refl_apply]
      omega)
  exact h.1
theorem readNat_pt : ComputableTidilyInPolyTime readNat encBits (encPair encNat encBits) := by
  have hit := iterRN_pt
  have h : ComputableTidilyInPolyTime (fun w => ((iterRN w).2.1, (iterRN w).1.drop 1)) encBits
      (encPair encNat encBits) := by fun_prop
  convert h using 1
  funext w; exact readNat_eq w
lemma readNat_bound : ∀ w : List Bool, (readNat w).1 < 2 ^ w.length ∧ (readNat w).2.length ≤ w.length
  | [] => by simp [readNat]
  | false :: rest => by simp [readNat]
  | [true] => by simp [readNat]
  | true :: bit :: rest => by
    obtain ⟨h1, h2⟩ := readNat_bound rest
    simp only [readNat, List.length_cons]
    refine ⟨?_, by omega⟩
    have : 2 ^ (rest.length + 1 + 1) = 4 * 2 ^ rest.length := by ring
    rw [this]; split_ifs <;> omega
lemma bl_le_of_lt {a k : ℕ} (h : a < 2 ^ k) : a.bits.length ≤ k := by
  rw [Nat.size_eq_bits_len, Nat.size_le]; exact h
abbrev RE : Bool × ℕ × ℕ ↪ List Bool := encPair encBool (encPair encNat encNat)
theorem readRat_pt : ComputableTidilyInPolyTime readRat encBits (encPair RE encBits) := by
  have h := readNat_pt
  unfold readRat
  fun_prop
lemma readRat_bound (w : List Bool) :
    (readRat w).1.2.1.bits.length ≤ w.length ∧ (readRat w).1.2.2.bits.length ≤ w.length ∧
      (readRat w).2.length ≤ w.length := by
  unfold readRat
  obtain ⟨a1, a2⟩ := readNat_bound w.tail
  obtain ⟨b1, b2⟩ := readNat_bound (readNat w.tail).2
  have ht : w.tail.length ≤ w.length := by simp
  refine ⟨?_, ?_, ?_⟩
  · exact (bl_le_of_lt a1).trans ht
  · exact ((bl_le_of_lt b1).trans a2).trans ht
  · exact (b2.trans a2).trans ht
def rrStep (st : List (Bool × ℕ × ℕ) × List Bool) : List (Bool × ℕ × ℕ) × List Bool :=
  let r := readRat st.2
  (st.1 ++ [r.1], r.2)
lemma readRats_eq (k : ℕ) (w : List Bool) : readRats k w = rrStep^[k] ([], w) := rfl
abbrev RRE : List (Bool × ℕ × ℕ) × List Bool ↪ List Bool := encPair (encList RE) encBits
theorem rrStep_pt : ComputableTidilyInPolyTime rrStep RRE RRE := by
  have h := readRat_pt
  unfold rrStep
  fun_prop
lemma RE_len_le (e : Bool × ℕ × ℕ) (L : ℕ) (h1 : e.2.1.bits.length ≤ L) (h2 : e.2.2.bits.length ≤ L) :
    (RE e).length ≤ 3 * L + 4 := by
  simp only [RE, length_encPair, encBool_apply, encNat_apply, List.length_cons, List.length_nil]
  omega
lemma encList_len_le {α : Type} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ e ∈ l, (enc e).length ≤ B) : (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a (by simp)
    have := ih (fun e he => h e (by simp [he]))
    nlinarith
theorem readRats_iter_pt {count : List Bool → ℕ} {start : List Bool → List Bool}
    (hc : ComputableTidilyInPolyTime count encBits encUnary)
    (hs : ComputableTidilyInPolyTime start encBits encBits)
    (hcle : ∀ w, count w ≤ w.length) (hsle : ∀ w, (start w).length ≤ w.length) :
    ComputableTidilyInPolyTime (fun w => readRats (count w) (start w)) encBits RRE := by
  have h := iterate_spec (encIn := encBits) (encState := RRE) (count := count)
    (init := fun w => (([] : List (Bool × ℕ × ℕ)), start w)) (step := rrStep) hc (by fun_prop) rrStep_pt
    (fun w i st => st.2.length ≤ w.length ∧ st.1.length ≤ i ∧
      ∀ e ∈ st.1, e.2.1.bits.length ≤ w.length ∧ e.2.2.bits.length ≤ w.length)
    (fun w => ⟨hsle w, by simp, by simp⟩)
    (fun w i st _ hst => by
      obtain ⟨h1, h2, h3⟩ := hst
      obtain ⟨r1, r2, r3⟩ := readRat_bound st.2
      refine ⟨r3.trans h1, by simp [rrStep]; omega, ?_⟩
      intro e he
      simp only [rrStep, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact h3 e he
      · exact ⟨r1.trans h1, r2.trans h1⟩)
    (size := fun w => 2 * (w.length * (6 * w.length + 9)) + 1 + w.length)
    (by
      apply PolyBounded.add (PolyBounded.add (PolyBounded.mul (PolyBounded.const 2)
        (PolyBounded.mul (by simpa using PolyBounded.self) (PolyBounded.add (PolyBounded.mul
          (PolyBounded.const 6) (by simpa using PolyBounded.self)) (PolyBounded.const 9))))
        (PolyBounded.const 1)) (by simpa using PolyBounded.self))
    (fun w i st hi hst => by
      obtain ⟨h1, h2, h3⟩ := hst
      have hl := encList_len_le RE st.1 (3 * w.length + 4)
        (fun e he => RE_len_le e w.length (h3 e he).1 (h3 e he).2)
      have hlen : st.1.length ≤ w.length := h2.trans (hi.trans (hcle w))
      simp only [RRE, length_encPair, encBits, Function.Embedding.refl_apply]
      have : st.1.length * (2 * (3 * w.length + 4) + 1) ≤ w.length * (6 * w.length + 9) := by
        have := Nat.mul_le_mul_right (2 * (3 * w.length + 4) + 1) hlen
        nlinarith
      omega)
  simpa [readRats_eq] using h.1
@[fun_prop]
theorem div_pt' {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a encIn encNat) (hb : ComputableTidilyInPolyTime b encIn encNat) :
    ComputableTidilyInPolyTime (fun x => a x / b x) encIn encNat :=
  (Turing.MultiTapeTM.ComputableInPolyTime.binary_div).tidy.comp (ha.prod hb)
theorem natProd_pt : ComputableTidilyInPolyTime (fun l : List ℕ => l.prod) (encList encNat) encNat := by
  have h := intBin_natAbs.comp (intBin_prod.comp
    (ComputableTidilyInPolyTime.map (encA := encNat) (encB := encIntBin) intBin_natCast))
  convert h using 1
  funext l
  simp only [Function.comp_apply]
  rw [show (List.map (fun n : ℕ => (n : ℤ)) l) = List.map Nat.cast l from rfl, ← Nat.cast_list_prod,
    Int.natAbs_natCast]
@[fun_prop]
theorem natProd_pt' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableTidilyInPolyTime l encIn (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => (l x).prod) encIn encNat := natProd_pt.comp hl
@[fun_prop]
theorem minU' {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a encIn encUnary) (hb : ComputableTidilyInPolyTime b encIn encNat) :
    ComputableTidilyInPolyTime (fun x => min (a x) (b x)) encIn encUnary :=
  (Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary).tidy.comp (ha.prod hb)
def pn (w : List Bool) : ℕ := min (readNat w).1 w.length
def pm (w : List Bool) : ℕ := min (readNat (readNat w).2).1 w.length
def pR3 (w : List Bool) : List (Bool × ℕ × ℕ) × List Bool :=
  readRats (min ((pn w + pm w) * (pn w + pm w)) w.length) (readNat (readNat w).2).2
theorem pn_pt : ComputableTidilyInPolyTime pn encBits encUnary := by
  have h := readNat_pt
  have h2 : ComputableTidilyInPolyTime (fun w : List Bool => min w.length (readNat w).1) encBits encUnary := by
    fun_prop
  convert h2 using 1; funext w; simp [pn, min_comm]
theorem pm_pt : ComputableTidilyInPolyTime pm encBits encUnary := by
  have h := readNat_pt
  have h2 : ComputableTidilyInPolyTime (fun w : List Bool => min w.length (readNat (readNat w).2).1) encBits encUnary := by
    fun_prop
  convert h2 using 1; funext w; simp [pm, min_comm]
theorem pR3_pt : ComputableTidilyInPolyTime pR3 encBits RRE := by
  have h := readNat_pt
  have hn := pn_pt
  have hm := pm_pt
  have hc : ComputableTidilyInPolyTime (fun w : List Bool => min w.length ((pn w + pm w) * (pn w + pm w)))
      encBits encUnary := by
    apply minU'
    · fun_prop
    · apply unary_to_binary.comp
      fun_prop
  have := readRats_iter_pt (count := fun w => min w.length ((pn w + pm w) * (pn w + pm w)))
    (start := fun w => (readNat (readNat w).2).2) hc (by fun_prop) (fun w => Nat.min_le_left _ _)
    (fun w => ((readNat_bound _).2.trans (readNat_bound _).2))
  convert this using 1; funext w; simp [pR3, min_comm]
def pTab (w : List Bool) : List (Bool × ℕ × ℕ) := (pR3 w).1
def pFr (w : List Bool) : Bool × ℕ × ℕ := (readRat (pR3 w).2).1
def pL (w : List Bool) : ℕ := ((pTab w).map fun q => q.2.2).prod * (pFr w).2.2
def pEntry (w : List Bool) (j i : ℕ) : ℕ :=
  ((pTab w).getD (j * (pn w + pm w) + (pn w + i)) (false, 0, 1)).2.1 *
    (pL w / ((pTab w).getD (j * (pn w + pm w) + (pn w + i)) (false, 0, 1)).2.2)
def pDist (w : List Bool) : List ℕ :=
  (List.range (pn w)).flatMap fun j => (List.range (pm w)).map fun i => pEntry w j i
theorem parseInput_eq (w : List Bool) :
    parseInput w = (pn w, pm w, pDist w, (pFr w).2.1 * (pL w / (pFr w).2.2)) := rfl
attribute [local irreducible] pn pm pR3
theorem pTab_pt : ComputableTidilyInPolyTime pTab encBits (encList RE) :=
  (fst _ _).comp pR3_pt
theorem pFr_pt : ComputableTidilyInPolyTime pFr encBits RE :=
  (fst _ _).comp (readRat_pt.comp ((snd _ _).comp pR3_pt))
attribute [local irreducible] pTab pFr
theorem pL_pt : ComputableTidilyInPolyTime pL encBits encNat := by
  have h1 : ComputableTidilyInPolyTime (fun w => ((pTab w).map fun q => q.2.2).prod) encBits encNat :=
    natProd_pt.comp ((ComputableTidilyInPolyTime.map (encA := RE) (encB := encNat)
      ((snd _ _).comp (snd _ _))).comp pTab_pt)
  have h2 : ComputableTidilyInPolyTime (fun w => (pFr w).2.2) encBits encNat :=
    (snd _ _).comp ((snd _ _).comp pFr_pt)
  exact binary_mul.comp (h1.prod h2)
attribute [local irreducible] pL
theorem pEntry_pt : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => pEntry p.1 p.2.1 p.2.2)
    (encPair encBits (encPair encUnary encUnary)) encNat := by
  let E := encPair encBits (encPair encUnary encUnary)
  have h1 : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => p.1) E encBits := fst _ _
  have hn : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => pn p.1) E encUnary := pn_pt.comp h1
  have hm : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => pm p.1) E encUnary := pm_pt.comp h1
  have hj : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => p.2.1) E encUnary :=
    (fst _ _).comp (snd _ _)
  have hi : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => p.2.2) E encUnary :=
    (snd _ _).comp (snd _ _)
  have hnm : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => pn p.1 + pm p.1) E encUnary :=
    unary_add.comp (hn.prod hm)
  have hjn : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => p.2.1 * (pn p.1 + pm p.1)) E encUnary :=
    unary_mul.comp (hj.prod hnm)
  have hni : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => pn p.1 + p.2.2) E encUnary :=
    unary_add.comp (hn.prod hi)
  have hidx : ComputableTidilyInPolyTime
      (fun p : List Bool × ℕ × ℕ => p.2.1 * (pn p.1 + pm p.1) + (pn p.1 + p.2.2)) E encUnary :=
    unary_add.comp (hjn.prod hni)
  have htab : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => pTab p.1) E (encList RE) :=
    pTab_pt.comp h1
  have hq : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ =>
      (pTab p.1).getD (p.2.1 * (pn p.1 + pm p.1) + (pn p.1 + p.2.2)) (false, 0, 1)) E RE :=
    (listGetD (encA := RE) (encL := encList RE) (false, 0, 1)).comp (htab.prod hidx)
  have hL : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ => pL p.1) E encNat := pL_pt.comp h1
  have ha : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ =>
      ((pTab p.1).getD (p.2.1 * (pn p.1 + pm p.1) + (pn p.1 + p.2.2)) (false, 0, 1)).2.1) E encNat :=
    (fst _ _).comp ((snd _ _).comp hq)
  have hd : ComputableTidilyInPolyTime (fun p : List Bool × ℕ × ℕ =>
      ((pTab p.1).getD (p.2.1 * (pn p.1 + pm p.1) + (pn p.1 + p.2.2)) (false, 0, 1)).2.2) E encNat :=
    (snd _ _).comp ((snd _ _).comp hq)
  have := binary_mul.comp (ha.prod (div_pt' hL hd))
  convert this using 1
  funext p; simp only [Function.comp_apply]; rfl
attribute [local irreducible] pEntry
theorem pDist_pt : ComputableTidilyInPolyTime pDist encBits (encList encNat) := by
  have he := pEntry_pt
  have hr : ComputableTidilyInPolyTime (fun w : List Bool => List.range (pn w)) encBits (encList encUnary) :=
    range.comp pn_pt
  have hin : ComputableTidilyInPolyTime (fun p : List Bool × ℕ => (List.range (pm p.1)).map fun i => pEntry p.1 p.2 i)
      (encPair encBits encUnary) (encList encNat) := by
    apply mapWithInput (encA := encUnary)
    · exact range.comp (pm_pt.comp (fst _ _))
    · exact he.comp (((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  exact flatMapWithInput (encA := encUnary) hr hin
abbrev T4E : ℕ × ℕ × List ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encNat) encNat))
theorem initMS_pt (a b Kc : ℕ) :
    ComputableTidilyInPolyTime (fun t : ℕ × ℕ × List ℕ × ℕ => initMS a b Kc t.1 t.2.1 t.2.2.1 t.2.2.2)
      T4E msEnc := by
  have hsz := (Turing.MultiTapeTM.ComputableInPolyTime.binary_size).tidy
  have hm : ComputableTidilyInPolyTime (fun t : ℕ × ℕ × List ℕ × ℕ => t.2.1) T4E encUnary :=
    (fst _ _).comp (snd _ _)
  have hmb : ComputableTidilyInPolyTime (fun t : ℕ × ℕ × List ℕ × ℕ => t.2.1) T4E encNat :=
    unary_to_binary.comp hm
  have hS : ComputableTidilyInPolyTime
      (fun t : ℕ × ℕ × List ℕ × ℕ => 2 * (b * t.2.2.1.sum + a * t.2.2.2 * t.2.1) + 1) T4E encNat := by
    fun_prop
  have hK : ComputableTidilyInPolyTime (fun t : ℕ × ℕ × List ℕ × ℕ => Kc * (t.2.1 + 1)) T4E encNat := by
    fun_prop
  have hN : ComputableTidilyInPolyTime (fun t : ℕ × ℕ × List ℕ × ℕ =>
      Kc * (t.2.1 + 1) * (Nat.size (2 * (b * t.2.2.1.sum + a * t.2.2.2 * t.2.1) + 1) + 1) + 2) T4E encNat := by
    have hs2 : ComputableTidilyInPolyTime (fun t : ℕ × ℕ × List ℕ × ℕ =>
        Nat.size (2 * (b * t.2.2.1.sum + a * t.2.2.2 * t.2.1) + 1)) T4E encNat :=
      unary_to_binary.comp (hsz.comp hS)
    fun_prop
  unfold initMS msEnc parEnc ctlEnc curEnc candEnc
  dsimp only
  fun_prop
theorem parseInput_pt : ComputableTidilyInPolyTime parseInput encBits T4E := by
  have h : ComputableTidilyInPolyTime (fun w => (pn w, pm w, pDist w, (pFr w).2.1 * (pL w / (pFr w).2.2)))
      encBits T4E := by
    have h1 := pn_pt; have h2 := pm_pt; have h3 := pDist_pt
    have h4 : ComputableTidilyInPolyTime (fun w => (pFr w).2.1 * (pL w / (pFr w).2.2)) encBits encNat :=
      binary_mul.comp (((fst _ _).comp ((snd _ _).comp pFr_pt)).prod
        (div_pt' pL_pt ((snd _ _).comp ((snd _ _).comp pFr_pt))))
    exact h1.prod (h2.prod (h3.prod h4))
  convert h using 1
  funext w; exact parseInput_eq w
theorem initFromInput_pt (a b Kc : ℕ) :
    ComputableTidilyInPolyTime (initFromInput a b Kc) encBits msEnc :=
  (initMS_pt a b Kc).comp parseInput_pt
end FacilityIncompatibilities.UniformMatroid.LS.PPC
namespace FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM
theorem initFromInput_poly (a b Kc : ℕ) :
    ComputableTidilyInPolyTime (initFromInput a b Kc) encBits msEnc :=
  PPC.initFromInput_pt a b Kc
end FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution (a b Kc : ℕ) :
    ComputableTidilyInPolyTime (initFromInput a b Kc) encBits msEnc := by
  apply FacilityIncompatibilities.UniformMatroid.LS.initFromInput_poly <;> assumption
