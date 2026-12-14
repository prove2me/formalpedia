-- Prove2me | solution 1 for TCS7167PackedSubsetSum.adaptive_linear_recovery_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:07:55.049115+00:00
-- url     : https://prove2.me/submissions/0aa03844-a039-4a6c-8c05-0c0e99fb889b

import Definitions.hex_cf.hex_8d.Def_TCS7167_ModularQueries
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.SpecificLimits.Normed

namespace TCS7167LinearObservations
open Atlas500.B TCS7167PackedSubsetSum
open scoped BigOperators

variable {n m q : ℕ} [NeZero m]

def form (x : Cube n) : W n m →+ R m where
  toFun a := value a x
  map_zero' := by simp [value]
  map_add' a b := by
    simp only [value,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro i _; cases x i <;> simp

def parity (m : ℕ) [NeZero m] : R m →+* ZMod 2 :=
  ZMod.castHom (by exact dvd_pow_self 2 (NeZero.ne m)) _

private theorem parity_char_inj :
    Function.Injective (fun x : Cube n => (parity m).toAddMonoidHom.comp (form x)) := by
  intro x y h
  funext i
  let a : W n m := Pi.single i 1
  have ev (s : Cube n) : form s a = if s i then 1 else 0 := by
    classical
    change (∑ j, if s j then a j else 0) = _
    rw [Finset.sum_eq_single i]
    · simp [a]
    · intro j _ hji; simp [a, Pi.single_eq_of_ne hji]
    · simp
  have he := DFunLike.congr_fun h a
  change parity m (form x a) = parity m (form y a) at he
  rw [ev,ev] at he
  cases hx : x i <;> cases hy : y i <;> simp_all

private theorem unit_of_parity {v : R m} (h : parity m v ≠ 0) : IsUnit v := by
  have ho : ¬ 2 ∣ v.val := by
    intro he
    exact h (by simpa only [parity,ZMod.castHom_apply,ZMod.cast_eq_val] using
      (ZMod.natCast_eq_zero_iff _ _).mpr he)
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right m
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime v.val (2^m)).mpr hc

def bad (A : W n m →+ W q m) (x : Cube n) : Prop :=
  ∀ v : A.ker, parity m (form x v.val) = 0

theorem onto_of_good (A : W n m →+ W q m) (x : Cube n) (h : ¬bad A x) :
    Function.Surjective ((form x).comp A.ker.subtype) := by
  classical
  obtain ⟨v,hv⟩ : ∃ v : A.ker, parity m (form x v.val) ≠ 0 := by simpa [bad] using h
  let H := (form x).comp A.ker.subtype
  have hu : IsUnit (H v) := unit_of_parity hv
  intro y
  refine ⟨(y * (H v)⁻¹).val • v, ?_⟩
  change H (_ • v) = y
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
  obtain ⟨u,hu'⟩ := hu
  rw [mul_assoc,mul_comm (H v)⁻¹ (H v),ZMod.mul_inv_of_unit _ ⟨u,hu'⟩,mul_one]

omit [NeZero m] in
/-- An image of q modular observations has at most 2^q distinct parity
characters, including the trivial character. -/
private theorem quotient_double_card (A : W n m →+ W q m) :
    Nat.card (A.range ⧸ (nsmulAddMonoidHom (α := A.range) 2).range) ≤ 2^q := by
  let G := A.range
  let d := nsmulAddMonoidHom (α := G) 2
  have hk := d.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange d).toEquiv] at hk
  have hr := d.range.card_eq_card_quotient_mul_card_addSubgroup
  have he : Nat.card (G ⧸ d.range) = Nat.card d.ker := by
    have hp : 0 < Nat.card d.range := Nat.card_pos
    nlinarith [hr,hk]
  rw [he]
  let D := nsmulAddMonoidHom (α := R m) 2
  let send (v : d.ker) (i : Fin q) : D.ker :=
    ⟨v.val.val i, by
      have hz := congrArg (fun u : G => u.val i) (show d v.val = 0 from v.property)
      exact hz⟩
  have hi : Function.Injective send := by
    intro a b hab; apply Subtype.ext; apply Subtype.ext; funext i
    exact congrArg Subtype.val (congrFun hab i)
  have h := Nat.card_le_card_of_injective send hi
  have hc : Nat.card D.ker ≤ 2 := by
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker]; exact Nat.gcd_le_right _ (by decide)
  simpa only [Nat.card_fun,Nat.card_fin] using h.trans
    (by rw [Nat.card_fun,Nat.card_fin]; exact Nat.pow_le_pow_left hc _)

theorem bad_count (A : W n m →+ W q m) :
    Nat.card {x : Cube n // bad A x} ≤ 2^q := by
  classical
  let d := nsmulAddMonoidHom (α := A.range) 2
  let Q := A.range ⧸ d.range
  let f : W n m →+ Q := (QuotientAddGroup.mk' d.range).comp A.rangeRestrict
  let χ (x : Cube n) := (parity m).toAddMonoidHom.comp (form x)
  have hker (x : {x : Cube n // bad A x}) : f.ker ≤ (χ x.val).ker := by
    intro a ha
    have hz : (A.rangeRestrict a : Q) = 0 := ha
    obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    obtain ⟨v,rfl⟩ := A.rangeRestrict_surjective b
    have hd : a - 2 • v ∈ A.ker := by
      change A (a-2 • v) = 0
      rw [map_sub,map_nsmul,sub_eq_zero]
      exact (congrArg Subtype.val hb).symm
    have hx := x.property ⟨_,hd⟩
    change χ x.val (a-2 • v) = 0 at hx
    change χ x.val a = 0
    rw [map_sub,map_nsmul] at hx
    simpa only [two_nsmul,← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul,sub_zero] using hx
  let lift (x : {x : Cube n // bad A x}) := QuotientAddGroup.lift f.ker (χ x.val) (hker x)
  let encode (x : {x : Cube n // bad A x}) : AddChar (W n m ⧸ f.ker) ℂ :=
    ZMod.stdAddChar.compAddMonoidHom (lift x)
  have hi : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    apply parity_char_inj (m := m)
    apply DFunLike.ext
    intro a
    exact ZMod.injective_stdAddChar (DFunLike.congr_fun hxy ((QuotientAddGroup.mk' f.ker) a))
  calc
    _ ≤ Nat.card (AddChar (W n m ⧸ f.ker) ℂ) := Nat.card_le_card_of_injective _ hi
    _ ≤ Nat.card (W n m ⧸ f.ker) := by
      let _ := Fintype.ofFinite (W n m ⧸ f.ker)
      simpa only [Nat.card_eq_fintype_card] using AddChar.card_addChar_le (W n m ⧸ f.ker) ℂ
    _ = Nat.card f.range := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
    _ ≤ Nat.card Q := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ _ := quotient_double_card A

end TCS7167LinearObservations

namespace TCS7167PackedSubsetSum
open Atlas500.B
open scoped BigOperators
variable {n : ℕ} {R : Type} [AddCommGroup R] [Fintype R] [DecidableEq R]

def collisions (x z : Cube n) : Finset (Fin n → R) :=
  Finset.univ.filter fun a => value a x = value a z

omit [Fintype R] [DecidableEq R] in
/-- All nonpivot coordinates of a collision determine its pivot coordinate. -/
private theorem pivot_unique {x z : Cube n} {i : Fin n} (hi : x i ≠ z i)
    {a b : Fin n → R} (ha : value a x = value a z) (hb : value b x = value b z)
    (h : ∀ j, j ≠ i → a j = b j) : a i = b i := by
  let rest := fun (c : Fin n → R) (s : Cube n) =>
    ∑ j ∈ Finset.univ.erase i, if s j then c j else 0
  have expand (c : Fin n → R) (s : Cube n) :
      value c s = rest c s + (if s i then c i else 0) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have same (s : Cube n) : rest a s = rest b s :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
  simp only [expand, same] at ha hb
  cases hx : x i <;> cases hz : z i <;> simp_all
  exact add_left_cancel (ha.trans hb.symm)

theorem pair_collision_count {x z : Cube n} (hne : x ≠ z) :
    (collisions (R := R) x z).card * Fintype.card R ≤ Fintype.card (Fin n → R) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
    by_contra! h
    exact hne (funext h)
  let C := collisions (R := R) x z
  let encode (p : C × R) := Function.update (p.1.val) i p.2
  have inj : Function.Injective encode := by
    rintro ⟨a,u⟩ ⟨b,v⟩ he
    have huv : u = v := by simpa [encode] using congrFun he i
    have hrest (j : Fin n) (hj : j ≠ i) : a.val j = b.val j := by
      simpa [encode, Function.update_of_ne hj] using congrFun he j
    have hp := pivot_unique hi (Finset.mem_filter.mp a.property).2
      (Finset.mem_filter.mp b.property).2 hrest
    have hab : a = b := Subtype.ext (funext fun j => by
      by_cases hj : j = i
      · simpa [hj] using hp
      · exact hrest j hj)
    cases hab
    cases huv
    rfl
  simpa [C] using Fintype.card_le_of_injective encode inj

/-- Weight vectors for which the fixed plant has another representation. -/
def ambiguous (x : Cube n) : Finset (Fin n → R) :=
  (Finset.univ.erase x).biUnion (collisions (R := R) x)

theorem ambiguity_count (x : Cube n) :
    (ambiguous (R := R) x).card * Fintype.card R ≤
      (2^n - 1) * Fintype.card (Fin n → R) := by
  let others := Finset.univ.erase x
  calc
    _ ≤ (∑ z ∈ others, (collisions (R := R) x z).card) * Fintype.card R :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = _ := Finset.sum_mul ..
    _ ≤ ∑ _z ∈ others, Fintype.card (Fin n → R) :=
      Finset.sum_le_sum fun z hz => pair_collision_count (Finset.mem_erase.mp hz).1.symm
    _ = _ := by simp [others, Finset.card_erase_of_mem]

/-- Applies pointwise to each choice of inverter coins and each fixed plant. -/
theorem different_preimage_is_ambiguous {a : Fin n → R} {x z : Cube n}
    (hz : value a z = value a x) (hne : z ≠ x) : a ∈ ambiguous x :=
  Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.symm⟩⟩

/-- With n+s bits per weight the probability of ambiguity is at most 2⁻ˢ. -/
theorem ambiguity_fraction (n s : ℕ) (x : Cube n) :
    let R := ZMod (2^(n+s))
    ((ambiguous (R := R) x).card : ℝ) / Fintype.card (Fin n → R) ≤ 1 / (2:ℝ)^s := by
  dsimp only
  have h := ambiguity_count (R := ZMod (2^(n+s))) x
  rw [ZMod.card] at h
  have h' := h.trans (Nat.mul_le_mul_right _ (Nat.sub_le (2^n) 1))
  conv_lhs at h' => rhs; rw [pow_add]
  have hc : (ambiguous (R := ZMod (2^(n+s))) x).card * 2^s ≤
      Fintype.card (Fin n → ZMod (2^(n+s))) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^n)
    simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using h'
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos)
    (by positivity : 0 < (2:ℝ)^s)).mpr
  simpa only [one_mul] using (show ((ambiguous (R := ZMod (2^(n+s))) x).card : ℝ) * 2^s ≤
      Fintype.card (Fin n → ZMod (2^(n+s))) by exact_mod_cast hc)

end TCS7167PackedSubsetSum

namespace TCS7167PackedSubsetSum
open Atlas500.B
private theorem next_budget (N : ℕ) : N < budget (level N + 1) := by
  by_contra! h
  have hh : level N + 1 ≤ budget (level N + 1) := by
    unfold budget items
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_add_right _ _)
  exact Nat.findGreatest_is_greatest (P := fun j => budget j ≤ N)
    (Nat.lt_succ_self (level N)) (hh.trans h) h

private theorem budget_poly (k : ℕ) (hk : 4 ≤ k) : budget (k+1) ≤ k^8 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [budget, items, width]
  ring_nf
  omega

theorem level_loss_negligible : negligible (fun N => 1 / (2:ℝ)^level N) := by
  intro d _
  obtain ⟨K,hK⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt (8*d)
    (by norm_num : (1:ℝ)<2)).eventually_lt_const (by norm_num : (0:ℝ)<1)).exists_forall_of_atTop
  let L := max 4 K
  refine ⟨max L (budget L), fun N hN => ?_⟩
  have hL : L ≤ level N := Nat.le_findGreatest (P := fun j => budget j ≤ N)
    ((le_max_left ..).trans hN) ((le_max_right ..).trans hN)
  have h4 : 4 ≤ level N := (le_max_left ..).trans hL
  have hN' : (N:ℝ) ≤ (level N : ℝ)^8 := by
    exact_mod_cast (next_budget N).le.trans (budget_poly _ h4)
  have hpow := (div_lt_iff₀ (by positivity : (0:ℝ)<2^level N)).mp
    (hK (level N) ((le_max_right ..).trans hL))
  have hpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by dsimp [L] at hN; omega)
  apply one_div_le_one_div_of_le (pow_pos hpos d)
  calc
    (N:ℝ)^d ≤ ((level N : ℝ)^8)^d := pow_le_pow_left₀ (by positivity) hN' _
    _ = _ := (pow_mul ..).symm
    _ ≤ _ := by simpa using hpow.le

end TCS7167PackedSubsetSum

namespace TCS7167LinearObservations
open Atlas500.B TCS7167PackedSubsetSum
open scoped BigOperators
variable {n m q : ℕ} [NeZero m]

/-- In a transcript fiber each nonexceptional selector takes each target equally often. -/
private theorem fiber_uniform (C : Finset (W n m)) (A : W n m →+ W q m)
    (anchor : W n m) (hc : ∀ a, a ∈ C ↔ A a = A anchor)
    (x : Cube n) (hx : ¬ bad A x) (t : R m) :
    Fintype.card (R m) * (C.filter (fun a => form x a = t)).card = C.card := by
  classical
  have same (u : R m) :
      (C.filter (fun a => form x a = u)).card = (C.filter (fun a => form x a = t)).card := by
    obtain ⟨v,hv⟩ := onto_of_good A x hx (t-u)
    change form x v.val = t-u at hv
    have hz : A v.val = 0 := v.property
    apply Finset.card_nbij' (fun a => a+v.val) (fun a => a-v.val)
    · intro a ha
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(hc _).mpr (by rw [map_add,hz,add_zero,(hc _).mp ha]),
        by rw [map_add,he,hv]; abel⟩
    · intro a ha
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(hc _).mpr (by rw [map_sub,hz,sub_zero,(hc _).mp ha]),
        by rw [map_sub,he,hv]; abel⟩
    · intro a _; simp
    · intro a _; simp
  have total := Finset.sum_card_fiberwise_eq_card_filter C Finset.univ (form x)
  calc
    _ = ∑ _u : R m, (C.filter (fun a => form x a = t)).card := by simp
    _ = ∑ u : R m, (C.filter (fun a => form x a = u)).card := Finset.sum_congr rfl fun u _ => (same u).symm
    _ = _ := by simpa using total

/-- Lower-bound the number of failures in one leaf. Exceptions, and the one
selector returned by the decoder, are charged their entire fiber. -/
private theorem leaf_bound (C : Finset (W n m)) (A : W n m →+ W q m) (anchor : W n m)
    (hc : ∀ a, a ∈ C ↔ A a = A anchor) (d : Cube n) (t : R m) :
    Fintype.card (Cube n) * C.card ≤ (2^q+1)*C.card + Fintype.card (R m) *
      ∑ x : Cube n, ∑ a ∈ C, if form x a = t then (if d = x then 0 else 1) else 0 := by
  classical
  let B := Finset.univ.filter (bad A)
  have hB : B.card ≤ 2^q := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,B] using bad_count A
  have point (x : Cube n) : C.card ≤ (if x ∈ B then C.card else 0) +
      (if d = x then C.card else 0) + Fintype.card (R m) *
      ∑ a ∈ C, if form x a = t then (if d = x then 0 else 1) else 0 := by
    by_cases h : x ∈ B
    · simp only [h,if_true]; omega
    by_cases he : d = x
    · simp [h,he]
    have hh : ¬bad A x := by simpa [B] using h
    simp only [h,he,if_false,zero_add,Finset.sum_boole,Nat.cast_id]
    exact (fiber_uniform C A anchor hc x hh t).ge
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  have hs : (∑ x : Cube n, if x ∈ B then C.card else 0) = B.card*C.card := by
    rw [← Finset.sum_filter]; simp
  rw [hs] at h
  exact h.trans (by rw [Nat.add_mul,one_mul]; gcongr)

omit [NeZero m] in
private theorem trace_linear {q : ℕ} (p : Policy n m q) (a : W n m) :
    ∃ A : W n m →+ W q m, ∀ b, p.trace b = p.trace a ↔ A b = A a := by
  induction p with
  | done => exact ⟨0,fun b => by simp [Policy.trace]⟩
  | ask read next ih =>
    obtain ⟨rest,hr⟩ := ih (read a)
    let A : W n m →+ W _ m := {
      toFun b := Fin.cons (read b) (rest b)
      map_zero' := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_add' b c := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    have hval (b : W n m) : A b = Fin.cons (read b) (rest b) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    refine ⟨A,fun b => ?_⟩
    simp only [Policy.trace,hval,Fin.cons_inj]
    by_cases he : read b = read a
    · simp [he,hr]
    · simp [he]


/-- Uniform weights and selector, with the full planted target available
before the first measurement. The decoder can use the entire transcript. -/
theorem adaptive_count (p : R m → Policy n m q) (decode : R m → W q m → Cube n) :
    (∑ x : Cube n, ∑ a : W n m,
      if decode (form x a) ((p (form x a)).trace a) = x then 1 else 0) ≤
      (2^q + 1) * Fintype.card (W n m) := by
  classical
  let C (t : R m) (y : W q m) := Finset.univ.filter (fun a => (p t).trace a = y)
  let miss (t : R m) (x : Cube n) (a : W n m) : ℕ :=
    if form x a = t then (if decode t ((p t).trace a) = x then 0 else 1) else 0
  have leaf (t : R m) (y : W q m) :
      Fintype.card (Cube n) * (C t y).card ≤ (2^q+1)*(C t y).card + Fintype.card (R m) *
        ∑ x : Cube n, ∑ a ∈ C t y, miss t x a := by
    by_cases he : (C t y).Nonempty
    · obtain ⟨a,ha⟩ := he
      have hy := (Finset.mem_filter.mp ha).2
      obtain ⟨A,hA⟩ := trace_linear (p t) a
      have hc (b : W n m) : b ∈ C t y ↔ A b = A a := by simp [C,← hy,hA]
      have h := leaf_bound (C t y) A a hc (decode t y) t
      convert h using 2
      apply congrArg (_ * ·)
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro b hb
      simp only [miss,(Finset.mem_filter.mp hb).2]
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have cc (t : R m) : ∑ y, (C t y).card = Fintype.card (W n m) := by
    simpa [C] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ ((p t).trace)
  have perTarget (t : R m) :
      Fintype.card (Cube n)*Fintype.card (W n m) ≤ (2^q+1)*Fintype.card (W n m) +
        Fintype.card (R m) * ∑ x : Cube n, ∑ a : W n m, miss t x a := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => leaf t y)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,cc] at h
    rw [Finset.sum_comm (f := fun y x => ∑ a ∈ C t y, miss t x a)] at h
    have flatten (x : Cube n) : (∑ y, ∑ a ∈ C t y, miss t x a) = ∑ a, miss t x a :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    simpa only [flatten] using h
  let wins (x : Cube n) (a : W n m) : ℕ :=
    if decode (form x a) ((p (form x a)).trace a) = x then 1 else 0
  have hfull : (∑ t, ∑ x, ∑ a, miss t x a) + (∑ x, ∑ a, wins x a) =
      Fintype.card (Cube n) * Fintype.card (W n m) := by
    rw [Finset.sum_comm (f := fun t x => ∑ a, miss t x a),← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : Cube n, ∑ _a : W n m, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        simp only [miss,Finset.sum_ite_eq,Finset.mem_univ,if_true,wins]
        split <;> decide
      _ = _ := by simp
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ => perTarget t)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum] at h
  rw [← Nat.mul_add] at h
  have h' := Nat.le_of_mul_le_mul_left h (Fintype.card_pos (α := R m))
  change (∑ x, ∑ a, wins x a) ≤ _
  omega

theorem adaptive_probability (p : R m → Policy n m q) (decode : R m → W q m → Cube n) :
    (avg fun x : Cube n => avg fun a : W n m =>
      indicator (decode (value a x) ((p (value a x)).trace a) = x)) ≤
      ((2:ℝ)^q + 1) / 2^n := by
  classical
  have hn : (Fintype.card (Cube n) : ℝ) = 2^n := by simp [Cube]
  unfold avg
  rw [hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr
  have h := adaptive_count p decode
  unfold indicator
  simp only [form,AddMonoidHom.coe_mk,ZeroHom.coe_mk] at h
  exact_mod_cast h

end TCS7167LinearObservations

namespace TCS7167LinearObservations
open Atlas500.B TCS7167PackedSubsetSum
open scoped BigOperators

private theorem average_exchange {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]; ring

private theorem average_bound {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ c) : avg f ≤ c := by
  calc
    _ ≤ avg (fun _ : X => c) := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)
    _ = _ := by simp [avg,nsmul_eq_mul,Fintype.card_ne_zero]

private theorem fixed_length (S : Sampler Word Word) (N : ℕ) (a : Weights (level N))
    (t : Residue (level N)) : randLen S id (challenge N a t) = randLen S id (challenge N 0 0) := by
  simp [randLen,challenge,tuple,frame,output,tag]

theorem atlas_query_bound (S : Sampler Word Word) (N q : ℕ) (h : UsesQueries S N q) :
    recovery S N ≤ ((2:ℝ)^q+1) / 2^items (level N) := by
  classical
  let L := randLen S id (challenge N 0 0)
  let hit := fun (x : Plant (level N)) (a : Weights (level N)) (r : Cube L) =>
    indicator (guess N (S.sample (challenge N a (value a x)) (List.ofFn r)) = x)
  have hp (x : Plant (level N)) (a : Weights (level N)) :
      mean S id (challenge N a (value a x)) (fun z => indicator (guess N z = x)) = avg (hit x a) := by
    unfold mean; rw [fixed_length]; simp [avg,dollars,Cube,hit,L]
  have he : recovery S N = avg (fun r => avg (fun x => avg (fun a => hit x a r))) := by
    change (avg fun x => avg fun a => mean S id (challenge N a (value a x))
      (fun z => indicator (guess N z = x))) = _
    simp_rw [hp]
    conv_lhs => arg 1; ext x; rw [average_exchange (hit x)]
    rw [average_exchange]
  rw [he]
  apply average_bound
  intro r
  obtain ⟨p,dec,hd⟩ := h (List.ofFn r) (by simp [L])
  simp only [hit,hd]
  by_cases hk : width (level N) = 0
  · have hn : items (level N) = 0 := by unfold width at hk; omega
    conv_rhs => rw [hn,pow_zero,div_one]
    apply average_bound; intro x; apply average_bound; intro a
    unfold indicator; split <;> linarith [show (0:ℝ) ≤ 2^q by positivity]
  · have : NeZero (width (level N)) := ⟨hk⟩
    exact adaptive_probability p dec

private theorem negligible_double {f : ℕ → ℝ} (h : negligible f) :
    negligible (fun n => 2*f n) := by
  intro d hd
  obtain ⟨K,hK⟩ := h (d+1) (by omega)
  refine ⟨max 2 K,fun n hn => ?_⟩
  have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hpos : 0 < (n:ℝ)^d := pow_pos (by linarith) _
  have he : 2 * (1 / (n:ℝ)^(d+1)) ≤ 1 / (n:ℝ)^d := by
    rw [pow_succ]; field_simp; nlinarith
  exact (mul_le_mul_of_nonneg_left (hK n (by omega)) (by norm_num : (0:ℝ) ≤ 2)).trans he

theorem atlas_query_negligible (S : Sampler Word Word)
    (h : ∃ K, ∀ N ≥ K, UsesQueries S N (items (level N) - level N)) :
    negligible (recovery S) := by
  obtain ⟨K,hK⟩ := h
  intro d hd
  obtain ⟨J,hJ⟩ := negligible_double level_loss_negligible d hd
  refine ⟨max K J,fun N hn => ?_⟩
  let k := level N
  have hnk : k ≤ items k := Nat.le_self_pow (by decide : 2 ≠ 0) k
  have hp : (2:ℝ)^items k = 2^(items k-k)*2^k := by rw [← pow_add,Nat.sub_add_cancel hnk]
  have ho : 1 ≤ (2:ℝ)^(items k-k) := one_le_pow₀ (by norm_num)
  refine (atlas_query_bound S N _ (hK N (by omega))).trans (le_trans ?_ (hJ N (by omega)))
  change (2^(items k-k) + 1) / (2:ℝ)^items k ≤ 2 * (1/2^k)
  rw [hp]; field_simp; linarith

end TCS7167LinearObservations

namespace TCS7167LinearObservations
open Atlas500.B TCS7167PackedSubsetSum

private def sequence {n m : ℕ} : (q : ℕ) → (Fin q → W n m →+ R m) → Policy n m q
  | 0, _ => .done
  | q+1, reads => .ask (reads 0) (fun _ => sequence q (fun i => reads i.succ))

private theorem trace_sequence {n m : ℕ} (a : W n m) (q : ℕ) (reads : Fin q → W n m →+ R m) :
    (sequence q reads).trace a = fun i => reads i a := by
  induction q with
  | zero => exact Subsingleton.elim _ _
  | succ q ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (fun l => reads l.succ)) j

private noncomputable def search {q m : ℕ} (a : W q m) (t : R m) : Cube q := by
  classical
  exact if h : ∃ x, value a x = t then h.choose else fun _ => false

private theorem search_unique {q m : ℕ} (a : W q m) (x : Cube q) (h : a ∉ ambiguous x) :
    search a (value a x) = x := by
  have he : ∃ y, value a y = value a x := ⟨x,rfl⟩
  unfold search; rw [dif_pos he]
  by_contra hy
  exact h (different_preimage_is_ambiguous he.choose_spec hy)

private theorem blocks {X : Type} [Fintype X] (q h : ℕ) (f : (Fin (q+h) → X) → ℝ) :
    avg f = avg (fun a => avg (fun b => f (Fin.append a b))) := by
  let e := Fin.appendEquiv (α := X) q h
  unfold avg
  rw [← e.sum_comp, ← Fintype.card_congr e, Fintype.sum_prod_type, Fintype.card_prod]
  change (∑ a, ∑ b, f (Fin.append a b)) / _ = _
  simp only [Nat.cast_mul,div_eq_mul_inv,← Finset.sum_mul]
  ring

private theorem mean_const {X : Type} [Fintype X] [Nonempty X] (u : ℝ) :
    avg (fun _ : X => u) = u := by simp [avg,nsmul_eq_mul,Fintype.card_ne_zero]

private theorem mean_mono {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

private theorem one_minus_amb (q s : ℕ) (x : Cube q) :
    1-1/(2:ℝ)^s ≤ avg (fun a : W q (q+s) => indicator (a ∉ ambiguous x)) := by
  classical
  have he : avg (fun a : W q (q+s) => indicator (a ∉ ambiguous x)) =
      1 - ((ambiguous (R := R (q+s)) x).card : ℝ) / Fintype.card (W q (q+s)) := by
    have comp (a : W q (q+s)) : indicator (a ∉ ambiguous x) = 1 - indicator (a ∈ ambiguous x) := by
      unfold indicator; split_ifs <;> norm_num
    simp_rw [comp]
    unfold avg
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sub_div]
    rw [div_self (by exact_mod_cast Fintype.card_ne_zero)]
    congr 2
    unfold indicator
    convert Finset.sum_boole (R := ℝ) (fun a : W q (q+s) => a ∈ ambiguous x) Finset.univ using 1
    · apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ ambiguous x <;> simp [ha]
    · simp
  rw [he]; exact sub_le_sub_left (ambiguity_fraction q s x) 1

/-- Read q individual weights, search those q coordinates exhaustively,
and guess false for all h remaining coordinates. -/
theorem attainable (q h s : ℕ) :
    ∃ (p : Policy (q+h) (q+s) q) (dec : R (q+s) → W q (q+s) → Cube (q+h)),
      (1 - 1/(2:ℝ)^s)/2^h ≤ avg (fun x : Cube (q+h) => avg (fun a : W (q+h) (q+s) =>
        indicator (dec (value a x) (p.trace a) = x))) := by
  classical
  let reads := fun i : Fin q => Pi.evalAddMonoidHom (fun _ : Fin (q+h) => R (q+s)) (i.castAdd h)
  let p := sequence q reads
  let zeroBits : Cube h := fun _ => false
  let dec := fun (t : R (q+s)) (b : W q (q+s)) => Fin.append (search b t) zeroBits
  refine ⟨p,dec,?_⟩
  let hit := fun (x : Cube (q+h)) (a : W (q+h) (q+s)) => indicator (dec (value a x) (p.trace a) = x)
  have he (x : Cube q) (b : W q (q+s)) (c : W h (q+s)) (hu : b ∉ ambiguous x) :
      hit (Fin.append x zeroBits) (Fin.append b c) = 1 := by
    have ht : p.trace (Fin.append b c) = b := by
      rw [show p = sequence q reads by rfl,trace_sequence]; funext i; exact Fin.append_left b c i
    have hv : value (Fin.append b c) (Fin.append x zeroBits) = value b x := by
      unfold value; rw [Fin.sum_univ_add]; simp [zeroBits]
    simp [hit,ht,hv,dec,search_unique b x hu,indicator]
  have per (x : Cube q) (z : Cube h) :
      (if z = zeroBits then 1-1/(2:ℝ)^s else 0) ≤ avg (hit (Fin.append x z)) := by
    rw [blocks q h]
    by_cases hz : z = zeroBits
    · subst z
      rw [if_pos rfl]
      refine (one_minus_amb q s x).trans (mean_mono fun b => ?_)
      rw [← mean_const (X := W h (q+s)) (indicator (b ∉ ambiguous x))]
      apply mean_mono; intro c
      by_cases hu : b ∈ ambiguous x
      · simp only [indicator,hu,not_true_eq_false,if_false]
        unfold hit indicator; split <;> norm_num
      · rw [he _ _ _ hu]; simp [indicator,hu]
    · rw [if_neg hz,← mean_const (X := W q (q+s)) 0]
      apply mean_mono; intro b
      rw [← mean_const (X := W h (q+s)) 0]
      apply mean_mono; intro c; unfold hit indicator; split <;> norm_num
  change _ ≤ avg (fun x => avg (hit x))
  rw [blocks q h]
  have heq : avg (fun z : Cube h => if z = zeroBits then 1-1/(2:ℝ)^s else 0) =
      (1-1/(2:ℝ)^s)/2^h := by simp [avg,Cube]
  rw [← heq,← mean_const (X := Cube q) (avg (fun z : Cube h => if z = zeroBits then 1-1/(2:ℝ)^s else 0))]
  exact mean_mono fun x => mean_mono (per x)

end TCS7167LinearObservations

open Atlas500.B TCS7167PackedSubsetSum TCS7167LinearObservations

theorem solution :
  (∀ (S : Sampler Word Word) (N q : ℕ), UsesQueries S N q →
    recovery S N ≤ ((2:ℝ)^q + 1) / 2^items (level N)) ∧
  (∀ S : Sampler Word Word, (∃ K : ℕ, ∀ N ≥ K, UsesQueries S N (items (level N) - level N)) →
    negligible (recovery S)) ∧
  (∀ q h s : ℕ, ∃ (p : Policy (q+h) (q+s) q)
    (dec : R (q+s) → W q (q+s) → Cube (q+h)),
    (1-1/(2:ℝ)^s)/2^h ≤ avg (fun x : Cube (q+h) => avg (fun a : W (q+h) (q+s) =>
      indicator (dec (value a x) (p.trace a) = x)))) := ⟨atlas_query_bound,atlas_query_negligible,attainable⟩
