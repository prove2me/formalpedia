-- Prove2me | solution 1 for LinearSetReconciliation327.Main.predictTop_truePrefix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:32:14.146343+00:00
-- url     : https://prove2.me/submissions/c1b6e7b8-eb93-42a3-8abe-086f6a88d9c0

import Mathlib
import Definitions.hex_a5.hex_b6.Def_LinearSetReconciliation327_Main_TopLevel
import Definitions.hex_40.hex_62.Def_LinearSetReconciliation327_Main_Pinsketch
import Theorems.hex_76.hex_17.Thm_LinearSetReconciliation327_Main_proposition_2_1

/-! # Field infrastructure for the top layer: `GF(2^w)`, bit encodings, addresses, units, and the
candidate rule `TopParams.cand` as Pinsketch decoding. -/

open Finset

namespace LinearSetReconciliation327.Main.Z

open LinearSetReconciliation327.Main

/-! ## 1. The field `GF(2^w)` -/

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The Galois field with `2^w` elements. -/
abbrev GF (w : ℕ) : Type := GaloisField 2 w

noncomputable instance (w : ℕ) : Fintype (GF w) := Fintype.ofFinite _

noncomputable instance (w : ℕ) : DecidableEq (GF w) := Classical.decEq _

theorem GF_card {w : ℕ} (hw : w ≠ 0) : Fintype.card (GF w) = 2 ^ w := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 w hw

/-- A basis of `GF(2^w)` over `𝔽₂` indexed by `Fin w`. -/
noncomputable def gfBasis (w : ℕ) (hw : w ≠ 0) : Module.Basis (Fin w) (ZMod 2) (GF w) :=
  (Module.finBasis (ZMod 2) (GF w)).reindex (finCongr (GaloisField.finrank 2 hw))

/-! ## 2. Bit encodings -/

/-- Binary sums of bits are below `2^w`. -/
theorem bits_sum_lt (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w : ℕ) :
    ∑ k ∈ range w, f k * 2 ^ k < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ]
    have := hf w
    have : f w * 2 ^ w ≤ 2 ^ w := by nlinarith [Nat.one_le_two_pow (n := w)]
    omega

/-- Bit `k` of a binary sum of bits. -/
theorem bits_sum_bit (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w k : ℕ) (hk : k < w) :
    (∑ k' ∈ range w, f k' * 2 ^ k') / 2 ^ k % 2 = f k := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · have e : f w * 2 ^ w = 2 ^ k * (f w * 2 ^ (w - k)) := by
        rw [show w = k + (w - k) by omega, pow_add]; simp only [Nat.add_sub_cancel_left]; ring
      rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mod, ih hk]
      have : f w * 2 ^ (w - k) % 2 = 0 := by
        rw [Nat.mul_mod, show 2 ^ (w - k) % 2 = 0 from by
          rw [Nat.two_pow_mod_two_eq_zero]; omega]; simp
      rw [this, Nat.add_zero]
      have := hf k; omega
    · subst hk
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (bits_sum_lt f hf k), Nat.zero_add]
      have := hf k; omega

/-- `x % 2^w` is the binary sum of its low bits. -/
theorem mod_two_pow_eq_bits (a w : ℕ) : ∑ k ∈ range w, a / 2 ^ k % 2 * 2 ^ k = a % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]; ring

theorem zmod2_val_le (u : ZMod 2) : u.val ≤ 1 := by
  have := ZMod.val_lt u; omega

theorem zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u; decide

section Enc

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}

/-- The integer whose bit `k` is coordinate `k` of `z` in the basis `b`. -/
noncomputable def enc (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : ℕ :=
  ∑ k : Fin w, (b.repr z k).val * 2 ^ (k : ℕ)

/-- The field element whose coordinates are the low `w` bits of `a`. -/
noncomputable def dec (b : Module.Basis (Fin w) (ZMod 2) F) (a : ℕ) : F :=
  b.equivFun.symm (fun k => ((a / 2 ^ (k : ℕ) % 2 : ℕ) : ZMod 2))

/-- Coordinates as a function on `ℕ`. -/
noncomputable def coordN (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) (k : ℕ) : ℕ :=
  if h : k < w then (b.repr z ⟨k, h⟩).val else 0

theorem coordN_le (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) (k : ℕ) : coordN b z k ≤ 1 := by
  unfold coordN; split_ifs
  · exact zmod2_val_le _
  · exact Nat.zero_le _

theorem enc_eq_range (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) :
    enc b z = ∑ k ∈ range w, coordN b z k * 2 ^ k := by
  unfold enc
  rw [← Fin.sum_univ_eq_sum_range (fun k => coordN b z k * 2 ^ k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [coordN, k.isLt]

theorem enc_lt (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : enc b z < 2 ^ w := by
  rw [enc_eq_range]; exact bits_sum_lt _ (coordN_le b z) w

theorem enc_bit (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) (k : Fin w) :
    enc b z / 2 ^ (k : ℕ) % 2 = (b.repr z k).val := by
  rw [enc_eq_range, bits_sum_bit _ (coordN_le b z) w k k.isLt]; simp [coordN, k.isLt]

theorem enc_bit_ge (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) (k : ℕ) (hk : w ≤ k) :
    enc b z / 2 ^ k % 2 = 0 := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (enc_lt b z) (Nat.pow_le_pow_right (by norm_num) hk))]

theorem repr_dec (b : Module.Basis (Fin w) (ZMod 2) F) (a : ℕ) (k : Fin w) :
    b.repr (dec b a) k = ((a / 2 ^ (k : ℕ) % 2 : ℕ) : ZMod 2) := by
  unfold dec
  rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem enc_dec (b : Module.Basis (Fin w) (ZMod 2) F) (a : ℕ) (ha : a < 2 ^ w) :
    enc b (dec b a) = a := by
  unfold enc
  simp_rw [repr_dec]
  have h2 : ∀ k : Fin w, (((a / 2 ^ (k : ℕ) % 2 : ℕ) : ZMod 2)).val = a / 2 ^ (k : ℕ) % 2 := by
    intro k; rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))
  simp_rw [h2]
  rw [Fin.sum_univ_eq_sum_range (fun k => a / 2 ^ k % 2 * 2 ^ k), mod_two_pow_eq_bits,
    Nat.mod_eq_of_lt ha]

theorem dec_enc (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : dec b (enc b z) = z := by
  apply b.repr.injective; ext k
  rw [repr_dec, enc_bit]; exact ZMod.natCast_zmod_val _

theorem enc_injective (b : Module.Basis (Fin w) (ZMod 2) F) : Function.Injective (enc b) :=
  Function.LeftInverse.injective (dec_enc b)

theorem enc_zero (b : Module.Basis (Fin w) (ZMod 2) F) : enc b 0 = 0 := by
  simp [enc]

theorem enc_eq_zero_iff (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : enc b z = 0 ↔ z = 0 := by
  constructor
  · intro h; exact enc_injective b (h.trans (enc_zero b).symm)
  · rintro rfl; exact enc_zero b

theorem zmod2_add_val (u v : ZMod 2) : (u + v).val = (u.val + v.val) % 2 := by
  fin_cases u <;> fin_cases v <;> rfl

theorem enc_add (b : Module.Basis (Fin w) (ZMod 2) F) (x y : F) :
    enc b (x + y) = enc b x ^^^ enc b y := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hk : k < w
  · have e1 := enc_bit b (x + y) ⟨k, hk⟩
    have e2 := enc_bit b x ⟨k, hk⟩
    have e3 := enc_bit b y ⟨k, hk⟩
    simp only at e1 e2 e3
    rw [e1, e2, e3, map_add, Finsupp.add_apply, zmod2_add_val]
    have := zmod2_val_le (b.repr x ⟨k, hk⟩); have := zmod2_val_le (b.repr y ⟨k, hk⟩)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (zmod2_val_le (b.repr x ⟨k, hk⟩)) with h | h <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (zmod2_val_le (b.repr y ⟨k, hk⟩)) with h' | h' <;>
      simp [h, h']
  · push Not at hk
    rw [enc_bit_ge b _ k hk, enc_bit_ge b _ k hk, enc_bit_ge b _ k hk]; decide

end Enc

/-! ## 3. Addresses -/

section Addr

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}

/-- `ι(v) = dec(v+1)`: an injection of `[2^w - 1]` into the nonzero elements. -/
noncomputable def iota (b : Module.Basis (Fin w) (ZMod 2) F) (v : ℕ) : F := dec b (v + 1)

theorem enc_iota (b : Module.Basis (Fin w) (ZMod 2) F) (v : ℕ) (hv : v + 1 < 2 ^ w) :
    enc b (iota b v) = v + 1 := enc_dec b _ hv

theorem iota_ne_zero (b : Module.Basis (Fin w) (ZMod 2) F) (N : ℕ) (hN : N + 1 ≤ 2 ^ w) :
    ∀ v < N, iota b v ≠ 0 := by
  intro v hv h
  have := enc_iota b v (by omega)
  rw [h, enc_zero] at this; omega

theorem iota_injOn (b : Module.Basis (Fin w) (ZMod 2) F) (N : ℕ) (hN : N + 1 ≤ 2 ^ w) :
    Set.InjOn (iota b) (Set.Iio N) := by
  intro u hu v hv h
  simp only [Set.mem_Iio] at hu hv
  have h1 := enc_iota b u (by omega)
  have h2 := enc_iota b v (by omega)
  rw [h] at h1; omega

end Addr

theorem _root_.LinearSetReconciliation327.Main.TopParams.N_succ_le_two_pow_w (P : TopParams) : P.N + 1 ≤ 2 ^ P.w := by
  have hpos : (0 : ℝ) < (P.N : ℝ) + 1 := by positivity
  have h1 : lg ((P.N : ℝ) + 1) ≤ (P.w : ℝ) := Nat.le_ceil _
  have h2 : (P.N : ℝ) + 1 ≤ (2 : ℝ) ^ (P.w : ℝ) := by
    unfold lg at h1
    rwa [Real.logb_le_iff_le_rpow (by norm_num) hpos] at h1
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h2

theorem _root_.LinearSetReconciliation327.Main.TopParams.isAddress_iota (P : TopParams) {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (b : Module.Basis (Fin P.w) (ZMod 2) F) : P.IsAddress (iota b) :=
  ⟨iota_ne_zero b P.N P.N_succ_le_two_pow_w, iota_injOn b P.N P.N_succ_le_two_pow_w⟩

/-! ## 4. Units -/

section Units

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}

open Classical in
/-- `unitOf c = dec(c+1)` as a unit (junk `1` if it is zero). -/
noncomputable def unitOf (b : Module.Basis (Fin w) (ZMod 2) F) (c : ℕ) : Fˣ :=
  if h : dec b (c + 1) = 0 then 1 else Units.mk0 _ h

theorem unitOf_val (b : Module.Basis (Fin w) (ZMod 2) F) (c : ℕ) (hc : c + 1 < 2 ^ w) :
    (unitOf b c : F) = dec b (c + 1) := by
  have hne : dec b (c + 1) ≠ 0 := by
    intro h; have := enc_dec b (c + 1) hc; rw [h, enc_zero] at this; omega
  simp [unitOf, hne]

theorem enc_unitOf (b : Module.Basis (Fin w) (ZMod 2) F) (c : ℕ) (hc : c < 2 ^ w - 1) :
    enc b (unitOf b c : F) = c + 1 := by
  have hc' : c + 1 < 2 ^ w := by have := Nat.one_le_two_pow (n := w); omega
  rw [unitOf_val b c hc', enc_dec b _ hc']

theorem unitOf_injective (b : Module.Basis (Fin w) (ZMod 2) F) :
    Function.Injective (fun c : Fin (2 ^ w - 1) => unitOf b c.val) := by
  intro c c' h
  have h' := congrArg (fun u : Fˣ => enc b (u : F)) h
  simp only at h'
  rw [enc_unitOf b _ c.isLt, enc_unitOf b _ c'.isLt] at h'
  exact Fin.ext (by omega)

/-- The bijection `Fin (2^w - 1) ≃ Fˣ`. -/
noncomputable def unitEquiv [Fintype F] (b : Module.Basis (Fin w) (ZMod 2) F)
    (hcard : Fintype.card F = 2 ^ w) : Fin (2 ^ w - 1) ≃ Fˣ := by
  classical
  exact Equiv.ofBijective (fun c => unitOf b c.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨unitOf_injective b, by rw [Fintype.card_fin, Fintype.card_units, hcard]⟩)

theorem unitEquiv_apply [Fintype F] (b : Module.Basis (Fin w) (ZMod 2) F)
    (hcard : Fintype.card F = 2 ^ w) (c : Fin (2 ^ w - 1)) :
    unitEquiv b hcard c = unitOf b c.val := rfl

end Units

/-! ## 5. Word encoding -/

theorem _root_.LinearSetReconciliation327.Main.TopParams.repr_wordOf (P : TopParams) {F : Type} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (z : List (ZMod 2)) (a : ℕ) (k : Fin P.w) :
    b.repr (P.wordOf b z a) k = z.getD (a * P.w + k.val) 0 := by
  unfold TopParams.wordOf; rw [b.repr_sum_self]

theorem _root_.LinearSetReconciliation327.Main.TopParams.enc_wordOf (P : TopParams) {F : Type} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (z : List (ZMod 2)) (a : ℕ) :
    enc b (P.wordOf b z a) = ∑ k : Fin P.w, (z.getD (a * P.w + k.val) 0).val * 2 ^ (k : ℕ) := by
  unfold enc; simp_rw [P.repr_wordOf]

/-! ## 6. The candidate rule as Pinsketch decoding -/

/-- A row has at most `N = ⌈n/d⌉` positions. -/
theorem rowLen_le_N (P : TopParams) (hd : 1 ≤ P.d) (j : ℕ) : rowLen P.n P.d j ≤ P.N := by
  unfold rowLen TopParams.N
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  calc ((range P.n).filter fun p => p % P.d = j).card
      ≤ (range ⌈(P.n : ℝ) / P.d⌉₊).card := by
        apply card_le_card_of_injOn (fun p => p / P.d)
        · intro p hp
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hp ⊢
          apply Nat.lt_ceil.mpr
          rw [lt_div_iff₀ hdpos]
          have : p / P.d * P.d < P.n := lt_of_le_of_lt (Nat.div_mul_le_self p P.d) hp.1
          exact_mod_cast this
        · intro p hp q hq h
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hp hq h
          rw [← Nat.div_add_mod p P.d, ← Nat.div_add_mod q P.d, h, hp.2, hq.2]
    _ = _ := card_range _

section Cand

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

/-- The support of a binary vector on `[N]`, in `ℕ`. -/
def suppN {N : ℕ} (x : Fin N → ZMod 2) : Finset ℕ :=
  (univ.filter fun v => x v = 1).image Fin.val

/-- The indicator vector on `[N]` of a set of naturals. -/
def indN (N : ℕ) (S : Finset ℕ) : Fin N → ZMod 2 := fun v => if v.val ∈ S then 1 else 0

theorem mem_suppN {N : ℕ} (x : Fin N → ZMod 2) (v : Fin N) : v.val ∈ suppN x ↔ x v = 1 := by
  unfold suppN; simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, he⟩; rwa [Fin.ext he] at hu
  · intro h; exact ⟨v, h, rfl⟩

theorem suppN_subset {N : ℕ} (x : Fin N → ZMod 2) : suppN x ⊆ range N := by
  intro v hv; unfold suppN at hv; simp only [mem_image] at hv
  obtain ⟨u, _, rfl⟩ := hv; exact mem_range.mpr u.isLt

theorem card_suppN {N : ℕ} (x : Fin N → ZMod 2) :
    (suppN x).card = (univ.filter fun v => x v = 1).card :=
  card_image_of_injective _ Fin.val_injective

theorem suppN_indN {N : ℕ} (S : Finset ℕ) (hS : S ⊆ range N) : suppN (indN N S) = S := by
  ext v; unfold suppN indN; simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩; by_contra h; simp [h] at hu
  · intro hv; exact ⟨⟨v, mem_range.mp (hS hv)⟩, by simp [hv], rfl⟩

theorem suppN_injective {N : ℕ} : Function.Injective (suppN (N := N)) := by
  intro x x' h; funext v
  have h1 := mem_suppN x v; have h2 := mem_suppN x' v; rw [h] at h1
  rcases zmod2_cases (x v) with hx | hx <;> rcases zmod2_cases (x' v) with hx' | hx' <;>
    simp_all

theorem pinPower_eq_power {N : ℕ} (ι : ℕ → F) (a : ℕ) (x : Fin N → ZMod 2) :
    pinPower ι a x = TopParams.power ι a (suppN x) := by
  unfold pinPower TopParams.power suppN
  rw [sum_image (fun u _ v _ h => Fin.ext h), sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rcases zmod2_cases (x v) with h | h <;> simp [h]

theorem pinBits_injective {w t : ℕ} (b : Module.Basis (Fin w) (ZMod 2) F) (s s' : Fin t → F)
    (h : pinBits b s = pinBits b s') : s = s' := by
  funext j; apply b.repr.injective; ext k
  have := congrFun h (finProdFinEquiv (j, k))
  simpa [pinBits] using this

variable [Fintype F]

omit [Fintype F] in
/-- Light vectors are determined by their first `i` odd power sums (Pinsketch injectivity). -/
theorem power_unique (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F)
    (hι : P.IsAddress ι) (i : ℕ) (hi : i ≤ P.N) (S S' : Finset ℕ) (hS : S ⊆ range P.N)
    (hS' : S' ⊆ range P.N) (hc : S.card ≤ i) (hc' : S'.card ≤ i)
    (h : ∀ a < i, TopParams.power ι (2 * a + 1) S = TopParams.power ι (2 * a + 1) S') :
    S = S' := by
  by_cases hN : P.N = 0
  · rw [hN, range_zero, subset_empty] at hS hS'; rw [hS, hS']
  obtain ⟨_, _, _, _, _, _, hP⟩ := proposition_2_1
  have hinj := (hP P.N i (by omega) hi F P.w rfl b ι hι.1 hι.2).2.2.2.1
  have key := hinj (indN P.N S) (indN P.N S')
    (by rw [← card_suppN, suppN_indN S hS]; exact hc)
    (by rw [← card_suppN, suppN_indN S' hS']; exact hc')
    (by
      funext t; unfold pin
      rw [pinPower_eq_power, pinPower_eq_power, suppN_indN S hS, suppN_indN S' hS']
      exact h t t.isLt)
  have := congrArg suppN key
  rwa [suppN_indN S hS, suppN_indN S' hS'] at this

/-- The defining property of a candidate. -/
def CandPred (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (j : ℕ)
    (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range (rowLen P.n P.d j) ∧ S.card ≤ i ∧ ∀ a : Fin P.B, a.val < i →
    TopParams.power ι (2 * a.val + 1) S = ((α a)⁻¹ : Fˣ) * P.wordOf b z a.val

theorem head?_toList_eq_some_iff {β : Type} (T : Finset β) (hT : ∀ x ∈ T, ∀ y ∈ T, x = y)
    (S : β) : T.toList.head? = some S ↔ S ∈ T := by
  constructor
  · intro h
    exact mem_toList.mp (List.mem_of_mem_head? (Option.mem_def.mpr h))
  · intro h
    have : T = {S} := eq_singleton_iff_unique_mem.mpr ⟨h, fun x hx => hT x hx S h⟩
    rw [this, toList_singleton]; rfl

theorem candPred_unique (P : TopParams) (hd : 1 ≤ P.d) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ)
    (hi : i ≤ P.B) (S S' : Finset ℕ) (h1 : CandPred P b ι j α z i S)
    (h2 : CandPred P b ι j α z i S') : S = S' := by
  have hBN : P.B ≤ P.N := min_le_left _ _
  have hsub : range (rowLen P.n P.d j) ⊆ range P.N := range_subset_range.mpr (rowLen_le_N P hd j)
  refine power_unique P b ι hι i (hi.trans hBN) S S' (h1.1.trans hsub) (h2.1.trans hsub) h1.2.1
    h2.2.1 fun a ha => ?_
  have e1 := h1.2.2 ⟨a, lt_of_lt_of_le ha hi⟩ ha
  have e2 := h2.2.2 ⟨a, lt_of_lt_of_le ha hi⟩ ha
  exact e1.trans e2.symm

/-- `Cand_j(i) = some S` iff `S` is a candidate (the candidate is unique). -/
theorem cand_eq_some_iff (P : TopParams) (hd : 1 ≤ P.d) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ)
    (hi : i ≤ P.B) (S : Finset ℕ) :
    P.cand b ι j α z i = some S ↔ CandPred P b ι j α z i S := by
  unfold TopParams.cand
  rw [head?_toList_eq_some_iff]
  · simp only [mem_filter, mem_powerset]; rfl
  · intro x hx y hy
    simp only [mem_filter, mem_powerset] at hx hy
    exact candPred_unique P hd b ι hι j α z i hi x y ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩

theorem cand_eq_none_iff (P : TopParams) (hd : 1 ≤ P.d) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ)
    (hi : i ≤ P.B) :
    P.cand b ι j α z i = none ↔ ¬ ∃ S, CandPred P b ι j α z i S := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, cand_eq_some_iff P hd b ι hι j α z i hi, not_exists]

/-- The de-scaled first `i` words, the syndrome fed to the Pinsketch decoder. -/
noncomputable def candSyn (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ) (hi : i ≤ P.B) : Fin i → F :=
  fun a => ((α ⟨a.val, lt_of_lt_of_le a.isLt hi⟩)⁻¹ : Fˣ) * P.wordOf b z a.val

/-- Bridge from a successful Pinsketch decoding of the de-scaled prefix. -/
theorem cand_of_decode (P : TopParams) (hd : 1 ≤ P.d) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ)
    (hi : i ≤ P.B) (x : Fin P.N → ZMod 2) (hx : (univ.filter fun v => x v = 1).card ≤ i)
    (hsyn : pinBits b (pin ι i x) = pinBits b (candSyn P b α z i hi)) :
    P.cand b ι j α z i =
      if suppN x ⊆ range (rowLen P.n P.d j) then some (suppN x) else none := by
  have hpin := pinBits_injective b _ _ hsyn
  have hpow : ∀ a : Fin P.B, a.val < i →
      TopParams.power ι (2 * a.val + 1) (suppN x) = ((α a)⁻¹ : Fˣ) * P.wordOf b z a.val := by
    intro a ha
    have := congrFun hpin ⟨a.val, ha⟩
    unfold pin candSyn at this
    rw [pinPower_eq_power] at this
    exact this
  have hcx : (suppN x).card ≤ i := by rw [card_suppN]; exact hx
  split_ifs with hsub
  · exact (cand_eq_some_iff P hd b ι hι j α z i hi _).mpr ⟨hsub, hcx, hpow⟩
  · rw [cand_eq_none_iff P hd b ι hι j α z i hi]
    rintro ⟨S, hS⟩
    apply hsub
    have := candPred_unique P hd b ι hι j α z i hi S (suppN x) hS ⟨?_, hcx, hpow⟩
    · rw [← this]; exact hS.1
    · -- `suppN x ⊆ range (rowLen ..)` is what we refute; derive it from `S`
      have hBN : P.B ≤ P.N := min_le_left _ _
      have hsubN : range (rowLen P.n P.d j) ⊆ range P.N :=
        range_subset_range.mpr (rowLen_le_N P hd j)
      have heq := power_unique P b ι hι i (hi.trans hBN) S (suppN x) (hS.1.trans hsubN)
        (suppN_subset x) hS.2.1 hcx fun a ha => by
          rw [hS.2.2 ⟨a, lt_of_lt_of_le ha hi⟩ ha, hpow ⟨a, lt_of_lt_of_le ha hi⟩ ha]
      rw [← heq]; exact hS.1

/-- If the Pinsketch decoder reports that no light vector matches, there is no candidate. -/
theorem cand_none_of_no_decode (P : TopParams) (hd : 1 ≤ P.d)
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ)
    (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ) (hi : i ≤ P.B)
    (h : ¬ ∃ x : Fin P.N → ZMod 2, (univ.filter fun v => x v = 1).card ≤ i ∧
      pinBits b (pin ι i x) = pinBits b (candSyn P b α z i hi)) :
    P.cand b ι j α z i = none := by
  rw [cand_eq_none_iff P hd b ι hι j α z i hi]
  rintro ⟨S, hS, hc, hp⟩
  have hSN : S ⊆ range P.N := hS.trans (range_subset_range.mpr (rowLen_le_N P hd j))
  apply h
  refine ⟨indN P.N S, by rw [← card_suppN, suppN_indN S hSN]; exact hc, ?_⟩
  congr 1; funext a; unfold pin candSyn
  rw [pinPower_eq_power, suppN_indN S hSN]
  exact hp ⟨a.val, lt_of_lt_of_le a.isLt hi⟩ a.isLt

end Cand
end LinearSetReconciliation327.Main.Z

namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main

theorem truePrefix_length (sch : RowScheme) (j : Fin sch.m) (r : sch.Rand) (S : Finset ℕ) (a : ℕ)
    (ha : a ≤ sch.ℓ) : (sch.truePrefix j r S a).length = a := by
  unfold RowScheme.truePrefix
  simp [List.length_take, ha]

theorem truePrefix_getD (sch : RowScheme) (j : Fin sch.m) (r : sch.Rand) (S : Finset ℕ) (a : ℕ)
    (t : ℕ) (ht : t < a) (htl : t < sch.ℓ) :
    (sch.truePrefix j r S a).getD t 0 = sch.code j r S ⟨t, htl⟩ := by
  unfold RowScheme.truePrefix
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, if_pos ht]
  simp [htl]

theorem predictTop_truePrefix (P : TopParams) (hd : 1 ≤ P.d)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (j : Fin P.d) (α : Fin P.B → Fˣ) (S : Finset ℕ) (hS : S ⊆ range (rowLen P.n P.d j.val))
    (s : Fin P.ell) (hcard : S.card ≤ (P.wordIdx s).val) :
    P.predictTop b ι j.val α ((P.scheme b ι).truePrefix j α S s.val) =
      some ((P.scheme b ι).code j α S s) := by
  set sch := P.scheme b ι with hsch
  set z := sch.truePrefix j α S s.val with hz
  have hwpos : 0 < P.w := by
    have := s.isLt; unfold TopParams.ell at this
    exact Nat.pos_of_ne_zero fun h => by simp [h] at this
  have hlen : z.length = s.val := truePrefix_length sch j α S s.val (le_of_lt s.isLt)
  -- bits of z
  have hbit : ∀ (t : ℕ) (ht : t < s.val),
      z.getD t 0 = b.repr ((α ⟨t / P.w, Nat.div_lt_of_lt_mul (by
          have := s.isLt; unfold TopParams.ell at this; rw [Nat.mul_comm]; omega)⟩ : F) *
        TopParams.power ι (2 * (t / P.w) + 1) S) ⟨t % P.w, Nat.mod_lt _ hwpos⟩ := by
    intro t ht
    rw [hz, truePrefix_getD sch j α S s.val t ht (lt_trans ht s.isLt)]
    rfl
  have hsw : (P.wordIdx s).val = s.val / P.w := rfl
  have hsk : (P.bitIdx s).val = s.val % P.w := rfl
  have hcand : P.cand b ι j.val α z (P.wordIdx s).val = some S := by
    rw [cand_eq_some_iff P hd b ι hι j.val α z _ (le_of_lt (P.wordIdx s).isLt) S]
    refine ⟨hS, hcard, fun a ha => ?_⟩
    have hw : P.wordOf b z a.val = (α a : F) * TopParams.power ι (2 * a.val + 1) S := by
      unfold TopParams.wordOf
      conv_rhs => rw [← b.sum_repr ((α a : F) * TopParams.power ι (2 * a.val + 1) S)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.isLt
      have hlt : a.val * P.w + k.val < s.val := by
        rw [hsw] at ha
        have h1 : (a.val + 1) * P.w ≤ s.val / P.w * P.w := Nat.mul_le_mul_right _ ha
        have h2 := Nat.div_mul_le_self s.val P.w
        nlinarith
      rw [hbit _ hlt]
      have e1 : (a.val * P.w + k.val) / P.w = a.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwpos, Nat.div_eq_of_lt hk, zero_add]
      have e2 : (a.val * P.w + k.val) % P.w = k.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      congr 2 <;> simp only [e1, e2]
    rw [hw, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  unfold TopParams.predictTop
  rw [dif_pos (by rw [hlen]; exact s.isLt)]
  simp only
  have hs' : (⟨z.length, by rw [hlen]; exact s.isLt⟩ : Fin P.ell) = s := Fin.ext hlen
  rw [hs', hcand, Option.bind_some, if_pos]
  · rfl
  · intro k' hk'
    have hk'w := k'.isLt
    have hlt : (P.wordIdx s).val * P.w + k'.val < s.val := by
      rw [hsw]; rw [hsk] at hk'
      have := Nat.div_add_mod s.val P.w
      rw [Nat.mul_comm] at this; omega
    rw [hbit _ hlt]
    have e1 : ((P.wordIdx s).val * P.w + k'.val) / P.w = (P.wordIdx s).val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwpos, Nat.div_eq_of_lt hk'w, zero_add]
    have e2 : ((P.wordIdx s).val * P.w + k'.val) % P.w = k'.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk'w]
    congr 2 <;> simp only [e1, e2]

end LinearSetReconciliation327.Main.Z

open LinearSetReconciliation327.Main in
theorem solution
    (P : LinearSetReconciliation327.Main.TopParams) (hd : 1 ≤ P.d)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (j : Fin P.d) (α : Fin P.B → Fˣ) (S : Finset ℕ)
    (hS : S ⊆ range (LinearSetReconciliation327.Main.rowLen P.n P.d j.val))
    (s : Fin P.ell) (hcard : S.card ≤ (P.wordIdx s).val) :
    P.predictTop b ι j.val α ((P.scheme b ι).truePrefix j α S s.val) =
      some ((P.scheme b ι).code j α S s) :=
  LinearSetReconciliation327.Main.Z.predictTop_truePrefix P hd b ι hι j α S hS s hcard
