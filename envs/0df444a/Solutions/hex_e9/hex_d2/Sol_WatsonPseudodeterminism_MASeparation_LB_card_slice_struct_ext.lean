-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.card_slice_struct_ext
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:35:18.73432+00:00
-- url     : https://prove2.me/submissions/f57f8d8b-a38e-4dd1-a580-65f2892f5904

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB

namespace STRUCTAux

def gcount (h : ℕ) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun p : Block h × Block h => gadget p.1 p.2 = b)).card

lemma gcount_add (h : ℕ) : gcount h false + gcount h true = 4 ^ h := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Block h × Block h)))
    (fun p => gadget p.1 p.2 = false)
  have hc : (Finset.univ : Finset (Block h × Block h)).card = 4 ^ h := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← mul_pow]; norm_num
  rw [hc] at this
  rw [← this]
  unfold gcount
  congr 1
  apply congrArg
  apply Finset.filter_congr
  intro p _
  simp

lemma sign_eq (h : ℕ) (u v : Block h) :
    (if gadget u v = true then (-1 : ℤ) else 1) =
      ∏ j : Fin h, (if (u j && v j) = true then (-1 : ℤ) else 1) := by
  have h1 : ∀ j : Fin h, (if (u j && v j) = true then (-1 : ℤ) else 1) =
      (-1 : ℤ) ^ (if (u j && v j) = true then 1 else 0) := by
    intro j; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_pow_eq_pow_sum]
  unfold gadget
  set S := (∑ i : Fin h, if (u i && v i) = true then 1 else 0 : ℕ)
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one S with h0 | h0 <;> simp [h0]

lemma sign_sum (h : ℕ) :
    (∑ p : Block h × Block h, (if gadget p.1 p.2 = true then (-1 : ℤ) else 1)) = 2 ^ h := by
  simp_rw [sign_eq]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin h) (fun _ => Bool) (fun _ => Bool)).sum_comp]
  simp only [Equiv.arrowProdEquivProdArrow_apply]
  rw [← Fintype.prod_sum (fun (j : Fin h) (q : Bool × Bool) =>
    (if (q.1 && q.2) = true then (-1 : ℤ) else 1))]
  simp [Fintype.sum_prod_type]

lemma gcount_sub (h : ℕ) : (gcount h false : ℤ) - gcount h true = 2 ^ h := by
  rw [← sign_sum]
  unfold gcount
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [mul_neg, mul_one, nsmul_eq_mul]
  have e1 : (Finset.univ.filter (fun p : Block h × Block h => gadget p.1 p.2 = false)) =
      Finset.univ.filter (fun p : Block h × Block h => ¬ gadget p.1 p.2 = true) := by
    apply Finset.filter_congr; intro p _; simp
  rw [e1]; ring

lemma gcount_true_ge (h : ℕ) (hh : 1 ≤ h) : 2 ^ (2 * h - 2) ≤ gcount h true := by
  have a := gcount_add h
  have b := gcount_sub h
  have a2 : (gcount h false : ℤ) + gcount h true = 4 ^ h := by exact_mod_cast a
  have c : (2:ℤ) * gcount h true = 4 ^ h - 2 ^ h := by linarith
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [this]
  have h24 : (2:ℤ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have : (2:ℤ) ^ (2 * k) ≤ gcount (k+1) true := by
    rw [pow_mul]; norm_num
    rw [pow_succ, pow_succ] at c
    linarith
  exact_mod_cast this

lemma gcount_le (h : ℕ) : gcount h true ≤ gcount h false := by
  have := gcount_sub h
  have : (gcount h true : ℤ) ≤ gcount h false := by
    have : (0:ℤ) ≤ 2 ^ h := by positivity
    linarith
  exact_mod_cast this

def T {h m : ℕ} (s : GadgetStructure h m) (z : Fin m → Bool) (i : Fin m) :
    Finset (Block h × Block h) :=
  Finset.univ.filter (fun p => (∀ u, s.a i = some u → p.1 = u) ∧
    (∀ v, s.b i = some v → p.2 = v) ∧ gadget p.1 p.2 = z i)

lemma card_slice_prod {h m : ℕ} (s : GadgetStructure h m) (z : Fin m → Bool) :
    (slice s.rectangle z).card = ∏ i, (T s z i).card := by
  have e : slice s.rectangle z = (Fintype.piFinset (T s z)).map
      (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Block h) (fun _ => Block h)).toEmbedding := by
    ext ⟨x, y⟩
    rw [Finset.mem_map_equiv]
    simp only [slice, rectPoints, GadgetStructure.rectangle, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Fintype.mem_piFinset, T, gadgetPower, funext_iff]
    simp only [Equiv.arrowProdEquivProdArrow_symm_apply]
    constructor
    · rintro ⟨⟨ha, hb⟩, hg⟩ i
      exact ⟨ha i, hb i, hg i⟩
    · intro H
      exact ⟨⟨fun i => (H i).1, fun i => (H i).2.1⟩, fun i => (H i).2.2⟩
  rw [e, Finset.card_map, Fintype.card_piFinset]

lemma card_T {h m : ℕ} (s : GadgetStructure h m) (z : Fin m → Bool) (hz : s.Agrees z)
    (i : Fin m) : (T s z i).card = if s.c i = none then gcount h (z i) else 1 := by
  rcases s.consistent i with ⟨ha, hb, hc⟩ | ⟨x, y, ha, hb, hc⟩
  · rw [if_pos hc]
    unfold T gcount
    congr 1
    apply Finset.filter_congr
    intro p _
    simp [ha, hb]
  · rw [if_neg (by simp [hc])]
    have hzi : z i = gadget x y := hz i _ hc
    rw [Finset.card_eq_one]
    refine ⟨(x, y), ?_⟩
    ext ⟨u, v⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ha, hb,
      Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1 x rfl, h2 y rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨fun _ h => h, fun _ h => h, hzi.symm⟩

lemma card_slice_free {h m : ℕ} (s : GadgetStructure h m) (z : Fin m → Bool) (hz : s.Agrees z) :
    (slice s.rectangle z).card = ∏ i ∈ freeSet s, gcount h (z i) := by
  classical
  rw [card_slice_prod, Finset.prod_congr rfl (fun i _ => card_T s z hz i), freeSet,
    Finset.prod_filter]

lemma width_add_free {h m : ℕ} (s : GadgetStructure h m) :
    s.width + (freeSet s).card = m := by
  classical
  unfold GadgetStructure.width freeSet
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => s.c i ≠ none)
  simp only [Finset.card_univ, Fintype.card_fin, not_not] at this
  convert this using 3

lemma gcount_pos (h : ℕ) (hh : 1 ≤ h) (b : Bool) : 0 < gcount h b := by
  have h1 := gcount_true_ge h hh
  have h2 := gcount_le h
  have : 0 < 2 ^ (2 * h - 2) := by positivity
  cases b <;> omega

lemma agrees_of_extends {h m : ℕ} {s s' : GadgetStructure h m} (hext : Extends s s')
    {z : Fin m → Bool} (hz : s'.Agrees z) : s.Agrees z := by
  intro i b hb
  have := (hext i (by simp [hb])).2.2
  exact hz i b (this.trans hb)

lemma free_subset {h m : ℕ} {s s' : GadgetStructure h m} (hext : Extends s s') :
    freeSet s' ⊆ freeSet s := by
  classical
  intro i hi
  simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra hne
  have := (hext i hne).2.2
  rw [hi] at this; exact hne this.symm

end STRUCTAux

open STRUCTAux in
theorem card_slice_struct_pos' (h m : ℕ) (hh : 1 ≤ h) (s : GadgetStructure h m)
    (z : Fin m → Bool) (hz : s.Agrees z) : 0 < (slice s.rectangle z).card := by
  rw [card_slice_free s z hz]
  exact Finset.prod_pos (fun i _ => gcount_pos h hh _)

open STRUCTAux in
theorem card_slice_struct_mono' (h m : ℕ) (s : GadgetStructure h m) (z z' : Fin m → Bool)
    (hz : s.Agrees z) (hz' : s.Agrees z') (hle : ∀ i, z' i = true → z i = true) :
    ((slice s.rectangle z).card : ℝ) ≤ ((slice s.rectangle z').card : ℝ) := by
  rw [card_slice_free s z hz, card_slice_free s z' hz']
  exact_mod_cast Finset.prod_le_prod' (fun i _ => by
    cases hzi : z i <;> cases hz'i : z' i
    · exact le_rfl
    · have := hle i hz'i; rw [hzi] at this; exact absurd this (by simp)
    · exact gcount_le h
    · exact le_rfl)

open STRUCTAux in
theorem card_slice_struct_ext' (h m : ℕ) (hh : 1 ≤ h) (s s' : GadgetStructure h m)
    (hext : Extends s s') (z : Fin m → Bool) (hz : s'.Agrees z) :
    (2 : ℝ) ^ ((2 * (h : ℝ) - 2) * ((s'.width : ℝ) - s.width)) * ((slice s'.rectangle z).card : ℝ) ≤
      ((slice s.rectangle z).card : ℝ) := by
  have hzs := agrees_of_extends hext hz
  have hsub := free_subset hext
  rw [card_slice_free s z hzs, card_slice_free s' z hz, ← Finset.prod_sdiff hsub]
  have hw : (s'.width : ℝ) - s.width = ((freeSet s \ freeSet s').card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub]
    have a := width_add_free s; have b := width_add_free s'
    have : (freeSet s').card ≤ (freeSet s).card := Finset.card_le_card hsub
    rw [Nat.cast_sub this]
    have a' : (s.width : ℝ) + (freeSet s).card = m := by exact_mod_cast a
    have b' : (s'.width : ℝ) + (freeSet s').card = m := by exact_mod_cast b
    linarith
  rw [hw]
  have e2 : (2 * (h : ℝ) - 2) = ((2 * h - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e2, Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => by
    have := gcount_le h; have := gcount_true_ge h hh
    cases z i
    · exact_mod_cast (show 2 ^ (2*h-2) ≤ gcount h false by omega)
    · exact_mod_cast this)

namespace STRUCTAux

lemma full_eq_empty (h m : ℕ) : fullRectangle h m = (emptyStructure h m).rectangle := by
  unfold fullRectangle GadgetStructure.rectangle emptyStructure
  ext x <;> simp

lemma free_empty (h m : ℕ) : freeSet (emptyStructure h m) = Finset.univ := by
  unfold freeSet emptyStructure; ext i; simp

lemma two_pow_h_ge (n : ℕ) (hn : 2 ≤ n) : 101 * n ≤ 2 ^ gadgetLength n := by
  unfold gadgetLength
  set c := Nat.clog 2 n
  have hc1 : 1 ≤ c := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have hnc : n ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) n
  have : 2 ^ (100 * c) = 2 ^ c * 2 ^ (99 * c) := by rw [← pow_add]; ring_nf
  rw [this]
  have : 2 ^ 99 ≤ 2 ^ (99 * c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 101 ≤ 2 ^ 99 := by norm_num
  calc 101 * n ≤ 101 * 2 ^ c := by omega
    _ ≤ 2 ^ (99 * c) * 2 ^ c := by apply Nat.mul_le_mul_right; omega
    _ = 2 ^ c * 2 ^ (99 * c) := by ring

end STRUCTAux

open STRUCTAux in
theorem ambient_balanced' (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n) :
    Balanced (fullRectangle (gadgetLength n) m) := by
  set h := gadgetLength n with hh
  intro z
  have hz : (emptyStructure h m).Agrees z := by intro i b hb; simp [emptyStructure] at hb
  have hcount : ((slice (fullRectangle h m) z).card : ℝ) = ∏ i, (gcount h (z i) : ℝ) := by
    rw [full_eq_empty, card_slice_free _ z hz, free_empty]; push_cast; rfl
  have hpts : ((rectPoints (fullRectangle h m)).card : ℝ) = ((2:ℝ) ^ h) ^ m * ((2:ℝ) ^ h) ^ m := by
    simp [rectPoints, fullRectangle, Finset.card_univ, Fintype.card_fin]
  set A : ℝ := (2:ℝ) ^ h with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hAm : 101 * (m : ℝ) ≤ A := by
    have := two_pow_h_ge n hn
    have : 101 * m ≤ 2 ^ h := le_trans (by omega) this
    rw [hA]; exact_mod_cast this
  have hadd : (gcount h false : ℝ) + gcount h true = A ^ 2 := by
    have := gcount_add h; rw [hA, ← pow_mul, mul_comm, pow_mul]; norm_num
    exact_mod_cast this
  have hsub : (gcount h false : ℝ) - gcount h true = A := by
    have := gcount_sub h; rw [hA]; exact_mod_cast this
  set y : ℝ := 1 / A with hy
  have hy0 : 0 ≤ y := by positivity
  have hmy : (m : ℝ) * y ≤ 1 / 101 := by
    rw [hy, mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hy1 : y ≤ 1 := by rw [hy, div_le_one (by linarith)]; exact hA1
  set a : ℝ := A ^ 2 / 2 with ha
  have ha0 : 0 < a := by positivity
  have hN : ∀ b : Bool, a * (1 - y) ≤ (gcount h b : ℝ) ∧ (gcount h b : ℝ) ≤ a * (1 + y) := by
    have e1 : a * y = A / 2 := by rw [ha, hy]; field_simp
    intro b; cases b
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have hmean : ((rectPoints (fullRectangle h m)).card : ℝ) / (2:ℝ) ^ m = a ^ m := by
    rw [hpts, ha, div_pow, ← mul_pow, ← pow_two]
  have hlow : a ^ m * (1 - y) ^ m ≤ ∏ i, (gcount h (z i) : ℝ) := by
    rw [← mul_pow, ← Fin.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by nlinarith) (fun i _ => (hN (z i)).1)
  have hup : ∏ i, (gcount h (z i) : ℝ) ≤ a ^ m * (1 + y) ^ m := by
    rw [← mul_pow, ← Fin.prod_const]
    exact Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => (hN (z i)).2)
  have hbern : 1 - (m : ℝ) * y ≤ (1 - y) ^ m := by
    have := one_add_mul_le_pow (a := -y) (by linarith) m
    simpa [sub_eq_add_neg, mul_neg] using this
  have hprod : (1 + y) ^ m * (1 - y) ^ m ≤ 1 := by
    rw [← mul_pow]; apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have hplus : (1 + y) ^ m ≤ 1.01 := by
    have h1 : (100 / 101 : ℝ) ≤ (1 - y) ^ m := by linarith
    have hp : 0 ≤ (1 + y) ^ m := by positivity
    nlinarith
  rw [hcount, hmean]
  constructor
  · have : a ^ m / 1.01 ≤ a ^ m * (1 - y) ^ m := by
      rw [div_le_iff₀ (by norm_num)]
      have : 0 ≤ a ^ m := by positivity
      nlinarith
    linarith
  · have : 0 ≤ a ^ m := by positivity
    nlinarith


theorem solution (h m : ℕ) (hh : 1 ≤ h) (s s' : GadgetStructure h m)
    (hext : Extends s s') (z : Fin m → Bool) (hz : s'.Agrees z) :
    (2 : ℝ) ^ ((2 * (h : ℝ) - 2) * ((s'.width : ℝ) - s.width)) * ((slice s'.rectangle z).card : ℝ) ≤
      ((slice s.rectangle z).card : ℝ) :=
  card_slice_struct_ext' h m hh s s' hext z hz
