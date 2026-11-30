-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.shifted_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:44:25.312054+00:00
-- url     : https://prove2.me/submissions/34aea17e-9ad5-4d46-9bab-750738c3d7d1

import Definitions.hex_95.hex_73.Def_CorrelatedAuctionComplexity_Main_AuctionTransforms
set_option autoImplicit false
set_option linter.unusedSectionVars false
open CorrelatedAuctionComplexity.Main
namespace SZK
section Exp
variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
lemma exp_def (p : K → B → ℝ) (u : (K → B) → ℝ) :
    expectation p u = ∑ a : K → B, (∏ k, p k (a k)) * u a := rfl
lemma sum_prod_one (p : K → B → ℝ) (hp : ∀ k, ∑ c, p k c = 1) :
    ∑ a : K → B, ∏ k, p k (a k) = 1 := by
  rw [← Fintype.prod_sum (fun k c => p k c)]; simp [hp]
lemma exp_mono (p : K → B → ℝ) (hp : ∀ k c, 0 ≤ p k c) (u w : (K → B) → ℝ)
    (h : ∀ a, (∀ k, p k (a k) ≠ 0) → u a ≤ w a) : expectation p u ≤ expectation p w := by
  rw [exp_def, exp_def]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : ∀ k, p k (a k) ≠ 0
  · exact mul_le_mul_of_nonneg_left (h a ha) (Finset.prod_nonneg fun k _ => hp k _)
  · push Not at ha
    obtain ⟨k, hk⟩ := ha
    have : ∏ k, p k (a k) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
    simp [this]
lemma exp_const (p : K → B → ℝ) (hp : ∀ k, ∑ c, p k c = 1) (r : ℝ) :
    expectation p (fun _ => r) = r := by
  rw [exp_def, ← Finset.sum_mul, sum_prod_one p hp, one_mul]
lemma exp_add (p : K → B → ℝ) (u w : (K → B) → ℝ) :
    expectation p (fun a => u a + w a) = expectation p u + expectation p w := by
  simp only [exp_def, mul_add, Finset.sum_add_distrib]
lemma exp_sub (p : K → B → ℝ) (u w : (K → B) → ℝ) :
    expectation p (fun a => u a - w a) = expectation p u - expectation p w := by
  simp only [exp_def, mul_sub, Finset.sum_sub_distrib]
lemma exp_smul (p : K → B → ℝ) (r : ℝ) (u : (K → B) → ℝ) :
    expectation p (fun a => r * u a) = r * expectation p u := by
  simp only [exp_def, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
lemma exp_fsum {ι : Type} (s : Finset ι) (p : K → B → ℝ) (u : ι → (K → B) → ℝ) :
    expectation p (fun a => ∑ t ∈ s, u t a) = ∑ t ∈ s, expectation p (u t) := by
  simp only [exp_def, Finset.mul_sum]; rw [Finset.sum_comm]
lemma exp_le_of (p : K → B → ℝ) (hp : ∀ k c, 0 ≤ p k c) (hs : ∀ k, ∑ c, p k c = 1)
    (u : (K → B) → ℝ) (r : ℝ) (h : ∀ a, (∀ k, p k (a k) ≠ 0) → u a ≤ r) : expectation p u ≤ r := by
  have := exp_mono p hp u (fun _ => r) h; rwa [exp_const p hs] at this
lemma le_exp_of (p : K → B → ℝ) (hp : ∀ k c, 0 ≤ p k c) (hs : ∀ k, ∑ c, p k c = 1)
    (u : (K → B) → ℝ) (r : ℝ) (h : ∀ a, (∀ k, p k (a k) ≠ 0) → r ≤ u a) : r ≤ expectation p u := by
  have := exp_mono p hp (fun _ => r) u h; rwa [exp_const p hs] at this
def dlt (c : B) : B → ℝ := fun a => if a = c then 1 else 0
lemma deviation_eq (p : K → B → ℝ) (i : K) (c : B) : deviation p i c = Function.update p i (dlt c) := rfl
lemma prod_dev (p : K → B → ℝ) (i : K) (c : B) (a : K → B) :
    ∏ k, deviation p i c k (a k) = dlt c (a i) * ∏ k ∈ Finset.univ.erase i, p k (a k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [deviation_eq]
  · apply Finset.prod_congr rfl; intro k hk
    simp [deviation_eq, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
lemma exp_split (p : K → B → ℝ) (i : K) (u : (K → B) → ℝ) :
    expectation p u = ∑ r, p i r * expectation (deviation p i r) u := by
  simp only [exp_def, prod_dev, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [dlt]
  rw [Finset.sum_eq_single (a i)]
  · simp; ring
  · intro r _ hr; simp [Ne.symm hr]
  · simp
lemma dev_nonneg (p : K → B → ℝ) (hp : ∀ k c, 0 ≤ p k c) (i : K) (r : B) :
    ∀ k c, 0 ≤ deviation p i r k c := by
  intro k c; rw [deviation_eq]
  by_cases h : k = i
  · subst h; simp [dlt]; split_ifs <;> norm_num
  · simp [Function.update_of_ne h, hp]
lemma dev_sum (p : K → B → ℝ) (hs : ∀ k, ∑ c, p k c = 1) (i : K) (r : B) :
    ∀ k, ∑ c, deviation p i r k c = 1 := by
  intro k; rw [deviation_eq]
  by_cases h : k = i
  · subst h; simp [dlt]
  · simp [Function.update_of_ne h, hs]
lemma dev_supp (p : K → B → ℝ) (i : K) (r : B) (a : K → B)
    (h : ∀ k, deviation p i r k (a k) ≠ 0) : a i = r := by
  have := h i; rw [deviation_eq] at this; simp [dlt] at this; exact this
lemma dev_supp_ne (p : K → B → ℝ) (i : K) (r : B) (a : K → B)
    (h : ∀ k, deviation p i r k (a k) ≠ 0) (k : K) (hk : k ≠ i) : p k (a k) ≠ 0 := by
  have := h k; rwa [deviation_eq, Function.update_of_ne hk] at this
lemma exp_ind (p : K → B → ℝ) (hp : ∀ k c, 0 ≤ p k c) (hs : ∀ k, ∑ c, p k c = 1) (k : K) (c : B) :
    expectation p (fun a => if a k = c then 1 else 0) = p k c := by
  rw [exp_split p k]
  rw [Finset.sum_eq_single c]
  · rw [le_antisymm (exp_le_of _ (dev_nonneg p hp k c) (dev_sum p hs k c) _ 1 ?_)
      (le_exp_of _ (dev_nonneg p hp k c) (dev_sum p hs k c) _ 1 ?_)]
    · ring
    · intro a ha; simp [dev_supp p k c a ha]
    · intro a ha; simp [dev_supp p k c a ha]
  · intro r _ hr
    rw [le_antisymm (exp_le_of _ (dev_nonneg p hp k r) (dev_sum p hs k r) _ 0 ?_)
      (le_exp_of _ (dev_nonneg p hp k r) (dev_sum p hs k r) _ 0 ?_)]
    · ring
    · intro a ha; simp [dev_supp p k r a ha, hr]
    · intro a ha; simp [dev_supp p k r a ha, hr]
  · simp
def push {C : Type} [DecidableEq C] (f : B → C) (p : B → ℝ) : C → ℝ :=
  fun c' => ∑ c, if f c = c' then p c else 0
lemma exp_push {C : Type} [Fintype C] [DecidableEq C] (p : K → B → ℝ) (f : K → B → C)
    (u : (K → C) → ℝ) :
    expectation (fun k => push (f k) (p k)) u = expectation p (fun b => u (fun k => f k (b k))) := by
  simp only [exp_def, push]
  simp_rw [Fintype.prod_sum (fun k c => if f k c = _ then p k c else 0)]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  simp_rw [Finset.prod_ite_zero]
  rw [Finset.sum_eq_single (fun k => f k (b k))]
  · simp
  · intro a _ ha
    have : ¬ ∀ k ∈ Finset.univ, f k (b k) = a k := by
      intro h; apply ha; funext k; exact (h k (Finset.mem_univ k)).symm
    simp only [Finset.mem_univ, true_implies] at this
    simp [this]
  · simp
lemma push_id (p : B → ℝ) : push id p = p := by
  funext c; simp [push]
lemma push_dlt {C : Type} [DecidableEq C] (f : B → C) (c : B) : push f (dlt c) = dlt (f c) := by
  funext c'; simp only [push, dlt]
  rw [Finset.sum_eq_single c]
  · by_cases h : f c = c' <;> simp [h, Ne.symm]
  · intro b _ hb; simp [hb]
  · simp
lemma push_const {C : Type} [DecidableEq C] (p : B → ℝ) (hs : ∑ c, p c = 1) (c0 : C) :
    push (fun _ => c0) p = dlt c0 := by
  funext c'; simp only [push, dlt]
  by_cases h : c0 = c'
  · simp [h, hs]
  · simp [h, Ne.symm h]
end Exp
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
lemma exp_push_sum {I D B C : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (p : I → B → ℝ) (f : I → B → C) (c0 : D → C) (u : (I ⊕ D → C) → ℝ) :
    expectation (Sum.elim (fun j => push (f j) (p j)) (fun d => dlt (c0 d))) u =
      expectation p (fun b => u (Sum.elim (fun j => f j (b j)) c0)) := by
  rw [← exp_push p f (fun a1 => u (Sum.elim a1 c0))]
  rw [exp_def, exp_def]
  rw [← (Equiv.sumArrowEquivProdArrow I D C).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have he : ∀ (a1 : I → C) (a2 : D → C), (Equiv.sumArrowEquivProdArrow I D C).symm (a1, a2) =
      Sum.elim a1 a2 := fun _ _ => by ext x; cases x <;> rfl
  simp only [he]
  apply Finset.sum_congr rfl; intro a1 _
  rw [Finset.sum_eq_single c0]
  · simp only [Fintype.prod_sum_type, Sum.elim_inl,
      Sum.elim_inr, dlt]
    simp
  · intro a2 _ ha2
    simp only [Fintype.prod_sum_type, Sum.elim_inl,
      Sum.elim_inr, dlt]
    have : ∃ d, a2 d ≠ c0 d := by
      by_contra h; push Not at h; exact ha2 (funext h)
    obtain ⟨d, hd⟩ := this
    have : ∏ x, (if a2 x = c0 x then (1:ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd])
    rw [this]; ring
  · simp
section Pay
variable {K : Type} [Fintype K] [DecidableEq K]
lemma pay_nonneg (S : Finset K) (v b : K → ℚ) (i : K) (h : b i ≤ v i) :
    0 ≤ singlePayoff S v b i := by
  unfold singlePayoff; split_ifs
  · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · exact le_refl _
lemma pay_le (S : Finset K) (v b : K → ℚ) (i : K) (h : b i ≤ v i) :
    singlePayoff S v b i ≤ v i - b i := by
  unfold singlePayoff; split_ifs with hw
  · apply div_le_self (by linarith)
    have h1 : 0 < (S.filter (fun j => ∀ k ∈ S, b k ≤ b j)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hw.1, hw.2⟩⟩
    have h2 : (1:ℚ) ≤ ((S.filter (fun j => ∀ k ∈ S, b k ≤ b j)).card : ℚ) := by exact_mod_cast h1
    convert h2 using 4 <;> rfl
  · linarith
lemma pay_univ_def (v b : K → ℚ) (i : K) : singlePayoff Finset.univ v b i =
    if ∀ j, b j ≤ b i then (v i - b i) / ((Finset.univ.filter fun j => ∀ k, b k ≤ b j).card : ℚ)
    else 0 := by
  simp [singlePayoff]
lemma pay_mono (v b b' : K → ℚ) (i : K) (hle : ∀ k, b k ≤ b' k) (hi : b' i = b i)
    (hv : b i ≤ v i) : singlePayoff Finset.univ v b' i ≤ singlePayoff Finset.univ v b i := by
  rw [pay_univ_def v b']
  split_ifs with hw
  · have hw' : ∀ j, b j ≤ b i := fun j => (hle j).trans (hi ▸ hw j)
    rw [pay_univ_def, if_pos hw', hi]
    have hsub : (Finset.univ.filter fun j => ∀ k, b k ≤ b j) ⊆
        (Finset.univ.filter fun j => ∀ k, b' k ≤ b' j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro k
      have h1 := hj i
      calc b' k ≤ b' i := hw k
        _ = b i := hi
        _ ≤ b j := h1
        _ ≤ b' j := hle j
    have hpos : 0 < (Finset.univ.filter fun j => ∀ k, b k ≤ b j).card :=
      Finset.card_pos.mpr ⟨i, by simp [hw']⟩
    apply div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hpos)
    exact_mod_cast Finset.card_le_card hsub
  · exact pay_nonneg _ v b i hv
lemma pay_zero (v b : K → ℚ) (i : K) (hb0 : b i = 0) (hnn : ∀ k, 0 ≤ b k) (hv : 0 ≤ v i) :
    singlePayoff Finset.univ v b i ≤ v i / Fintype.card K := by
  rw [pay_univ_def]
  split_ifs with hw
  · have hall : ∀ k, b k = 0 := fun k => le_antisymm (hb0 ▸ hw k) (hnn k)
    have : (Finset.univ.filter fun j => ∀ k, b k ≤ b j) = Finset.univ := by
      ext j; simp [hall]
    rw [this, hb0, sub_zero, Finset.card_univ]
  · exact div_nonneg hv (Nat.cast_nonneg _)
lemma pay_lose (S : Finset K) (v b : K → ℚ) (i k : K) (hk : k ∈ S) (h : b i < b k) :
    singlePayoff S v b i = 0 := by
  unfold singlePayoff; rw [if_neg]; intro hw; linarith [hw.2 k hk]
lemma pay_sole (v b : K → ℚ) (i : K) (h : ∀ k, k ≠ i → b k < b i) :
    singlePayoff Finset.univ v b i = v i - b i := by
  have hw : ∀ j, b j ≤ b i := by
    intro j; by_cases hj : j = i
    · rw [hj]
    · exact (h j hj).le
  rw [pay_univ_def, if_pos hw]
  have : (Finset.univ.filter fun j => ∀ k, b k ≤ b j) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj; by_contra hne; linarith [hj i, h j hne]
    · rintro rfl; exact hw
  rw [this]; simp
lemma pay_ties (v b : K → ℚ) (i : K) (T : Finset K) (_hT : i ∈ T) (hw : ∀ k, b k ≤ b i)
    (hout : ∀ k, k ∉ T → b k < b i) (hv : b i ≤ v i) :
    (v i - b i) / T.card ≤ singlePayoff Finset.univ v b i := by
  rw [pay_univ_def, if_pos hw]
  have hsub : (Finset.univ.filter fun j => ∀ k, b k ≤ b j) ⊆ T := by
    intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hjT; linarith [hj i, hout j hjT]
  have hpos : 0 < (Finset.univ.filter fun j => ∀ k, b k ≤ b j).card :=
    Finset.card_pos.mpr ⟨i, by simp [hw]⟩
  apply div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hpos)
  exact_mod_cast Finset.card_le_card hsub
end Pay
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
theorem nodup_eraseDups' {α : Type} [DecidableEq α] :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | n+1, [], _ => by simp
  | n+1, a :: as, h => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups' n _ ?_⟩
    · intro hm; rw [List.mem_eraseDups, List.mem_filter] at hm; simp at hm
    · exact (List.length_filter_le _ _).trans (by simp at h; omega)
lemma group_aux {α κ : Type} [DecidableEq κ] (key : α → κ) (w : α → ℚ) (F : κ → ℝ) :
    ∀ (l : List α) (S : Finset κ), (∀ x ∈ l, key x ∈ S) →
    ∑ k ∈ S, ((((l.filter (fun x => key x = k)).map w).sum : ℚ) : ℝ) * F k =
      (l.map (fun x => (w x : ℝ) * F (key x))).sum
  | [], S, _ => by simp
  | a :: l, S, h => by
    have hk : ∀ k, ((((a :: l).filter (fun x => key x = k)).map w).sum : ℚ) =
        (if key a = k then w a else 0) + (((l.filter (fun x => key x = k)).map w).sum) := by
      intro k; by_cases hh : key a = k <;> simp [List.filter_cons, hh]
    simp only [hk, Rat.cast_add, add_mul, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [group_aux key w F l S (fun x hx => h x (List.mem_cons_of_mem a hx))]
    congr 1
    rw [Finset.sum_eq_single (key a)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hn; exact absurd (h a (List.mem_cons_self)) hn
lemma list_group {α κ : Type} [DecidableEq κ] (l : List α) (key : α → κ) (w : α → ℚ)
    (F : κ → ℝ) :
    (((l.map key).eraseDups).map (fun k =>
      ((((l.filter (fun x => key x = k)).map w).sum : ℚ) : ℝ) * F k)).sum =
      (l.map (fun x => (w x : ℝ) * F (key x))).sum := by
  rw [← List.sum_toFinset _ (nodup_eraseDups' _ _ le_rfl)]
  apply group_aux
  intro x hx
  simp only [List.mem_toFinset, List.mem_eraseDups, List.mem_map]
  exact ⟨x, hx, rfl⟩
variable {K : Type} [Fintype K] [DecidableEq K]
lemma coalesce_sum (ds : List (PriorAtom K)) (F : (K → ℚ) → ℝ) :
    ((DFPA.coalesce ds).map (fun d => (d.mass : ℝ) * F d.value)).sum =
      (ds.map (fun d => (d.mass : ℝ) * F d.value)).sum := by
  unfold DFPA.coalesce
  rw [List.map_map]
  exact list_group ds PriorAtom.value PriorAtom.mass F
lemma coalesce_values (ds : List (PriorAtom K)) (x : K → ℚ) :
    x ∈ (DFPA.coalesce ds).map PriorAtom.value ↔ x ∈ ds.map PriorAtom.value := by
  unfold DFPA.coalesce
  rw [List.map_map]
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    simpa using hy
  · intro h
    exact List.mem_map.mpr ⟨x, List.mem_eraseDups.mpr h, rfl⟩
noncomputable def Bx (A : DFPA K) (β : A.Profile) (k : K) (x : ℚ) : A.Bid → ℝ :=
  if h : x ∈ A.types k then β k ⟨x, h⟩ else fun _ => 0
noncomputable def G (A : DFPA K) (β : A.Profile) (i : K) (b : A.Bid) (val : K → ℚ) : ℝ :=
  expectation (deviation (fun j => Bx A β j (val j)) i b)
    (fun a => (singlePayoff Finset.univ val (fun j => (a j).val) i : ℝ))
lemma pU_list (A : DFPA K) (β : A.Profile) (i : K) (v : A.TypeAt i) (b : A.Bid) :
    A.pureUtility β i v b =
      (A.prior.map (fun d => (d.mass : ℝ) *
        (if d.value i = v.val then G A β i b d.value else 0))).sum /
      (A.prior.map (fun d => (d.mass : ℝ) * (if d.value i = v.val then 1 else 0))).sum := by
  unfold DFPA.pureUtility DFPA.marginal
  rw [← Fin.sum_univ_fun_getElem A.prior (fun d => (d.mass : ℝ) *
        (if d.value i = v.val then G A β i b d.value else 0)),
      ← Fin.sum_univ_fun_getElem A.prior (fun d => (d.mass : ℝ) *
        (if d.value i = v.val then 1 else 0))]
  have key : ∀ (d : Fin A.prior.length), (fun j => β j (A.atomType d j)) =
      fun j => Bx A β j (A.prior[d.1].value j) := by
    intro d; funext j
    have hm : A.prior[d.1].value j ∈ A.types j := (A.atomType d j).2
    simp only [Bx, dif_pos hm]; rfl
  simp only [key, Fin.getElem_fin]
  congr 1
  · apply Finset.sum_congr rfl; intro d _
    by_cases h : A.prior[d.1].value i = v.val
    · simp only [h, if_true, G]
    · simp [h]
  · apply Finset.sum_congr rfl; intro d _
    split_ifs <;> simp
lemma Bx_nonneg (A : DFPA K) (β : A.Profile) (hL : A.Legal β) (k : K) (x : ℚ) (c : A.Bid) :
    0 ≤ Bx A β k x c := by
  unfold Bx; split_ifs with h
  · exact (hL k ⟨x, h⟩).1.1 c
  · exact le_refl _
lemma Bx_sum (A : DFPA K) (β : A.Profile) (hL : A.Legal β) (k : K) (x : ℚ)
    (hx : x ∈ A.types k) : ∑ c, Bx A β k x c = 1 := by
  unfold Bx; rw [dif_pos hx]; exact (hL k ⟨x, hx⟩).1.2
lemma Bx_legal (A : DFPA K) (β : A.Profile) (hL : A.Legal β) (k : K) (x : ℚ) (c : A.Bid)
    (hc : x < c.val) : Bx A β k x c = 0 := by
  unfold Bx; split_ifs with h
  · exact (hL k ⟨x, h⟩).2 c hc
  · rfl
lemma mem_types_of (A : DFPA K) (ds : List (PriorAtom K)) (hA : A.prior = DFPA.coalesce ds)
    (x : K → ℚ) (hx : x ∈ ds.map PriorAtom.value) (k : K) : x k ∈ A.types k := by
  unfold DFPA.types
  rw [List.mem_toFinset, hA]
  have := (coalesce_values ds x).mpr hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp this
  exact List.mem_map.mpr ⟨d, hd, rfl⟩
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
section Raise
variable {K : Type} [Fintype K] [DecidableEq K] {bs : Finset ℚ}
def raise (T' : Finset K) (c0 c1 : {b // b ∈ bs}) : K → {b // b ∈ bs} → {b // b ∈ bs} :=
  fun k x => if k ∈ T' ∧ x = c0 then c1 else x
lemma raise_id (i : K) (T' : Finset K) (c0 c1 : {b // b ∈ bs}) (hi : i ∉ T') :
    raise T' c0 c1 i = id := by
  funext x; simp [raise, hi]
lemma dev_push_raise (P : K → {b // b ∈ bs} → ℝ) (i : K) (T' : Finset K) (c0 c1 : {b // b ∈ bs}) (hi : i ∉ T') (c : {b // b ∈ bs}) :
    deviation (fun k => push (raise T' c0 c1 k) (P k)) i c =
      fun k => push (raise T' c0 c1 k) (deviation P i c k) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp only [deviation_eq, Function.update_self, raise_id k T' c0 c1 hi, push_id]
  · simp only [deviation_eq, Function.update_of_ne hk]
end Raise
section Atom
variable {K : Type} [Fintype K] [DecidableEq K] {bs : Finset ℚ}
  (hbs : ∀ b ∈ bs, 0 ≤ b ∧ b ≤ 2)
  (val : K → ℚ) (P : K → {b // b ∈ bs} → ℝ)
  (hP0 : ∀ k c, 0 ≤ P k c) (hP1 : ∀ k, ∑ c, P k c = 1)
  (hPL : ∀ k c, val k < c.val → P k c = 0) (i : K)
include hbs hP0 hP1 hPL
noncomputable def gp (val : K → ℚ) (i : K) (a : K → {b // b ∈ bs}) : ℝ :=
  (singlePayoff Finset.univ val (fun j => (a j).val) i : ℝ)
lemma atom_bid_hi (T : Finset K) (hT : T.card ≤ 4) (hout : ∀ k, k ∉ T → val k = 0) (hiT : i ∈ T)
    (c : {b // b ∈ bs}) (hc : c.val = 2) (hvi : 3 ≤ val i) :
    1/4 ≤ expectation (deviation P i c) (gp val i) := by
  apply le_exp_of _ (dev_nonneg P hP0 i c) (dev_sum P hP1 i c)
  intro a ha
  have hai := dev_supp P i c a ha
  have hle : ∀ k, (a k).val ≤ (a i).val := fun k => by
    rw [hai, hc]; exact (hbs _ (a k).2).2
  have hlt : ∀ k, k ∉ T → (a k).val < (a i).val := by
    intro k hk
    have hki : k ≠ i := fun h => hk (h ▸ hiT)
    have hne := dev_supp_ne P i c a ha k hki
    have : ¬ val k < (a k).val := fun h => hne (hPL k _ h)
    rw [hout k hk] at this
    rw [hai, hc]; linarith
  have h1 := pay_ties val (fun j => (a j).val) i T hiT hle hlt (by rw [hai, hc]; linarith)
  have hTpos : (0:ℚ) < T.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hiT⟩
  have hT4 : (T.card : ℚ) ≤ 4 := by exact_mod_cast hT
  have h2 : (1:ℚ)/4 ≤ (val i - (a i).val) / T.card := by
    rw [hai, hc, div_le_div_iff₀ (by norm_num) hTpos]; nlinarith
  unfold gp
  have h3 := h2.trans h1
  calc (1/4:ℝ) = ((1/4:ℚ):ℝ) := by norm_num
    _ ≤ _ := Rat.cast_le.mpr h3
lemma atom_bid_zero (hval : 0 ≤ val i) (c : {b // b ∈ bs}) (hc : c.val = 0) :
    expectation (deviation P i c) (gp val i) ≤ val i / Fintype.card K := by
  apply exp_le_of _ (dev_nonneg P hP0 i c) (dev_sum P hP1 i c)
  intro a ha
  have hai := dev_supp P i c a ha
  have := pay_zero val (fun j => (a j).val) i (by simp [hai, hc]) (fun k => (hbs _ (a k).2).1) hval
  unfold gp; exact_mod_cast this
lemma atom_nonneg (c : {b // b ∈ bs}) (hc : c.val ≤ val i) :
    0 ≤ expectation (deviation P i c) (gp val i) := by
  apply le_exp_of _ (dev_nonneg P hP0 i c) (dev_sum P hP1 i c)
  intro a ha
  have hai := dev_supp P i c a ha
  have := pay_nonneg Finset.univ val (fun j => (a j).val) i (by simp [hai, hc])
  unfold gp; exact_mod_cast this
lemma atom_sole (hothers : ∀ k, k ≠ i → val k = 0) (c : {b // b ∈ bs}) (hc : c.val = 1) :
    expectation (deviation P i c) (gp val i) = val i - 1 := by
  have key : ∀ a : K → {b // b ∈ bs}, (∀ k, deviation P i c k (a k) ≠ 0) →
      gp val i a = val i - 1 := by
    intro a ha
    have hai := dev_supp P i c a ha
    have h := pay_sole val (fun j => (a j).val) i (by
      intro k hk
      have hne := dev_supp_ne P i c a ha k hk
      have : ¬ val k < (a k).val := fun h => hne (hPL k _ h)
      rw [hothers k hk] at this
      simp only [hai, hc]; linarith)
    unfold gp; rw [h, hai, hc]; push_cast; ring
  apply le_antisymm
  · exact exp_le_of _ (dev_nonneg P hP0 i c) (dev_sum P hP1 i c) _ _ (fun a ha => (key a ha).le)
  · exact le_exp_of _ (dev_nonneg P hP0 i c) (dev_sum P hP1 i c) _ _ (fun a ha => (key a ha).ge)
lemma atom_dom (hK : 50 ≤ Fintype.card K) (hvi : 50/49 ≤ val i) (c0 c1 : {b // b ∈ bs})
    (h0 : c0.val = 0) (h1 : c1.val = 1) :
    expectation (deviation P i c0) (gp val i) ≤ expectation (deviation P i c1) (gp val i) := by
  have hdev : deviation P i c1 = fun k => push ((fun k (x : {b // b ∈ bs}) =>
      if k = i then c1 else x) k) (deviation P i c0 k) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp only [if_true, deviation_eq, Function.update_self]
      rw [push_const _ (by simp [dlt])]
    · simp only [hk, if_false, deviation_eq, Function.update_of_ne hk]
      exact (push_id (P k)).symm
  rw [hdev, exp_push]
  apply exp_mono _ (dev_nonneg P hP0 i c0)
  intro a ha
  have hai := dev_supp P i c0 a ha
  have hupd : (fun k => (if k = i then c1 else a k)) = Function.update a i c1 := by
    funext k; by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  simp only [hupd]
  unfold gp
  by_cases hex : ∃ k, k ≠ i ∧ 0 < (a k).val
  · obtain ⟨k, hk, hpos⟩ := hex
    rw [pay_lose Finset.univ val (fun j => (a j).val) i k (Finset.mem_univ k)
      (by simp only [hai, h0]; exact hpos)]
    have := pay_nonneg Finset.univ val (fun j => (Function.update a i c1 j).val) i
      (by simp [h1]; linarith)
    push_cast; exact_mod_cast this
  · push Not at hex
    have hz := pay_zero val (fun j => (a j).val) i (by simp [hai, h0])
      (fun k => (hbs _ (a k).2).1) (by linarith)
    have hs := pay_sole val (fun j => (Function.update a i c1 j).val) i (by
      intro k hk
      simp only [Function.update_of_ne hk, Function.update_self, h1]
      linarith [hex k hk])
    rw [hs]
    simp only [Function.update_self, h1]
    have hK' : (50:ℚ) ≤ Fintype.card K := by exact_mod_cast hK
    have : val i / Fintype.card K ≤ val i - 1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact_mod_cast hz.trans this
lemma atom_raise_le (T' : Finset K) (c0 c1 : {b // b ∈ bs}) (h0 : c0.val = 0) (h1 : c1.val = 1)
    (hi : i ∉ T') (c : {b // b ∈ bs}) (hc : c.val ≤ val i) :
    expectation (deviation (fun k => push (raise T' c0 c1 k) (P k)) i c) (gp val i) ≤
      expectation (deviation P i c) (gp val i) := by
  rw [dev_push_raise P i T' c0 c1 hi c, exp_push]
  apply exp_mono _ (dev_nonneg P hP0 i c)
  intro a ha
  have hai := dev_supp P i c a ha
  unfold gp
  have := pay_mono val (fun j => (a j).val) (fun j => (raise T' c0 c1 j (a j)).val) i
    (by
      intro k; simp only [raise]; split_ifs with h
      · rw [h.2, h0, h1]; norm_num
      · exact le_rfl)
    (by simp [raise, hi]) (by simp [hai, hc])
  exact_mod_cast this
lemma atom_raise_ge (T' : Finset K) (c0 c1 : {b // b ∈ bs}) (h0 : c0.val = 0) (h1 : c1.val = 1)
    (hi : i ∉ T') (c : {b // b ∈ bs}) (hc : c.val ≤ val i) (h4 : val i - c.val ≤ 4) :
    expectation (deviation P i c) (gp val i) ≤
      expectation (deviation (fun k => push (raise T' c0 c1 k) (P k)) i c) (gp val i) +
        4 * ∑ k ∈ T', P k c0 := by
  rw [dev_push_raise P i T' c0 c1 hi c, exp_push]
  have hind : ∑ k ∈ T', P k c0 = expectation (deviation P i c)
      (fun a => ∑ k ∈ T', if a k = c0 then 1 else 0) := by
    rw [exp_fsum]
    apply Finset.sum_congr rfl; intro k hk
    rw [exp_ind _ (dev_nonneg P hP0 i c) (dev_sum P hP1 i c)]
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    simp [deviation_eq, Function.update_of_ne hki]
  rw [hind, ← exp_smul, ← exp_add]
  apply exp_mono _ (dev_nonneg P hP0 i c)
  intro a ha
  have hai := dev_supp P i c a ha
  unfold gp
  have hS0 : 0 ≤ ∑ k ∈ T', (if a k = c0 then (1:ℝ) else 0) :=
    Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  by_cases hex : ∃ k ∈ T', a k = c0
  · obtain ⟨k, hk, hak⟩ := hex
    have hS1 : (1:ℝ) ≤ ∑ k ∈ T', (if a k = c0 then (1:ℝ) else 0) := by
      have := Finset.single_le_sum (f := fun k => if a k = c0 then (1:ℝ) else 0)
        (fun k _ => by split_ifs <;> norm_num) hk
      simpa [hak] using this
    have hup := pay_le Finset.univ val (fun j => (a j).val) i (by simp [hai, hc])
    have hlo := pay_nonneg Finset.univ val (fun j => (raise T' c0 c1 j (a j)).val) i
      (by simp [raise, hi, hai, hc])
    have hup' : (singlePayoff Finset.univ val (fun j => (a j).val) i : ℝ) ≤ 4 := by
      have : singlePayoff Finset.univ val (fun j => (a j).val) i ≤ 4 := by
        refine hup.trans ?_; simp only [hai]; exact h4
      exact_mod_cast this
    have hlo' : (0:ℝ) ≤ (singlePayoff Finset.univ val (fun j => (raise T' c0 c1 j (a j)).val) i : ℝ) := by
      exact_mod_cast hlo
    linarith
  · push Not at hex
    have : (fun k => raise T' c0 c1 k (a k)) = a := by
      funext k; simp only [raise]; split_ifs with h
      · exact absurd h.2 (hex k h.1)
      · rfl
    rw [this]; linarith
end Atom
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
section Shift
variable {N : Type} [Fintype N] [DecidableEq N]
def vecS (H : HDFPA N) (S : Finset N) : N ⊕ Fin 50 → ℚ := fun j => match j with
  | .inl i => if i ∈ S then H.value i + 1 else 0
  | .inr _ => 0
def anch (i : N) : N ⊕ Fin 50 → ℚ := fun j => if j = Sum.inl i then 3/2 else 0
def Wt (H : HDFPA N) (j : N) : ℚ :=
  ((H.edges.filter fun e => j ∈ e.participants).map AuctionEdge.weight).sum
noncomputable def SA (H : HDFPA N) (F : (N ⊕ Fin 50 → ℚ) → ℝ) : ℝ :=
  ((shiftedAtoms H).map (fun d => (d.mass : ℝ) * F d.value)).sum
noncomputable def Tm (H : HDFPA N) : ℚ := ((shiftedAtoms H).map PriorAtom.mass).sum
lemma SA_split (H : HDFPA N) (F : (N ⊕ Fin 50 → ℚ) → ℝ) :
    SA H F = (H.edges.map (fun e => (e.weight : ℝ) * F (vecS H e.participants))).sum +
      ∑ j ∈ Finset.univ.filter (fun j => H.value j = 1/2), (Wt H j : ℝ) * F (anch j) := by
  unfold SA shiftedAtoms mergedEdges
  rw [List.map_append, List.sum_append, List.map_map, List.map_map, List.map_map]
  congr 1
  · exact list_group H.edges AuctionEdge.participants AuctionEdge.weight (fun S => F (vecS H S))
  · rw [← Finset.sum_map_toList]; rfl
lemma SA_sub (H : HDFPA N) (F F' : (N ⊕ Fin 50 → ℚ) → ℝ) :
    SA H (fun v => F v - F' v) = SA H F - SA H F' := by
  unfold SA
  have aux : ∀ (l : List (PriorAtom (N ⊕ Fin 50))),
      (l.map (fun d => (d.mass : ℝ) * (F d.value - F' d.value))).sum =
      (l.map (fun d => (d.mass : ℝ) * F d.value)).sum -
        (l.map (fun d => (d.mass : ℝ) * F' d.value)).sum := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  exact aux _
lemma SA_smul (H : HDFPA N) (r : ℝ) (F : (N ⊕ Fin 50 → ℚ) → ℝ) :
    SA H (fun v => r * F v) = r * SA H F := by
  unfold SA
  rw [← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro d _; ring
lemma list_ind_sum {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (w : α → ℚ) :
    (l.map (fun e => (w e : ℝ) * (if p e then 1 else 0))).sum = (((l.filter p).map w).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [mul_ite, mul_one, mul_zero] at ih ⊢
    push_cast at ih ⊢
    by_cases h : p a <;> simp [List.filter_cons, h, ih]
lemma edges_weight_pos (H : HDFPA N) (hH : HardFamily H) : ∀ e ∈ H.edges, 0 < e.weight :=
  fun e he => (hH.1.2.2.2.2.1 e he).2
lemma Wt_nonneg (H : HDFPA N) (hH : HardFamily H) (j : N) : 0 ≤ Wt H j := by
  unfold Wt
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact (edges_weight_pos H hH e (List.mem_filter.mp he).1).le
lemma SA_mono (H : HDFPA N) (hH : HardFamily H) (F F' : (N ⊕ Fin 50 → ℚ) → ℝ)
    (hE : ∀ e ∈ H.edges, F (vecS H e.participants) ≤ F' (vecS H e.participants))
    (hA : ∀ j, H.value j = 1/2 → F (anch j) ≤ F' (anch j)) : SA H F ≤ SA H F' := by
  rw [SA_split, SA_split]
  apply add_le_add
  · apply List.sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (hE e he) (by exact_mod_cast (edges_weight_pos H hH e he).le)
  · apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_filter] at hj
    exact mul_le_mul_of_nonneg_left (hA j hj.2) (by exact_mod_cast Wt_nonneg H hH j)
lemma Tm_cast (H : HDFPA N) : (Tm H : ℝ) = SA H (fun _ => 1) := by
  unfold Tm SA
  rw [Rat.cast_list_sum, List.map_map]
  congr 1; apply List.map_congr_left; intro d _; simp
lemma Tm_pos (H : HDFPA N) (hH : HardFamily H) : 0 < Tm H := by
  have h : (0:ℝ) < Tm H := by
    rw [Tm_cast, SA_split]
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => H.value j = 1/2), (Wt H j : ℝ) * 1 :=
      Finset.sum_nonneg fun j _ => by simpa using (by exact_mod_cast Wt_nonneg H hH j : (0:ℝ) ≤ Wt H j)
    have h1 : 0 < (H.edges.map (fun e => (e.weight : ℝ) * 1)).sum := by
      obtain ⟨i⟩ := hH.1.1
      obtain ⟨e, he, -⟩ := hH.1.2.2.2.2.2 i
      apply List.sum_pos
      · intro x hx
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
        simpa using (by exact_mod_cast edges_weight_pos H hH e' he' : (0:ℝ) < e'.weight)
      · intro h0; rw [List.map_eq_nil_iff] at h0; rw [h0] at he; simp at he
    linarith
  exact_mod_cast h
lemma norm_sum {K : Type} (l : List (PriorAtom K)) (T : ℚ) (F : (K → ℚ) → ℝ) :
    ((l.map (fun d => (⟨d.value, d.mass / T⟩ : PriorAtom K))).map
      (fun d => (d.mass : ℝ) * F d.value)).sum =
      (l.map (fun d => (d.mass : ℝ) * F d.value)).sum / T := by
  rw [List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro d _; simp; ring
lemma prior_eq (H : HDFPA N) : (shiftedDFPA H).prior = DFPA.coalesce ((shiftedAtoms H).map
    fun d => (⟨d.value, d.mass / Tm H⟩ : PriorAtom (N ⊕ Fin 50))) := rfl
lemma pU_shift (H : HDFPA N) (hH : HardFamily H) (β : (shiftedDFPA H).Profile)
    (k : N ⊕ Fin 50) (v : (shiftedDFPA H).TypeAt k) (b : (shiftedDFPA H).Bid) :
    (shiftedDFPA H).pureUtility β k v b =
      SA H (fun val => if val k = v.val then G (shiftedDFPA H) β k b val else 0) /
      SA H (fun val => if val k = v.val then 1 else 0) := by
  rw [pU_list, prior_eq,
    coalesce_sum _ (fun val => if val k = v.val then G (shiftedDFPA H) β k b val else 0),
    coalesce_sum _ (fun val => if val k = v.val then (1:ℝ) else 0),
    norm_sum _ _ (fun val => if val k = v.val then G (shiftedDFPA H) β k b val else 0),
    norm_sum _ _ (fun val => if val k = v.val then (1:ℝ) else 0)]
  have hT : ((Tm H : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (Tm_pos H hH).ne'
  rw [div_div_div_cancel_right₀ hT]
  rfl
lemma vals_norm (H : HDFPA N) (x : N ⊕ Fin 50 → ℚ) (hx : x ∈ (shiftedAtoms H).map PriorAtom.value) :
    x ∈ ((shiftedAtoms H).map fun d => (⟨d.value, d.mass / Tm H⟩ : PriorAtom (N ⊕ Fin 50))).map
      PriorAtom.value := by
  rw [List.map_map]; exact hx
lemma vecS_mem (H : HDFPA N) (e : AuctionEdge N) (he : e ∈ H.edges) :
    vecS H e.participants ∈ (shiftedAtoms H).map PriorAtom.value := by
  unfold shiftedAtoms
  rw [List.map_append]
  apply List.mem_append_left
  rw [List.map_map]
  apply List.mem_map.mpr
  refine ⟨⟨e.participants, ((H.edges.filter fun e' => e'.participants = e.participants).map
    AuctionEdge.weight).sum⟩, ?_, rfl⟩
  unfold mergedEdges
  exact List.mem_map.mpr ⟨e.participants, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨e, he, rfl⟩), rfl⟩
lemma anch_mem (H : HDFPA N) (j : N) (hj : H.value j = 1/2) :
    anch j ∈ (shiftedAtoms H).map PriorAtom.value := by
  unfold shiftedAtoms
  rw [List.map_append]
  apply List.mem_append_right
  rw [List.map_map]
  apply List.mem_map.mpr
  exact ⟨j, Finset.mem_toList.mpr (by simp [hj]), rfl⟩
lemma types_vecS (H : HDFPA N) (e : AuctionEdge N) (he : e ∈ H.edges) (k : N ⊕ Fin 50) :
    vecS H e.participants k ∈ (shiftedDFPA H).types k :=
  mem_types_of _ _ (prior_eq H) _ (vals_norm H _ (vecS_mem H e he)) k
lemma types_anch (H : HDFPA N) (j : N) (hj : H.value j = 1/2) (k : N ⊕ Fin 50) :
    anch j k ∈ (shiftedDFPA H).types k :=
  mem_types_of _ _ (prior_eq H) _ (vals_norm H _ (anch_mem H j hj)) k
lemma bids_eq (H : HDFPA N) : (shiftedDFPA H).bids = {0, 1, 2} := rfl
lemma hbs3 (H : HDFPA N) : ∀ b ∈ (shiftedDFPA H).bids, 0 ≤ b ∧ b ≤ 2 := by
  intro b hb; rw [bids_eq] at hb; simp at hb; rcases hb with rfl | rfl | rfl <;> norm_num
def c0 (H : HDFPA N) : (shiftedDFPA H).Bid := ⟨0, by rw [bids_eq]; simp⟩
def c1 (H : HDFPA N) : (shiftedDFPA H).Bid := ⟨1, by rw [bids_eq]; simp⟩
def c2 (H : HDFPA N) : (shiftedDFPA H).Bid := ⟨2, by rw [bids_eq]; simp⟩
lemma sum_B3 (H : HDFPA N) (f : (shiftedDFPA H).Bid → ℝ) :
    ∑ c, f c = f (c0 H) + f (c1 H) + f (c2 H) := by
  have : (Finset.univ : Finset (shiftedDFPA H).Bid) = {c0 H, c1 H, c2 H} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    have hx' : x ∈ ({0, 1, 2} : Finset ℚ) := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  rw [this, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [c1, c2]
  · simp [c0, c1, c2]
lemma card_ge (N : Type) [Fintype N] : 50 ≤ Fintype.card (N ⊕ Fin 50) := by
  simp [Fintype.card_sum]
lemma mix (H : HDFPA N) (ε : ℝ) (β : (shiftedDFPA H).Profile) (hβ : (shiftedDFPA H).IsMBNE ε β)
    (k : N ⊕ Fin 50) (v : (shiftedDFPA H).TypeAt k) (bstar : (shiftedDFPA H).Bid) :
    β k v (c0 H) * ((shiftedDFPA H).pureUtility β k v bstar -
      (shiftedDFPA H).pureUtility β k v (c0 H)) ≤ ε := by
  have hU := hβ.2 k v
  have hL := (hβ.1 k v).1
  have hsum := hL.2
  rw [sum_B3] at hsum
  have hu : (shiftedDFPA H).utility β k v = β k v (c0 H) * (shiftedDFPA H).pureUtility β k v (c0 H)
      + β k v (c1 H) * (shiftedDFPA H).pureUtility β k v (c1 H)
      + β k v (c2 H) * (shiftedDFPA H).pureUtility β k v (c2 H) := by
    unfold DFPA.utility; rw [sum_B3]
  have h1 := hU (c1 H); have h2 := hU (c2 H); have hs := hU bstar
  rw [hu] at h1 h2 hs
  have p0 := hL.1 (c0 H); have p1 := hL.1 (c1 H); have p2 := hL.1 (c2 H)
  set U := β k v (c0 H) * (shiftedDFPA H).pureUtility β k v (c0 H) + β k v (c1 H) *
    (shiftedDFPA H).pureUtility β k v (c1 H) + β k v (c2 H) * (shiftedDFPA H).pureUtility β k v (c2 H)
  have hUU : (β k v (c0 H) + β k v (c1 H) + β k v (c2 H)) * U = U := by rw [hsum, one_mul]
  have e1 := mul_le_mul_of_nonneg_left h1 p1
  have e2 := mul_le_mul_of_nonneg_left h2 p2
  have e3 := mul_le_mul_of_nonneg_left hs p0
  have : β k v (c0 H) * (shiftedDFPA H).pureUtility β k v bstar + β k v (c1 H) *
      (shiftedDFPA H).pureUtility β k v (c1 H) + β k v (c2 H) * (shiftedDFPA H).pureUtility β k v (c2 H)
      - ε ≤ U := by
    have hee : (β k v (c0 H) + β k v (c1 H) + β k v (c2 H)) * ε = ε := by rw [hsum, one_mul]
    linarith
  linarith
end Shift
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
section SolA
variable {N : Type} [Fintype N] [DecidableEq N]
lemma vecS_inl (H : HDFPA N) (S : Finset N) (j : N) :
    vecS H S (Sum.inl j) = if j ∈ S then H.value j + 1 else 0 := rfl
lemma vecS_inr (H : HDFPA N) (S : Finset N) (d : Fin 50) : vecS H S (Sum.inr d) = 0 := rfl
lemma value_nonneg (H : HDFPA N) (hH : HardFamily H) (j : N) : 0 ≤ H.value j :=
  (hH.1.2.2.2.1 j).1
lemma value_cases (H : HDFPA N) (hH : HardFamily H) (j : N) :
    H.value j = 1/2 ∨ H.value j = 2 ∨ H.value j = 3 ∨ H.value j = 4 := by
  have := hH.2.2.1 j
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  exact this
lemma vecS_nonneg (H : HDFPA N) (hH : HardFamily H) (S : Finset N) (k : N ⊕ Fin 50) :
    0 ≤ vecS H S k := by
  rcases k with j | d
  · rw [vecS_inl]; split_ifs
    · linarith [value_nonneg H hH j]
    · exact le_rfl
  · rw [vecS_inr]
lemma anch_nonneg (j : N) (k : N ⊕ Fin 50) : 0 ≤ anch j k := by
  unfold anch; split_ifs <;> norm_num
lemma Wt_pos (H : HDFPA N) (hH : HardFamily H) (i : N) : 0 < Wt H i := by
  unfold Wt
  obtain ⟨e, he, hie⟩ := hH.1.2.2.2.2.2 i
  apply List.sum_pos
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    exact edges_weight_pos H hH e' (List.mem_filter.mp he').1
  · intro h0; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h0
    exact (h0 e he) (by simpa using hie)
lemma edges_M (H : HDFPA N) (hH : HardFamily H) (i : N) :
    (H.edges.map (fun e => (e.weight : ℝ) *
      (if vecS H e.participants (Sum.inl i) = H.value i + 1 then 1 else 0))).sum = (Wt H i : ℝ) := by
  have hv : H.value i + 1 ≠ 0 := by linarith [value_nonneg H hH i]
  have : ∀ e : AuctionEdge N, (if vecS H e.participants (Sum.inl i) = H.value i + 1 then (1:ℝ) else 0)
      = if i ∈ e.participants then 1 else 0 := by
    intro e; rw [vecS_inl]; by_cases h : i ∈ e.participants
    · simp [h]
    · simp [h, Ne.symm hv]
  simp only [this]
  rw [list_ind_sum]; rfl
lemma SA_M_pos (H : HDFPA N) (hH : HardFamily H) (i : N) :
    0 < SA H (fun val => if val (Sum.inl i) = H.value i + 1 then 1 else 0) := by
  rw [SA_split, edges_M H hH i]
  have h1 : (0:ℝ) < Wt H i := by exact_mod_cast Wt_pos H hH i
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => H.value j = 1/2), (Wt H j : ℝ) *
      (if anch j (Sum.inl i) = H.value i + 1 then 1 else 0) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast Wt_nonneg H hH j)
      (by split_ifs <;> norm_num)
  linarith
variable (H : HDFPA N) (hH : HardFamily H) (β : (shiftedDFPA H).Profile)
  (hL : (shiftedDFPA H).Legal β)
noncomputable def PP (val : N ⊕ Fin 50 → ℚ) : N ⊕ Fin 50 → (shiftedDFPA H).Bid → ℝ :=
  fun k => Bx (shiftedDFPA H) β k (val k)
lemma G_eq (i : N ⊕ Fin 50) (c : (shiftedDFPA H).Bid) (val : N ⊕ Fin 50 → ℚ) :
    G (shiftedDFPA H) β i c val = expectation (deviation (PP H β val) i c) (gp val i) := rfl
include hL in
lemma PP0 (val : N ⊕ Fin 50 → ℚ) : ∀ k c, 0 ≤ PP H β val k c :=
  fun k c => Bx_nonneg _ β hL k _ c
include hL in
lemma PP1 (val : N ⊕ Fin 50 → ℚ) (hm : ∀ k, val k ∈ (shiftedDFPA H).types k) :
    ∀ k, ∑ c, PP H β val k c = 1 :=
  fun k => Bx_sum _ β hL k _ (hm k)
include hL in
lemma PPL (val : N ⊕ Fin 50 → ℚ) : ∀ k c, val k < c.val → PP H β val k c = 0 :=
  fun k c h => Bx_legal _ β hL k _ c h
lemma c0v : (c0 H).val = 0 := rfl
lemma c1v : (c1 H).val = 1 := rfl
lemma c2v : (c2 H).val = 2 := rfl
include hH hL in
lemma gap_hi (i : N) (e : AuctionEdge N) (he : e ∈ H.edges) (hie : i ∈ e.participants)
    (hv : 2 ≤ H.value i) :
    3/20 ≤ G (shiftedDFPA H) β (Sum.inl i) (c2 H) (vecS H e.participants) -
      G (shiftedDFPA H) β (Sum.inl i) (c0 H) (vecS H e.participants) := by
  set val := vecS H e.participants
  have hm := types_vecS H e he
  have hvi : val (Sum.inl i) = H.value i + 1 := by simp [val, vecS_inl, hie]
  have hv4 : H.value i ≤ 4 := (hH.1.2.2.2.1 i).2
  rw [G_eq, G_eq]
  have hA := atom_bid_hi (hbs3 H) val (PP H β val) (PP0 H β hL val) (PP1 H β hL val hm)
    (PPL H β hL val) (Sum.inl i) (e.participants.map ⟨Sum.inl, Sum.inl_injective⟩)
    (by rw [Finset.card_map]; exact hH.2.2.2 e he)
    (by
      intro k hk
      rcases k with j | d
      · simp only [val, vecS_inl]
        rw [if_neg]; intro hj; apply hk; simp [hj]
      · rfl)
    (by simp [hie]) (c2 H) rfl (by rw [hvi]; linarith)
  have hB := atom_bid_zero (hbs3 H) val (PP H β val) (PP0 H β hL val) (PP1 H β hL val hm)
    (PPL H β hL val) (Sum.inl i) (by rw [hvi]; linarith) (c0 H) rfl
  have hK : (50:ℝ) ≤ Fintype.card (N ⊕ Fin 50) := by exact_mod_cast card_ge N
  have : ((val (Sum.inl i) : ℚ) : ℝ) / Fintype.card (N ⊕ Fin 50) ≤ 1/10 := by
    rw [div_le_iff₀ (by linarith), hvi]; push_cast
    have : (H.value i : ℝ) ≤ 4 := by exact_mod_cast hv4
    nlinarith
  push_cast at hB
  linarith
include hH hL in
lemma gap_half (i : N) (val : N ⊕ Fin 50 → ℚ) (hm : ∀ k, val k ∈ (shiftedDFPA H).types k)
    (hnn : ∀ k, 0 ≤ val k) (hvi : val (Sum.inl i) = 3/2) :
    (if val = anch i then (47/100 : ℝ) else -3/100) ≤
      G (shiftedDFPA H) β (Sum.inl i) (c1 H) val - G (shiftedDFPA H) β (Sum.inl i) (c0 H) val := by
  rw [G_eq, G_eq]
  have hB := atom_bid_zero (hbs3 H) val (PP H β val) (PP0 H β hL val) (PP1 H β hL val hm)
    (PPL H β hL val) (Sum.inl i) (hnn _) (c0 H) rfl
  have hK : (50:ℝ) ≤ Fintype.card (N ⊕ Fin 50) := by exact_mod_cast card_ge N
  have hB' : ((val (Sum.inl i) : ℚ) : ℝ) / Fintype.card (N ⊕ Fin 50) ≤ 3/100 := by
    rw [div_le_iff₀ (by linarith), hvi]; push_cast; nlinarith
  split_ifs with ha
  · have hS := atom_sole (hbs3 H) val (PP H β val) (PP0 H β hL val) (PP1 H β hL val hm)
      (PPL H β hL val) (Sum.inl i) (by intro k hk; rw [ha]; simp [anch, hk]) (c1 H) rfl
    rw [hS, hvi]; push_cast; linarith
  · have hN := atom_nonneg (hbs3 H) val (PP H β val) (PP0 H β hL val) (PP1 H β hL val hm)
      (PPL H β hL val) (Sum.inl i) (c1 H) (by rw [hvi, c1v]; norm_num)
    linarith
include hH in
lemma suppress (ε : ℝ) (hε : 0 ≤ ε) (hβ : (shiftedDFPA H).IsMBNE ε β) (i : N) :
    shiftedProbability H β i 0 ≤ 10 * ε := by
  have hL := hβ.1
  unfold shiftedProbability
  split_ifs with hv hb
  · set vT : (shiftedDFPA H).TypeAt (Sum.inl i) := ⟨_, hv⟩
    have hz : β (Sum.inl i) vT ⟨0, hb⟩ = β (Sum.inl i) vT (c0 H) := rfl
    rw [hz]
    have hz0 : 0 ≤ β (Sum.inl i) vT (c0 H) := (hL _ vT).1.1 _
    have hMpos := SA_M_pos H hH i
    have hiGap : 2 ≤ H.value i → 1/10 ≤ (shiftedDFPA H).pureUtility β (Sum.inl i) vT (c2 H) -
        (shiftedDFPA H).pureUtility β (Sum.inl i) vT (c0 H) := by
      intro h2
      rw [pU_shift H hH, pU_shift H hH, ← sub_div, ← SA_sub, le_div_iff₀ hMpos, ← SA_smul]
      apply SA_mono H hH
      · intro e he
        by_cases hie : i ∈ e.participants
        · have hx : vecS H e.participants (Sum.inl i) = H.value i + 1 := by simp [vecS_inl, hie]
          simp only [vT, hx, if_true]
          have := gap_hi H hH β hL i e he hie h2
          linarith
        · have hx : vecS H e.participants (Sum.inl i) ≠ H.value i + 1 := by
            rw [vecS_inl, if_neg hie]; linarith
          simp only [vT, hx, if_false]; norm_num
      · intro j _
        have hx : anch j (Sum.inl i) ≠ H.value i + 1 := by
          unfold anch; split_ifs <;> linarith
        simp only [vT, hx, if_false]; norm_num
    have gap : ∃ bstar, 1/10 ≤ (shiftedDFPA H).pureUtility β (Sum.inl i) vT bstar -
        (shiftedDFPA H).pureUtility β (Sum.inl i) vT (c0 H) := by
      rcases value_cases H hH i with h | h | h | h
      · 
        refine ⟨c1 H, ?_⟩
        rw [pU_shift H hH, pU_shift H hH, ← sub_div, ← SA_sub, le_div_iff₀ hMpos]
        simp only [vT, h]
        set M := (fun val : N ⊕ Fin 50 → ℚ => if val (Sum.inl i) = (1/2 : ℚ) + 1 then (1:ℝ) else 0)
        have hM : SA H M = 2 * Wt H i := by
          rw [SA_split]
          have h1 := edges_M H hH i; rw [h] at h1; rw [h1]
          rw [Finset.sum_eq_single i]
          · simp [M, anch]; norm_num; ring
          · intro j _ hji
            simp [M, anch, Ne.symm hji]; norm_num
          · intro hi; simp [h] at hi
        set Fl := (fun val : N ⊕ Fin 50 → ℚ => if val (Sum.inl i) = (1/2 : ℚ) + 1 then
          (if val = anch i then (47/100 : ℝ) else -3/100) else 0)
        have hmono : SA H Fl ≤ SA H (fun v => (if v (Sum.inl i) = (1/2:ℚ) + 1 then
            G (shiftedDFPA H) β (Sum.inl i) (c1 H) v else 0) - (if v (Sum.inl i) = (1/2:ℚ) + 1 then
            G (shiftedDFPA H) β (Sum.inl i) (c0 H) v else 0)) := by
          apply SA_mono H hH
          · intro e he
            simp only [Fl]
            by_cases hx : vecS H e.participants (Sum.inl i) = 1/2 + 1
            · simp only [hx, if_true]
              exact gap_half H hH β hL i _ (types_vecS H e he) (vecS_nonneg H hH _)
                (by rw [hx]; norm_num)
            · simp only [hx, if_false]; norm_num
          · intro j hj
            simp only [Fl]
            by_cases hx : anch j (Sum.inl i) = 1/2 + 1
            · simp only [hx, if_true]
              exact gap_half H hH β hL i _ (types_anch H j hj) (anch_nonneg j)
                (by rw [hx]; norm_num)
            · simp only [hx, if_false]; norm_num
        have hFl : 47/100 * (Wt H i : ℝ) - 3/100 * Wt H i ≤ SA H Fl := by
          rw [SA_split]
          rw [Finset.sum_eq_single i]
          · have hai : Fl (anch i) = 47/100 := by simp [Fl, anch]; norm_num
            rw [hai]
            have hE : -(3/100) * (Wt H i : ℝ) ≤ (H.edges.map (fun e => (e.weight : ℝ) *
                Fl (vecS H e.participants))).sum := by
              have h1 := edges_M H hH i; rw [h] at h1
              rw [← h1, ← List.sum_map_mul_left]
              apply List.sum_le_sum
              intro e he
              have hw : (0:ℝ) ≤ e.weight := by exact_mod_cast (edges_weight_pos H hH e he).le
              simp only [Fl]
              split_ifs <;> nlinarith
            linarith
          · intro j _ hji
            have : Fl (anch j) = 0 := by simp [Fl, anch, Ne.symm hji]; norm_num
            rw [this, mul_zero]
          · intro hi; simp [h] at hi
        have hW : (0:ℝ) < Wt H i := by exact_mod_cast Wt_pos H hH i
        rw [hM]; linarith
      · exact ⟨c2 H, hiGap (by norm_num [h])⟩
      · exact ⟨c2 H, hiGap (by norm_num [h])⟩
      · exact ⟨c2 H, hiGap (by norm_num [h])⟩
    obtain ⟨bstar, hg⟩ := gap
    have hmix := mix H ε β hβ (Sum.inl i) vT bstar
    nlinarith
  · exact absurd (by rw [bids_eq]; simp) hb
  · linarith
end SolA
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
lemma mem_filter_any {α : Type} (p : α → Prop) (inst : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter
section Transfer
variable {N : Type} [Fintype N] [DecidableEq N]
lemma pay_transfer (H : HDFPA N) (S : Finset N) (i : N) (hi : i ∈ S) (x : N → ℚ)
    (hx : ∀ j, 0 ≤ x j) :
    singlePayoff S H.value x i = singlePayoff Finset.univ (vecS H S)
      (Sum.elim (fun j => if j ∈ S then x j + 1 else 0) (fun _ => 0)) (Sum.inl i) := by
  set y : N ⊕ Fin 50 → ℚ := Sum.elim (fun j => if j ∈ S then x j + 1 else 0) (fun _ => 0)
  have hyi : y (Sum.inl i) = x i + 1 := by simp [y, hi]
  have hcond : (i ∈ S ∧ ∀ j ∈ S, x j ≤ x i) ↔
      (Sum.inl i ∈ (Finset.univ : Finset (N ⊕ Fin 50)) ∧ ∀ k ∈ Finset.univ, y k ≤ y (Sum.inl i)) := by
    constructor
    · rintro ⟨-, h⟩
      refine ⟨Finset.mem_univ _, fun k _ => ?_⟩
      rw [hyi]
      rcases k with j | d
      · simp only [y, Sum.elim_inl]; split_ifs with hj
        · linarith [h j hj]
        · linarith [hx i]
      · simp only [y, Sum.elim_inr]; linarith [hx i]
    · rintro ⟨-, h⟩
      refine ⟨hi, fun j hj => ?_⟩
      have := h (Sum.inl j) (Finset.mem_univ _)
      rw [hyi] at this; simp only [y, Sum.elim_inl, if_pos hj] at this; linarith
  unfold singlePayoff
  by_cases hw : i ∈ S ∧ ∀ j ∈ S, x j ≤ x i
  · rw [if_pos hw, if_pos (hcond.mp hw)]
    have hv : vecS H S (Sum.inl i) = H.value i + 1 := by simp [vecS, hi]
    rw [hv, hyi]
    rw [show H.value i + 1 - (x i + 1) = H.value i - x i by ring]
    congr 2
    · apply Finset.card_bij (fun j _ => Sum.inl j)
      · intro j hj
        rw [mem_filter_any] at hj ⊢
        refine ⟨Finset.mem_univ _, fun k _ => ?_⟩
        rcases k with j' | d
        · simp only [y, Sum.elim_inl, if_pos hj.1]; split_ifs with hj'
          · linarith [hj.2 j' hj']
          · linarith [hx j]
        · simp only [y, Sum.elim_inl, Sum.elim_inr, if_pos hj.1]; linarith [hx j]
      · intro a _ b _ h; exact Sum.inl_injective h
      · intro k hk
        rw [mem_filter_any] at hk
        rcases k with j | d
        · by_cases hjS : j ∈ S
          · refine ⟨j, ?_, rfl⟩
            rw [mem_filter_any]
            refine ⟨hjS, fun k hk' => ?_⟩
            have := hk.2 (Sum.inl k) (Finset.mem_univ _)
            simp only [y, Sum.elim_inl, if_pos hk', if_pos hjS] at this; linarith
          · exfalso
            have := hk.2 (Sum.inl i) (Finset.mem_univ _)
            simp only [y, Sum.elim_inl, if_pos hi, if_neg hjS] at this; linarith [hx i]
        · exfalso
          have := hk.2 (Sum.inl i) (Finset.mem_univ _)
          simp only [y, Sum.elim_inl, Sum.elim_inr, if_pos hi] at this; linarith [hx i]
  · rw [if_neg hw, if_neg (fun h => hw (hcond.mpr h))]
variable (H : HDFPA N) (hH : HardFamily H)
def h0 : H.Bid := ⟨0, by rw [hH.2.1]; simp⟩
def h1 : H.Bid := ⟨1, by rw [hH.2.1]; simp⟩
include hH in
lemma HB_val (b : H.Bid) : b.val = 0 ∨ b.val = 1 := by
  have h2 := b.2
  have : b.val ∈ ({0, 1} : Finset ℚ) := hH.2.1 ▸ h2
  simpa using this
include hH in
lemma HB_cases (b : H.Bid) : b = h0 H hH ∨ b = h1 H hH := by
  rcases HB_val H hH b with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h
include hH in
lemma sum_HB (f : H.Bid → ℝ) : ∑ b, f b = f (h0 H hH) + f (h1 H hH) := by
  have : (Finset.univ : Finset H.Bid) = {h0 H hH, h1 H hH} := by
    ext b; simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact HB_cases H hH b
  rw [this, Finset.sum_insert, Finset.sum_singleton]
  simp [h0, h1, Subtype.ext_iff]
lemma B3_cases (c : (shiftedDFPA H).Bid) : c = c0 H ∨ c = c1 H ∨ c = c2 H := by
  obtain ⟨x, hx⟩ := c
  have hx' : x ∈ ({0, 1, 2} : Finset ℚ) := hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl
def plusOne : H.Bid → (shiftedDFPA H).Bid := fun b => if b.val = 1 then c2 H else c1 H
def fS (S : Finset N) (j : N) : H.Bid → (shiftedDFPA H).Bid :=
  if j ∈ S then plusOne H else fun _ => c0 H
noncomputable def Qe (S : Finset N) (q : N → H.Bid → ℝ) : N ⊕ Fin 50 → (shiftedDFPA H).Bid → ℝ :=
  Sum.elim (fun j => push (fS H S j) (q j)) (fun _ => dlt (c0 H))
include hH in
lemma plusOne_val (b : H.Bid) : (plusOne H b).val = b.val + 1 := by
  unfold plusOne
  rcases HB_val H hH b with h | h
  · rw [if_neg (by rw [h]; norm_num), h, c1v]; norm_num
  · rw [if_pos h, h, c2v]; norm_num
include hH in
lemma Eh_transfer (S : Finset N) (i : N) (hi : i ∈ S) (q : N → H.Bid → ℝ) :
    expectation q (fun b => (singlePayoff S H.value (fun j => (b j).val) i : ℝ)) =
      expectation (Qe H S q) (gp (vecS H S) (Sum.inl i)) := by
  unfold Qe
  rw [exp_push_sum]
  congr 1; funext b
  unfold gp
  rw [pay_transfer H S i hi _ (fun j => by rcases HB_val H hH (b j) with h | h <;> rw [h] <;> norm_num)]
  congr 3
  funext k
  rcases k with j | d
  · simp only [Sum.elim_inl, fS]
    split_ifs with hj
    · exact (plusOne_val H hH (b j)).symm
    · rfl
  · rfl
end Transfer
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
section Prof
variable {N : Type} [Fintype N] [DecidableEq N] (H : HDFPA N) (hH : HardFamily H)
  (β : (shiftedDFPA H).Profile) (hL : (shiftedDFPA H).Legal β)
lemma c01 : c0 H ≠ c1 H := by simp [c0, c1]
lemma c02 : c0 H ≠ c2 H := by simp [c0, c2]
lemma c12 : c1 H ≠ c2 H := by simp [c1, c2]
lemma sp_eq (j : N) (hv : H.value j + 1 ∈ (shiftedDFPA H).types (Sum.inl j))
    (c : (shiftedDFPA H).Bid) :
    shiftedProbability H β j c.val = Bx (shiftedDFPA H) β (Sum.inl j) (H.value j + 1) c := by
  unfold shiftedProbability; rw [dif_pos hv, dif_pos c.2]; unfold Bx; rw [dif_pos hv]
include hL in
lemma Bx_zero (k : N ⊕ Fin 50) (hm : (0:ℚ) ∈ (shiftedDFPA H).types k) :
    Bx (shiftedDFPA H) β k 0 = dlt (c0 H) := by
  have hs := Bx_sum _ β hL k 0 hm
  rw [sum_B3] at hs
  have z1 := Bx_legal _ β hL k 0 (c1 H) (by rw [c1v]; norm_num)
  have z2 := Bx_legal _ β hL k 0 (c2 H) (by rw [c2v]; norm_num)
  funext c
  rcases B3_cases H c with rfl | rfl | rfl
  · simp only [dlt, if_true]; linarith
  · simp only [dlt, if_neg (c01 H).symm]; exact z1
  · simp only [dlt, if_neg (c02 H).symm]; exact z2
lemma sigma_val (j : N) (b : H.Bid) : pullBackShifted H β j b =
    if b.val = 1 then shiftedProbability H β j 2 else 1 - shiftedProbability H β j 2 := rfl
include hH in
lemma sigma_sum (j : N) : ∑ b, pullBackShifted H β j b = 1 := by
  rw [sum_HB H hH]; simp only [sigma_val, h0, h1]; norm_num
noncomputable def Phat (S : Finset N) (i : N) : N ⊕ Fin 50 → (shiftedDFPA H).Bid → ℝ :=
  fun k => push (raise ((S.erase i).map ⟨Sum.inl, Sum.inl_injective⟩) (c0 H) (c1 H) k)
    (PP H β (vecS H S) k)
lemma inl_notin (S : Finset N) (i : N) :
    (Sum.inl i : N ⊕ Fin 50) ∉ (S.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
include hH hL in
lemma Qe_dev (e : AuctionEdge N) (he : e ∈ H.edges) (i : N) (hi : i ∈ e.participants)
    (r : H.Bid) :
    Qe H e.participants (deviation (pullBackShifted H β) i r) =
      deviation (Phat H β e.participants i) (Sum.inl i) (plusOne H r) := by
  unfold Phat
  rw [dev_push_raise _ _ _ _ _ (inl_notin e.participants i)]
  funext k c
  rcases k with j | d
  · simp only [Qe, Sum.elim_inl]
    by_cases hj : j = i
    · subst hj
      simp only [deviation_eq, Function.update_self, fS, if_pos hi, push_dlt]
      rw [raise_id _ _ _ _ (inl_notin e.participants j)]; rfl
    · have hne : (Sum.inl j : N ⊕ Fin 50) ≠ Sum.inl i := fun h => hj (Sum.inl_injective h)
      simp only [deviation_eq, Function.update_of_ne hj, Function.update_of_ne hne]
      by_cases hjS : j ∈ e.participants
      · have hT : (Sum.inl j : N ⊕ Fin 50) ∈ (e.participants.erase i).map
            ⟨Sum.inl, Sum.inl_injective⟩ := by simp [hjS, hj]
        have hv : vecS H e.participants (Sum.inl j) = H.value j + 1 := by simp [vecS, hjS]
        have hm : H.value j + 1 ∈ (shiftedDFPA H).types (Sum.inl j) :=
          hv ▸ types_vecS H e he (Sum.inl j)
        have hs : shiftedProbability H β j 2 = Bx (shiftedDFPA H) β (Sum.inl j) (H.value j + 1) (c2 H) :=
          sp_eq H β j hm (c2 H)
        have hsum := Bx_sum _ β hL (Sum.inl j) _ hm
        rw [sum_B3] at hsum
        simp only [fS, if_pos hjS, push, PP, hv]
        rw [sum_HB H hH, sum_B3 H]
        simp only [sigma_val, raise, hT, true_and, hs]
        have p0 : plusOne H (h0 H hH) = c1 H := by simp [plusOne, h0]
        have p1 : plusOne H (h1 H hH) = c2 H := by simp [plusOne, h1]
        rw [p0, p1]
        have v0 : (h0 H hH).val = 0 := rfl
        have v1 : (h1 H hH).val = 1 := rfl
        simp only [v0, v1]
        have hn := (c01 H).symm; have hn2 := (c02 H).symm; have hn3 := (c12 H).symm
        have hp1 := c01 H; have hp2 := c02 H; have hp3 := c12 H
        have hz01 : (0:ℚ) ≠ 1 := by norm_num
        rcases B3_cases H c with rfl | rfl | rfl
        · simp only [hn, hn2, hn3, hp1, hp2, hp3, if_true, if_false, hz01]; linarith
        · simp only [hn, hn2, hn3, hp1, hp2, hp3, if_true, if_false, hz01]; linarith
        · simp only [hn, hn2, hn3, hp1, hp2, hp3, if_true, if_false, hz01]; linarith
      · have hT : (Sum.inl j : N ⊕ Fin 50) ∉ (e.participants.erase i).map
            ⟨Sum.inl, Sum.inl_injective⟩ := by simp [hjS]
        simp only [fS, if_neg hjS]
        rw [push_const _ (sigma_sum H hH β j), raise_id _ _ _ _ hT, push_id]
        have hv : vecS H e.participants (Sum.inl j) = 0 := by simp [vecS, hjS]
        have hm : (0:ℚ) ∈ (shiftedDFPA H).types (Sum.inl j) := hv ▸ types_vecS H e he (Sum.inl j)
        simp only [PP, hv]
        rw [Bx_zero H β hL _ hm]
  · have hne : (Sum.inr d : N ⊕ Fin 50) ≠ Sum.inl i := Sum.inr_ne_inl
    have hT : (Sum.inr d : N ⊕ Fin 50) ∉ (e.participants.erase i).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by simp
    simp only [Qe, Sum.elim_inr, deviation_eq, Function.update_of_ne hne]
    rw [raise_id _ _ _ _ hT, push_id]
    have hv : vecS H e.participants (Sum.inr d) = 0 := rfl
    have hm : (0:ℚ) ∈ (shiftedDFPA H).types (Sum.inr d) := hv ▸ types_vecS H e he (Sum.inr d)
    simp only [PP, hv]
    rw [Bx_zero H β hL _ hm]
end Prof
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
section Final
variable {N : Type} [Fintype N] [DecidableEq N] (H : HDFPA N) (hH : HardFamily H)
  (β : (shiftedDFPA H).Profile)
noncomputable def Eh (e : AuctionEdge N) (q : H.Profile) (i : N) : ℝ :=
  expectation q (fun b => (singlePayoff e.participants H.value (fun j => (b j).val) i : ℝ))
lemma util_list (q : H.Profile) (i : N) :
    H.utility q i = (H.edges.map (fun e => (e.weight : ℝ) * Eh H e q i)).sum := by
  unfold HDFPA.utility HDFPA.edgeUtility HDFPA.edge
  exact Fin.sum_univ_fun_getElem H.edges (fun e => (e.weight : ℝ) * Eh H e q i)
lemma incW (i : N) : H.incidentWeight i = (Wt H i : ℝ) := by
  unfold HDFPA.incidentWeight HDFPA.edge
  refine Eq.trans (Fin.sum_univ_fun_getElem H.edges
    (fun e => if i ∈ e.participants then (e.weight : ℝ) else 0)) ?_
  unfold Wt
  rw [← list_ind_sum]
  congr 1; apply List.map_congr_left; intro e _; split_ifs <;> simp
lemma Eh_zero (e : AuctionEdge N) (i : N) (hi : i ∉ e.participants) (q : H.Profile) :
    Eh H e q i = 0 := by
  unfold Eh
  have : (fun b : N → H.Bid => (singlePayoff e.participants H.value (fun j => (b j).val) i : ℝ))
      = fun _ => 0 := by
    funext b; unfold singlePayoff; rw [if_neg (fun h => hi h.1)]; simp
  rw [this, exp_def]; simp
include hH in
lemma Eh_split (e : AuctionEdge N) (i : N) :
    Eh H e (pullBackShifted H β) i =
      (1 - shiftedProbability H β i 2) * Eh H e (deviation (pullBackShifted H β) i (h0 H hH)) i +
      shiftedProbability H β i 2 * Eh H e (deviation (pullBackShifted H β) i (h1 H hH)) i := by
  unfold Eh
  rw [exp_split _ i, sum_HB H hH]
  simp only [sigma_val, h0, h1]; norm_num
include hH in
lemma s_nonneg (hL : (shiftedDFPA H).Legal β) (j : N) : 0 ≤ shiftedProbability H β j 2 := by
  unfold shiftedProbability; split_ifs
  · exact (hL _ _).1.1 _
  · exact le_rfl
  · exact le_rfl
include hH in
lemma s_le_one (hL : (shiftedDFPA H).Legal β) (j : N) : shiftedProbability H β j 2 ≤ 1 := by
  unfold shiftedProbability; split_ifs with hv hb
  · have h1 := (hL (Sum.inl j) ⟨_, hv⟩).1
    rw [← h1.2]
    exact Finset.single_le_sum (fun c _ => h1.1 c) (Finset.mem_univ _)
  · norm_num
  · norm_num
include hH in
lemma s_half (hL : (shiftedDFPA H).Legal β) (j : N) (hj : H.value j = 1/2) :
    shiftedProbability H β j 2 = 0 := by
  unfold shiftedProbability; split_ifs with hv hb
  · exact (hL _ _).2 _ (by simp only [hj]; norm_num)
  · rfl
  · rfl
variable (ε : ℝ) (hε : 0 ≤ ε) (hβ : (shiftedDFPA H).IsMBNE ε β)
noncomputable def Ac (i : N) (c : (shiftedDFPA H).Bid) : ℝ :=
  (H.edges.map (fun e => (e.weight : ℝ) *
    (if vecS H e.participants (Sum.inl i) = H.value i + 1 then
      G (shiftedDFPA H) β (Sum.inl i) c (vecS H e.participants) else 0))).sum
include hH in
lemma pU_hi (i : N) (h2 : 2 ≤ H.value i) (vT : (shiftedDFPA H).TypeAt (Sum.inl i))
    (hvT : vT.val = H.value i + 1) (c : (shiftedDFPA H).Bid) :
    (shiftedDFPA H).pureUtility β (Sum.inl i) vT c = Ac H β i c / Wt H i := by
  rw [pU_shift H hH, SA_split, SA_split, hvT, edges_M H hH i]
  have hz : ∀ (F : (N ⊕ Fin 50 → ℚ) → ℝ), ∑ j ∈ Finset.univ.filter (fun j => H.value j = 1/2),
      (Wt H j : ℝ) * (if anch j (Sum.inl i) = H.value i + 1 then F (anch j) else 0) = 0 := by
    intro F
    apply Finset.sum_eq_zero; intro j _
    have : anch j (Sum.inl i) ≠ H.value i + 1 := by unfold anch; split_ifs <;> linarith
    simp [this]
  have hz1 := hz (fun _ => 1)
  rw [hz, hz1, add_zero, add_zero]
  rfl
section Edge
variable (hL : (shiftedDFPA H).Legal β)
include hH hL in
lemma edge_I (e : AuctionEdge N) (he : e ∈ H.edges) (i : N) (hi : i ∈ e.participants)
    (h2 : 2 ≤ H.value i) (r : H.Bid) :
    Eh H e (deviation (pullBackShifted H β) i r) i ≤
      G (shiftedDFPA H) β (Sum.inl i) (plusOne H r) (vecS H e.participants) := by
  unfold Eh
  rw [Eh_transfer H hH e.participants i hi, Qe_dev H hH β hL e he i hi r, G_eq]
  have hm := types_vecS H e he
  have hvi : vecS H e.participants (Sum.inl i) = H.value i + 1 := by simp [vecS, hi]
  exact atom_raise_le (hbs3 H) _ (PP H β _) (PP0 H β hL _) (PP1 H β hL _ hm) (PPL H β hL _)
    (Sum.inl i) _ (c0 H) (c1 H) rfl rfl (inl_notin _ i) (plusOne H r)
    (by rw [plusOne_val H hH, hvi]; rcases HB_val H hH r with h | h <;> rw [h] <;> linarith)
include hH hL in
lemma edge_II (e : AuctionEdge N) (he : e ∈ H.edges) (i : N) (hi : i ∈ e.participants)
    (h2 : 2 ≤ H.value i) :
    G (shiftedDFPA H) β (Sum.inl i) (c0 H) (vecS H e.participants) ≤
      G (shiftedDFPA H) β (Sum.inl i) (c1 H) (vecS H e.participants) := by
  rw [G_eq, G_eq]
  have hm := types_vecS H e he
  have hvi : vecS H e.participants (Sum.inl i) = H.value i + 1 := by simp [vecS, hi]
  exact atom_dom (hbs3 H) _ (PP H β _) (PP0 H β hL _) (PP1 H β hL _ hm) (PPL H β hL _)
    (Sum.inl i) (card_ge N) (by rw [hvi]; linarith) (c0 H) (c1 H) rfl rfl
include hH hε hβ in
lemma edge_III (e : AuctionEdge N) (he : e ∈ H.edges) (i : N) (hi : i ∈ e.participants)
    (h2 : 2 ≤ H.value i) (r : H.Bid) :
    G (shiftedDFPA H) β (Sum.inl i) (plusOne H r) (vecS H e.participants) ≤
      Eh H e (deviation (pullBackShifted H β) i r) i + 120 * ε := by
  have hL := hβ.1
  unfold Eh
  rw [Eh_transfer H hH e.participants i hi, Qe_dev H hH β hL e he i hi r, G_eq]
  have hm := types_vecS H e he
  have hvi : vecS H e.participants (Sum.inl i) = H.value i + 1 := by simp [vecS, hi]
  have hv4 : H.value i ≤ 4 := (hH.1.2.2.2.1 i).2
  have h := atom_raise_ge (hbs3 H) _ (PP H β _) (PP0 H β hL _) (PP1 H β hL _ hm) (PPL H β hL _)
    (Sum.inl i) ((e.participants.erase i).map ⟨Sum.inl, Sum.inl_injective⟩) (c0 H) (c1 H) rfl rfl
    (inl_notin _ i) (plusOne H r)
    (by rw [plusOne_val H hH, hvi]; rcases HB_val H hH r with h | h <;> rw [h] <;> linarith)
    (by rw [plusOne_val H hH, hvi]; rcases HB_val H hH r with h | h <;> rw [h] <;> linarith)
  have hsum : ∑ k ∈ (e.participants.erase i).map ⟨Sum.inl, Sum.inl_injective⟩,
      PP H β (vecS H e.participants) k (c0 H) ≤ 30 * ε := by
    rw [Finset.sum_map]
    calc ∑ j ∈ e.participants.erase i, PP H β (vecS H e.participants) (Sum.inl j) (c0 H)
        ≤ ∑ j ∈ e.participants.erase i, 10 * ε := by
          apply Finset.sum_le_sum; intro j hj
          have hjS := (Finset.mem_erase.mp hj).2
          have hvj : vecS H e.participants (Sum.inl j) = H.value j + 1 := by simp [vecS, hjS]
          have hmj : H.value j + 1 ∈ (shiftedDFPA H).types (Sum.inl j) :=
            hvj ▸ types_vecS H e he (Sum.inl j)
          have := suppress H hH β ε hε hβ j
          have e1 := sp_eq H β j hmj (c0 H)
          rw [c0v] at e1
          simp only [PP, Function.Embedding.coeFn_mk, hvj]
          rw [← e1]; exact this
      _ = (e.participants.erase i).card * (10 * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (10 * ε) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have := hH.2.2.2 e he
          have h3 : (e.participants.erase i).card ≤ 3 := by
            rw [Finset.card_erase_of_mem hi]; omega
          exact_mod_cast h3
      _ = 30 * ε := by ring
  unfold Phat at *
  linarith
end Edge
end Final
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
section Agg
variable {N : Type} [Fintype N] [DecidableEq N] (H : HDFPA N) (hH : HardFamily H)
  (β : (shiftedDFPA H).Profile) (ε : ℝ) (hε : 0 ≤ ε) (hβ : (shiftedDFPA H).IsMBNE ε β)
lemma vec_iff (hH : HardFamily H) (e : AuctionEdge N) (i : N) :
    vecS H e.participants (Sum.inl i) = H.value i + 1 ↔ i ∈ e.participants := by
  have : H.value i + 1 ≠ 0 := by linarith [value_nonneg H hH i]
  by_cases hi : i ∈ e.participants
  · simp [vecS, hi]
  · simp [vecS, hi, Ne.symm this]
include hH hβ in
lemma agg_I (i : N) (h2 : 2 ≤ H.value i) (r : H.Bid) :
    H.utility (deviation (pullBackShifted H β) i r) i ≤ Ac H β i (plusOne H r) := by
  rw [util_list]; unfold Ac
  apply List.sum_le_sum; intro e he
  by_cases hi : i ∈ e.participants
  · rw [if_pos ((vec_iff H hH e i).mpr hi)]
    exact mul_le_mul_of_nonneg_left (edge_I H hH β hβ.1 e he i hi h2 r)
      (by exact_mod_cast (edges_weight_pos H hH e he).le)
  · rw [if_neg (fun h => hi ((vec_iff H hH e i).mp h)), Eh_zero H e i hi]
include hH hβ in
lemma agg_II (i : N) (h2 : 2 ≤ H.value i) : Ac H β i (c0 H) ≤ Ac H β i (c1 H) := by
  unfold Ac
  apply List.sum_le_sum; intro e he
  by_cases hi : i ∈ e.participants
  · rw [if_pos ((vec_iff H hH e i).mpr hi), if_pos ((vec_iff H hH e i).mpr hi)]
    exact mul_le_mul_of_nonneg_left (edge_II H hH β hβ.1 e he i hi h2)
      (by exact_mod_cast (edges_weight_pos H hH e he).le)
  · rw [if_neg (fun h => hi ((vec_iff H hH e i).mp h)), if_neg (fun h => hi ((vec_iff H hH e i).mp h))]
include hH hε hβ in
lemma agg_III (i : N) (h2 : 2 ≤ H.value i) (r : H.Bid) :
    Ac H β i (plusOne H r) ≤
      H.utility (deviation (pullBackShifted H β) i r) i + 120 * ε * Wt H i := by
  rw [util_list, ← edges_M H hH i, ← List.sum_map_mul_left, ← List.sum_map_add]
  unfold Ac
  apply List.sum_le_sum; intro e he
  have hw : (0:ℝ) ≤ e.weight := by exact_mod_cast (edges_weight_pos H hH e he).le
  by_cases hi : i ∈ e.participants
  · rw [if_pos ((vec_iff H hH e i).mpr hi), if_pos ((vec_iff H hH e i).mpr hi)]
    have := edge_III H hH β ε hε hβ e he i hi h2 r
    nlinarith
  · rw [if_neg (fun h => hi ((vec_iff H hH e i).mp h)), if_neg (fun h => hi ((vec_iff H hH e i).mp h)),
      Eh_zero H e i hi]
    simp
include hH in
lemma agg_IV (i : N) :
    H.utility (pullBackShifted H β) i =
      (1 - shiftedProbability H β i 2) * H.utility (deviation (pullBackShifted H β) i (h0 H hH)) i +
      shiftedProbability H β i 2 * H.utility (deviation (pullBackShifted H β) i (h1 H hH)) i := by
  rw [util_list, util_list, util_list, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    ← List.sum_map_add]
  congr 1; apply List.map_congr_left; intro e _
  rw [Eh_split H hH β e i]; ring
include hH hε hβ in
lemma main_hi (i : N) (h2 : 2 ≤ H.value i) (b : H.Bid) :
    H.utility (deviation (pullBackShifted H β) i b) i - 121 * ε * Wt H i ≤
      H.utility (pullBackShifted H β) i := by
  have hL := hβ.1
  obtain ⟨e, he, hie⟩ := hH.1.2.2.2.2.2 i
  have hv : H.value i + 1 ∈ (shiftedDFPA H).types (Sum.inl i) := by
    have := types_vecS H e he (Sum.inl i); simpa [vecS, hie] using this
  set vT : (shiftedDFPA H).TypeAt (Sum.inl i) := ⟨_, hv⟩
  have hW : (0:ℝ) < Wt H i := by exact_mod_cast Wt_pos H hH i
  have hpc : ∀ c, (Wt H i : ℝ) * (shiftedDFPA H).pureUtility β (Sum.inl i) vT c = Ac H β i c := by
    intro c; rw [pU_hi H hH β i h2 vT rfl c]; field_simp
  have hm := hβ.2 (Sum.inl i) vT (plusOne H b)
  unfold DFPA.utility at hm; rw [sum_B3] at hm
  have hlot := (hL (Sum.inl i) vT).1
  have hs3 := hlot.2; rw [sum_B3] at hs3
  have b0 := hlot.1 (c0 H); have b1 := hlot.1 (c1 H)
  have hb2 : β (Sum.inl i) vT (c2 H) = shiftedProbability H β i 2 := by
    have := sp_eq H β i hv (c2 H); rw [c2v] at this; rw [this]; unfold Bx; rw [dif_pos hv]
  set s := shiftedProbability H β i 2
  set W := (Wt H i : ℝ)
  set p0 := (shiftedDFPA H).pureUtility β (Sum.inl i) vT (c0 H)
  set p1 := (shiftedDFPA H).pureUtility β (Sum.inl i) vT (c1 H)
  set p2 := (shiftedDFPA H).pureUtility β (Sum.inl i) vT (c2 H)
  set pb := (shiftedDFPA H).pureUtility β (Sum.inl i) vT (plusOne H b)
  set β0 := β (Sum.inl i) vT (c0 H)
  set β1 := β (Sum.inl i) vT (c1 H)
  rw [hb2] at hm hs3
  have hs0 : 0 ≤ s := s_nonneg H hH β hL i
  have hs1 : s ≤ 1 := s_le_one H hH β hL i
  have k0 := hpc (c0 H); have k1 := hpc (c1 H); have k2 := hpc (c2 H); have kb := hpc (plusOne H b)
  have hI := agg_I H hH β ε hβ i h2 b
  have hII := agg_II H hH β ε hβ i h2
  have hIII0 := agg_III H hH β ε hε hβ i h2 (h0 H hH)
  have hIII1 := agg_III H hH β ε hε hβ i h2 (h1 H hH)
  have p0e : plusOne H (h0 H hH) = c1 H := by simp [plusOne, h0]
  have p1e : plusOne H (h1 H hH) = c2 H := by simp [plusOne, h1]
  rw [p0e] at hIII0; rw [p1e] at hIII1
  have hIV := agg_IV H hH β i
  set X0 := H.utility (deviation (pullBackShifted H β) i (h0 H hH)) i
  set X1 := H.utility (deviation (pullBackShifted H β) i (h1 H hH)) i
  set A0 := Ac H β i (c0 H)
  set A1 := Ac H β i (c1 H)
  set A2 := Ac H β i (c2 H)
  have hm' := mul_le_mul_of_nonneg_left hm hW.le
  have e0 : W * (β0 * p0) = β0 * A0 := by rw [← k0]; ring
  have e1 : W * (β1 * p1) = β1 * A1 := by rw [← k1]; ring
  have e2 : W * (s * p2) = s * A2 := by rw [← k2]; ring
  have hm2 : Ac H β i (plusOne H b) - W * ε ≤ β0 * A0 + β1 * A1 + s * A2 := by
    have : W * (pb - ε) = Ac H β i (plusOne H b) - W * ε := by rw [← kb]; ring
    rw [← this]; calc W * (pb - ε) ≤ W * (β0 * p0 + β1 * p1 + s * p2) := hm'
      _ = β0 * A0 + β1 * A1 + s * A2 := by rw [mul_add, mul_add, e0, e1, e2]
  have f1 := mul_le_mul_of_nonneg_left hII b0
  have f2 := mul_le_mul_of_nonneg_left hIII0 (by linarith : (0:ℝ) ≤ 1 - s)
  have f3 := mul_le_mul_of_nonneg_left hIII1 hs0
  have hb01 : β0 + β1 = 1 - s := by linarith
  have f4 : (β0 + β1) * A1 = (1 - s) * A1 := by rw [hb01]
  rw [hIV]
  nlinarith
end Agg
end SZK
open CorrelatedAuctionComplexity.Main
namespace SZK
theorem transfer {N : Type} [Fintype N] [DecidableEq N]
    (H : HDFPA N) (hH : HardFamily H) (ε : ℝ) (hε : 0 ≤ ε)
    (β : (shiftedDFPA H).Profile) (hβ : (shiftedDFPA H).IsMBNE ε β) :
    H.IsNE (121 * ε) (pullBackShifted H β) := by
  have hL := hβ.1
  have hh01 : h0 H hH ≠ h1 H hH := by simp [h0, h1]
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨⟨fun b => ?_, sigma_sum H hH β i⟩, fun b hb => ?_⟩
    · rw [sigma_val]; split_ifs
      · exact s_nonneg H hH β hL i
      · linarith [s_le_one H hH β hL i]
    · rcases HB_cases H hH b with rfl | rfl
      · exfalso
        have : (h0 H hH).val = 0 := rfl
        rw [this] at hb; linarith [value_nonneg H hH i]
      · have v1 : (h1 H hH).val = 1 := rfl
        rw [v1] at hb
        have hv : H.value i = 1/2 := by
          rcases value_cases H hH i with h | h | h | h
          · exact h
          all_goals (rw [h] at hb; norm_num at hb)
        rw [sigma_val, if_pos v1, s_half H hH β hL i hv]
  · intro i b hb
    unfold HDFPA.pureUtility
    rw [incW]
    rcases value_cases H hH i with hv | hv | hv | hv
    · have hb0 : b = h0 H hH := by
        rcases HB_cases H hH b with rfl | rfl
        · rfl
        · exfalso; have : (h1 H hH).val = 1 := rfl; rw [this, hv] at hb; norm_num at hb
      subst hb0
      have hs := s_half H hH β hL i hv
      have hdev : deviation (pullBackShifted H β) i (h0 H hH) = pullBackShifted H β := by
        funext j c
        by_cases hj : j = i
        · subst hj
          rw [deviation_eq, Function.update_self, sigma_val, hs]
          rcases HB_cases H hH c with rfl | rfl
          · have : (h0 H hH).val = 0 := rfl
            simp [dlt, this]
          · have : (h1 H hH).val = 1 := rfl
            simp [dlt, this, Ne.symm hh01]
        · rw [deviation_eq, Function.update_of_ne hj]
      rw [hdev]
      have := Wt_nonneg H hH i
      have : (0:ℝ) ≤ Wt H i := by exact_mod_cast this
      nlinarith
    all_goals exact main_hi H hH β ε hε hβ i (by norm_num [hv]) b
end SZK
open CorrelatedAuctionComplexity.Main
theorem solution {N : Type} [Fintype N] [DecidableEq N]
    (H : HDFPA N) (hH : HardFamily H) (ε : ℝ) (hε : 0 ≤ ε)
    (β : (shiftedDFPA H).Profile) (hβ : (shiftedDFPA H).IsMBNE ε β) :
    H.IsNE (121 * ε) (pullBackShifted H β) :=
  SZK.transfer H hH ε hε β hβ
