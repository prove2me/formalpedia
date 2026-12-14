-- Prove2me | solution 1 for TCS7167BinaryISIS.isis_hard_of_oneWay
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:57:47.785743+00:00
-- url     : https://prove2.me/submissions/41971a0a-a233-4365-9093-83ad6541c279

import Mathlib
import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
/-! ===== Solutions.ISIS_lhl ===== -/

/-! A leftover-hash-type bound by the collision-probability method. -/

set_option linter.unusedSectionVars false

namespace LHL
open scoped BigOperators

variable {X M G : Type} [Fintype X] [Fintype M] [Fintype G] [DecidableEq G]
  (s : M → X → G)

/-- Number of inputs hashing to `t` under key `A`, as a real number. -/
noncomputable def c (A : M) (t : G) : ℝ := ∑ x, if s A x = t then 1 else 0

theorem sum_hash (A : M) (f : G → ℝ) : ∑ x, f (s A x) = ∑ t, f t * c s A t := by
  simp only [c, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem sum_c (A : M) : ∑ t, c s A t = Fintype.card X := by
  have := sum_hash s A (fun _ => 1)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  exact this.symm

theorem sum_c_sq (A : M) :
    ∑ t, c s A t ^ 2 = ∑ x, ∑ x', if s A x = s A x' then (1:ℝ) else 0 := by
  have h (t : G) : c s A t ^ 2 = ∑ x, ∑ x', (if s A x = t then (1:ℝ) else 0) *
      (if s A x' = t then 1 else 0) := by
    rw [sq, c, Finset.sum_mul_sum]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases he : s A x = s A x'
  · simp [he]
  · rw [if_neg he]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : s A x = t
    · have : ¬ s A x' = t := fun h2 => he (h1.trans h2.symm)
      simp [this]
    · simp [h1]

/-- If distinct inputs collide on at most a `1/|G|` fraction of keys, then for
every test with values in `[0,1]` hashing a uniform input is at most
`√(|G|/|X|)` better than a uniform target. -/
theorem gap [Nonempty X] [Nonempty M] [Nonempty G] (h : M → G → ℝ)
    (h0 : ∀ A t, 0 ≤ h A t) (h1 : ∀ A t, h A t ≤ 1)
    (coll : ∀ x x' : X, x ≠ x' →
      (∑ A, if s A x = s A x' then (1:ℝ) else 0) * Fintype.card G ≤ Fintype.card M) :
    (∑ A, (∑ x, h A (s A x)) / Fintype.card X) / Fintype.card M ≤
      (∑ A, (∑ t, h A t) / Fintype.card G) / Fintype.card M +
        Real.sqrt (Fintype.card G / Fintype.card X) := by
  classical
  set nX : ℝ := (Fintype.card X : ℝ) with hnX
  set nM : ℝ := (Fintype.card M : ℝ) with hnM
  set nG : ℝ := (Fintype.card G : ℝ) with hnG
  have pX : 0 < nX := by simp [nX, Fintype.card_pos]
  have pM : 0 < nM := by simp [nM, Fintype.card_pos]
  have pG : 0 < nG := by simp [nG, Fintype.card_pos]
  let D : M → G → ℝ := fun A t => c s A t / nX - 1 / nG
  -- pointwise gap
  have key (A : M) : (∑ x, h A (s A x)) / nX - (∑ t, h A t) / nG ≤ ∑ t, |D A t| := by
    have e : (∑ x, h A (s A x)) / nX - (∑ t, h A t) / nG = ∑ t, h A t * D A t := by
      rw [sum_hash s A (h A), Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [D]; ring
    rw [e]
    refine Finset.sum_le_sum fun t _ => ?_
    calc h A t * D A t ≤ |h A t * D A t| := le_abs_self _
      _ = h A t * |D A t| := by rw [abs_mul, abs_of_nonneg (h0 A t)]
      _ ≤ 1 * |D A t| := mul_le_mul_of_nonneg_right (h1 A t) (abs_nonneg _)
      _ = |D A t| := one_mul _
  -- second moment
  have sq_sum (A : M) : ∑ t, D A t ^ 2 = (∑ t, c s A t ^ 2) / nX^2 - 1 / nG := by
    have expand : ∀ t, D A t ^ 2 = c s A t ^ 2 / nX^2 - 2 * (c s A t / (nX * nG)) + 1 / nG^2 := by
      intro t; simp only [D]; field_simp; ring
    rw [Finset.sum_congr rfl fun t _ => expand t, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, sum_c,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hnX, ← hnG]
    field_simp
    ring
  have collisions : ∑ A, ∑ t, c s A t ^ 2 ≤ nX * nM + nX^2 * nM / nG := by
    simp only [sum_c_sq]
    rw [Finset.sum_comm]
    calc ∑ x, ∑ A, ∑ x', (if s A x = s A x' then (1:ℝ) else 0)
        = ∑ x, ∑ x', ∑ A, (if s A x = s A x' then (1:ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ ∑ x, (nM + ∑ x' ∈ Finset.univ.erase x, nM / nG) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          apply add_le_add
          · simp [nM]
          · refine Finset.sum_le_sum fun x' hx' => ?_
            rw [le_div_iff₀ pG]
            exact coll x x' (Finset.ne_of_mem_erase hx').symm
      _ ≤ ∑ _x : X, (nM + nX * (nM / nG)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), nsmul_eq_mul]
          have : (((Finset.univ : Finset X).card - 1 : ℕ) : ℝ) ≤ nX := by
            rw [hnX, Finset.card_univ]; exact_mod_cast Nat.sub_le _ _
          have hq : 0 ≤ nM / nG := by positivity
          nlinarith
      _ = nX * nM + nX^2 * nM / nG := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have second : ∑ A, ∑ t, D A t ^ 2 ≤ nM / nX := by
    simp only [sq_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    rw [← hnM]
    calc _ ≤ nX * nM + nX^2 * nM / nG := collisions
      _ = (nM / nX + nM * 1 / nG) * nX^2 := by field_simp
  -- Cauchy–Schwarz over keys and targets
  have cs : (∑ A, ∑ t, |D A t|)^2 ≤ (nM * nG) * (nM / nX) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (M × G)))
      (f := fun p => |D p.1 p.2|)
    simp only [Finset.card_univ, Fintype.card_prod, sq_abs] at h
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product] at h
    calc _ ≤ ((Fintype.card M * Fintype.card G : ℕ) : ℝ) * ∑ A, ∑ t, D A t ^ 2 := h
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left second (by positivity)
  have bound : (∑ A, ∑ t, |D A t|) / nM ≤ Real.sqrt (nG / nX) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ (nM * nG) * (nM / nX) := cs
      _ = nG / nX * nM^2 := by ring
  calc (∑ A, (∑ x, h A (s A x)) / nX) / nM
      = (∑ A, (∑ t, h A t) / nG) / nM +
          (∑ A, ((∑ x, h A (s A x)) / nX - (∑ t, h A t) / nG)) / nM := by
        rw [Finset.sum_sub_distrib]; ring
    _ ≤ (∑ A, (∑ t, h A t) / nG) / nM + (∑ A, ∑ t, |D A t|) / nM := by
        gcongr with A
        exact key A
    _ ≤ _ := by gcongr

end LHL

/-! ===== Solutions.ISIS_transfer ===== -/

namespace TCS7167BinaryISIS
open Atlas500.B
open scoped BigOperators

/-! ### Collisions of distinct binary inputs -/

def rowValue {m : ℕ} {R : Type} [AddCommMonoid R] (a : Fin m → R) (x : Cube m) : R :=
  ∑ l, if x l then a l else 0

theorem pivot_unique {m : ℕ} {R : Type} [AddCommGroup R] {x z : Cube m} {i : Fin m}
    (hi : x i ≠ z i) {a b : Fin m → R} (ha : rowValue a x = rowValue a z)
    (hb : rowValue b x = rowValue b z) (h : ∀ j, j ≠ i → a j = b j) : a i = b i := by
  let rest := fun (c : Fin m → R) (s : Cube m) =>
    ∑ j ∈ Finset.univ.erase i, if s j then c j else 0
  have expand (c : Fin m → R) (s : Cube m) :
      rowValue c s = rest c s + (if s i then c i else 0) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have same (s : Cube m) : rest a s = rest b s :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
  simp only [expand, same] at ha hb
  cases hx : x i <;> cases hz : z i <;> simp_all
  exact add_left_cancel (ha.trans hb.symm)

theorem collision_card (j : ℕ) {x z : Plant j} (hne : x ≠ z) :
    (Finset.univ.filter fun A : Matrix j => syndrome A x = syndrome A z).card *
      Fintype.card (Syndrome j) ≤ Fintype.card (Matrix j) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ z l := by
    by_contra! h
    exact hne (funext h)
  let C := Finset.univ.filter fun A : Matrix j => syndrome A x = syndrome A z
  let encode (p : C × Syndrome j) : Matrix j := fun i => Function.update (p.1.val i) l (p.2 i)
  have inj : Function.Injective encode := by
    rintro ⟨A, u⟩ ⟨B, v⟩ he
    have huv : u = v := funext fun i => by simpa [encode] using congrFun (congrFun he i) l
    have hrest (i : Fin (rows j)) (k : Fin (cols j)) (hk : k ≠ l) : A.val i k = B.val i k := by
      simpa [encode, Function.update_of_ne hk] using congrFun (congrFun he i) k
    have hA := (Finset.mem_filter.mp A.property).2
    have hB := (Finset.mem_filter.mp B.property).2
    have hp (i : Fin (rows j)) : A.val i l = B.val i l :=
      pivot_unique hl (congrFun hA i) (congrFun hB i) (hrest i)
    have hAB : A = B := Subtype.ext (funext fun i => funext fun k => by
      by_cases hk : k = l
      · subst hk; exact hp i
      · exact hrest i k hk)
    cases hAB
    cases huv
    rfl
  have := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_prod, Fintype.card_coe] at this
  exact this

/-! ### Averages -/

theorem avg_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem avg_const {α : Type} [Fintype α] [Nonempty α] (v : ℝ) :
    avg (fun _ : α => v) = v := by simp [avg, nsmul_eq_mul, Fintype.card_ne_zero]

theorem avg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp [avg, Fintype.sum_prod_type, div_eq_mul_inv, Finset.mul_sum, mul_comm, mul_assoc]

theorem dollars_eq_avg {m : ℕ} (f : Cube m → ℝ) : dollars m f = avg f := by
  simp [avg, dollars, Cube]

theorem avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun a => f (e a)) = avg f := by rw [avg, e.sum_comp, Fintype.card_congr e]; rfl

theorem layout_average (N : ℕ) (f : Matrix (level N) → Plant (level N) → ℝ) :
    dollars N (fun w => f (layout N w).1.2 (layout N w).1.1) =
    avg (fun A => avg (fun x => f A x)) := by
  rw [dollars_eq_avg]
  rw [avg_equiv (layout N) (fun p => f p.1.2 p.1.1), avg_prod]
  simp only [avg_const]
  have hc := avg_equiv (Equiv.prodComm (Plant (level N)) (Matrix (level N))) (fun p => f p.1 p.2)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hc
  rw [hc, avg_prod]

theorem mean_bounds (S : Sampler Word Word) (c : Word) (P : Word → Prop) :
    0 ≤ mean S id c (fun z => indicator (P z)) ∧ mean S id c (fun z => indicator (P z)) ≤ 1 := by
  unfold mean
  rw [dollars_eq_avg]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun r _ => by
      dsimp only; unfold indicator; split_ifs <;> norm_num) (by positivity)
  · calc _ ≤ avg (fun _ : Cube (randLen S id c) => (1:ℝ)) :=
          avg_mono fun r => by dsimp only; unfold indicator; split_ifs <;> norm_num
      _ = 1 := avg_const 1

/-! ### Preimages are binary ISIS solutions -/

theorem tag_injective {N M : ℕ} {u v : Word} (h : tag N u = tag M v) : N = M ∧ u = v := by
  induction N generalizing M with
  | zero => cases M <;> simp_all [tag, List.replicate_succ]
  | succ N ih =>
    cases M with
    | zero => simp [tag, List.replicate_succ] at h
    | succ M =>
      have he : tag N u = tag M v := by simpa [tag, List.replicate_succ] using h
      simpa using ih he

theorem output_injective {N : ℕ} {A B : Matrix (level N)} {t u : Syndrome (level N)}
    (h : output N A t = output N B u) : (A,t) = (B,u) := by
  have e := (publicBits _).symm.injective (List.ofFn_injective (tag_injective h).2)
  have hA : A = B := funext fun i => congrArg Prod.fst (congrFun e i)
  have ht : t = u := funext fun i => congrArg Prod.snd (congrFun e i)
  rw [hA, ht]

theorem candidate_on_cube (N : ℕ) (x : Cube N) :
    candidate (List.ofFn x) = output N ((layout N x).1.2)
      (syndrome (layout N x).1.2 (layout N x).1.1) := by
  generalize hw : List.ofFn x = w
  have hl : N = w.length := by simp [← hw]
  subst N
  have hx : x = w.get := List.ofFn_injective (hw.trans (List.ofFn_get w).symm)
  subst x
  rfl

theorem layout_plant (N : ℕ) (w : Cube N) :
    guess N (List.ofFn w) = (layout N w).1.1 := by
  funext i
  have hi : i.val < N := by
    have hf : budget (level N) ≤ N :=
      Nat.findGreatest_spec (P := fun j => budget j ≤ N) (Nat.zero_le N) (by simp [budget, cols])
    simp only [budget] at hf
    omega
  simp only [guess, List.getElem?_ofFn, dif_pos hi, Option.getD_some]
  rfl

/-- Any preimage at any length, under the same public matrix, gives a binary
solution of the same syndrome. -/
theorem preimage_solves {N : ℕ} {A : Matrix (level N)} {t : Syndrome (level N)}
    {z : Word} (h : candidate z = output N A t) : syndrome A (guess N z) = t := by
  have hl : z.length = N := (tag_injective h).1
  subst N
  have he := output_injective h
  have hg : guess z.length z = ((layout z.length) z.get).1.1 := by
    simpa only [List.ofFn_get] using layout_plant z.length z.get
  have ha := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  dsimp only [Prod.fst, Prod.snd] at ha ht
  rw [hg, ← ha]
  exact ht

/-! ### The transfer bound -/

/-- Statistical loss from replacing `A x` by a uniform syndrome. -/
noncomputable def loss (N : ℕ) : ℝ := 1 / (2:ℝ)^(2 * level N * 2^level N)

theorem sqrt_ratio (j : ℕ) :
    Real.sqrt ((Fintype.card (Syndrome j) : ℝ) / Fintype.card (Plant j)) =
      1 / (2:ℝ)^(2 * j * 2^j) := by
  have hG : (Fintype.card (Syndrome j) : ℝ) = (2:ℝ)^(4*j*2^j) := by
    rw [show Fintype.card (Syndrome j) = 2^(4*j*2^j) by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]; rfl]
    push_cast; rfl
  have hX : (Fintype.card (Plant j) : ℝ) = (2:ℝ)^(4*j*2^j) * ((2:ℝ)^(2*j*2^j))^2 := by
    rw [show Fintype.card (Plant j) = 2^(8*j*2^j) by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl]
    push_cast; rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [hG, hX, div_mul_eq_div_div, div_self (by positivity), ← one_div_pow,
    Real.sqrt_sq (by positivity)]

theorem word_inversion_bound (I : Sampler Word Word) (N : ℕ) :
    dollars N (fun w =>
      let y := candidate (List.ofFn w)
      mean I id (tuple [unary N, y, []]) (fun z => indicator (candidate z = y))) ≤
      solve I N + loss N := by
  set j := level N
  let h : Matrix j → Syndrome j → ℝ := fun A t =>
    mean I id (tuple [unary N, output N A t, []]) fun z => indicator (syndrome A (guess N z) = t)
  simp only [candidate_on_cube]
  rw [layout_average N (fun A x =>
    let y := output N A (syndrome A x)
    mean I id (tuple [unary N,y,[]]) (fun z => indicator (candidate z = y)))]
  calc _ ≤ avg (fun A : Matrix j => avg (fun x : Plant j => h A (syndrome A x))) := by
        apply avg_mono; intro A; apply avg_mono; intro x
        simp only [h, mean, dollars_eq_avg]
        apply avg_mono; intro r
        unfold indicator
        split_ifs with h1 h2 <;> first | exact absurd (preimage_solves h1) h2 | norm_num
    _ ≤ avg (fun A : Matrix j => avg (fun t : Syndrome j => h A t)) +
        Real.sqrt ((Fintype.card (Syndrome j) : ℝ) / Fintype.card (Plant j)) := by
        unfold avg
        apply LHL.gap (fun A x => syndrome A x) h
          (fun A t => (mean_bounds I _ _).1) (fun A t => (mean_bounds I _ _).2)
        intro x x' hne
        have hc := collision_card j hne
        have hs : (∑ A : Matrix j, if syndrome A x = syndrome A x' then (1:ℝ) else 0) =
            ((Finset.univ.filter fun A : Matrix j => syndrome A x = syndrome A x').card : ℝ) := by
          rw [Finset.card_filter]; push_cast; rfl
        rw [hs]
        exact_mod_cast hc
    _ = solve I N + loss N := by rw [sqrt_ratio]; rfl

/-! ### The loss is negligible -/

theorem next_budget (N : ℕ) : N < budget (level N + 1) := by
  by_contra! h
  have hh : level N + 1 ≤ budget (level N + 1) := by
    have h2 : 1 ≤ 2^(level N+1) := Nat.one_le_two_pow
    have : level N + 1 ≤ 8*(level N+1)*2^(level N+1) := by nlinarith
    unfold budget cols; omega
  exact Nat.findGreatest_is_greatest (P := fun j => budget j ≤ N)
    (Nat.lt_succ_self (level N)) (hh.trans h) h

theorem budget_le (j : ℕ) (hj : 2 ≤ j) : budget j ≤ 2^(8*j) := by
  have hu : j ≤ 2^j := (Nat.lt_two_pow_self).le
  have h4 : 4 ≤ 2^j := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
  have e : 2^(8*j) = (2^j)^8 := by rw [← pow_mul, mul_comm]
  rw [e]
  unfold budget rows cols ebits
  set u := 2^j
  have h1 : 8*j*u ≤ 8*u*u := by nlinarith
  have h2 : u * (8*j*u) * (4*j) ≤ 32*u^4 := by
    have : u * (8*j*u) * (4*j) = 32*(j*j)*(u*u) := by ring
    rw [this]
    have : j*j ≤ u*u := Nat.mul_le_mul hu hu
    nlinarith
  have h3 : 8*u*u + 32*u^4 ≤ u^8 := by
    have a : u^2 ≤ u^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have b : 4^4 ≤ u^4 := Nat.pow_le_pow_left h4 4
    have e1 : 8*u*u = 8*u^2 := by ring
    have e2 : u^8 = u^4 * u^4 := by ring
    rw [e1, e2]
    nlinarith
  omega

theorem loss_negligible : negligible loss := by
  intro d hd
  let J := max 2 (4*d)
  refine ⟨max 1 (budget J), fun N hN => ?_⟩
  have hJ : J ≤ level N := Nat.le_findGreatest (P := fun j => budget j ≤ N)
    (by have : J ≤ budget J := by
          have h2 : 1 ≤ 2^J := Nat.one_le_two_pow
          have : J ≤ 8*J*2^J := by nlinarith
          unfold budget cols; omega
        omega)
    ((le_max_right ..).trans hN)
  set j := level N
  have hN1 : 1 ≤ N := (le_max_left ..).trans hN
  have hNb : N ≤ 2^(8*(j+1)) := (next_budget N).le.trans (budget_le (j+1) (by omega))
  have hexp : 8*(j+1)*d ≤ 2*j*2^j := by
    have h1 : j + 1 ≤ 2^j := Nat.lt_two_pow_self
    have h2 : 4*d ≤ j := (le_max_right ..).trans hJ
    calc 8*(j+1)*d = 2*(j+1)*(4*d) := by ring
      _ ≤ 2*(2^j)*j := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = 2*j*2^j := by ring
  have hpos : (0:ℝ) < N := by exact_mod_cast hN1
  unfold loss
  apply one_div_le_one_div_of_le (pow_pos hpos d)
  calc (N:ℝ)^d ≤ ((2:ℝ)^(8*(j+1)))^d := pow_le_pow_left₀ hpos.le (by exact_mod_cast hNb) d
    _ = (2:ℝ)^(8*(j+1)*d) := (pow_mul ..).symm
    _ ≤ (2:ℝ)^(2*j*2^j) := pow_le_pow_right₀ (by norm_num) hexp

end TCS7167BinaryISIS

/-! ===== Solutions.ISIS_planted_gap ===== -/

/-! The uniform-target and planted-target binary ISIS games differ by at most
the leftover-hash loss, for every sampler whatsoever. -/

namespace TCS7167BinaryISIS
open Atlas500.B
open scoped BigOperators

/-- Success probability when the target is the syndrome of a uniform binary plant,
so that a solution is guaranteed to exist. -/
noncomputable def plantedSolve (S : Sampler Word Word) (N : ℕ) : ℝ :=
  avg fun A : Matrix (level N) => avg fun x : Plant (level N) =>
    mean S id (tuple [unary N, output N A (syndrome A x), []])
      fun z => indicator (syndrome A (guess N z) = syndrome A x)

theorem avg_one_sub {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    avg (fun a => 1 - f a) = 1 - avg f := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  simp only [avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sub_div]
  rw [div_self hc]

/-- The generic leftover-hash step, for an arbitrary `[0,1]`-valued test of the
public matrix and the target. -/
theorem lhl_bound (N : ℕ) (h : Matrix (level N) → Syndrome (level N) → ℝ)
    (h0 : ∀ A t, 0 ≤ h A t) (h1 : ∀ A t, h A t ≤ 1) :
    avg (fun A : Matrix (level N) => avg fun x : Plant (level N) => h A (syndrome A x)) ≤
      avg (fun A : Matrix (level N) => avg fun t : Syndrome (level N) => h A t) + loss N := by
  have key := LHL.gap (fun (A : Matrix (level N)) (x : Plant (level N)) => syndrome A x) h h0 h1 ?_
  · rw [show loss N = Real.sqrt ((Fintype.card (Syndrome (level N)) : ℝ) /
      Fintype.card (Plant (level N))) from (sqrt_ratio (level N)).symm]
    simpa only [avg] using key
  · intro x x' hne
    have hc := collision_card (level N) hne
    have hs : (∑ A : Matrix (level N), if syndrome A x = syndrome A x' then (1:ℝ) else 0) =
        ((Finset.univ.filter fun A : Matrix (level N) => syndrome A x = syndrome A x').card : ℝ) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hs]
    exact_mod_cast hc

noncomputable def test (S : Sampler Word Word) (N : ℕ) :
    Matrix (level N) → Syndrome (level N) → ℝ := fun A t =>
  mean S id (tuple [unary N, output N A t, []]) fun z => indicator (syndrome A (guess N z) = t)

theorem test_bounds (S : Sampler Word Word) (N : ℕ) (A : Matrix (level N))
    (t : Syndrome (level N)) : 0 ≤ test S N A t ∧ test S N A t ≤ 1 :=
  ⟨(mean_bounds S _ _).1, (mean_bounds S _ _).2⟩

private theorem planted_eq (S : Sampler Word Word) (N : ℕ) :
    plantedSolve S N =
      avg (fun A : Matrix (level N) => avg fun x : Plant (level N) => test S N A (syndrome A x)) :=
  rfl

private theorem solve_eq (S : Sampler Word Word) (N : ℕ) :
    solve S N = avg (fun A : Matrix (level N) => avg fun t : Syndrome (level N) => test S N A t) :=
  rfl

theorem planted_le (S : Sampler Word Word) (N : ℕ) : plantedSolve S N ≤ solve S N + loss N := by
  rw [planted_eq, solve_eq]
  exact lhl_bound N (test S N) (fun A t => (test_bounds S N A t).1) (fun A t => (test_bounds S N A t).2)

theorem solve_le (S : Sampler Word Word) (N : ℕ) : solve S N ≤ plantedSolve S N + loss N := by
  have := lhl_bound N (fun A t => 1 - test S N A t)
    (fun A t => by linarith [(test_bounds S N A t).2]) (fun A t => by linarith [(test_bounds S N A t).1])
  simp only [avg_one_sub] at this
  rw [planted_eq, solve_eq]
  linarith

theorem planted_gap (S : Sampler Word Word) (N : ℕ) :
    |plantedSolve S N - solve S N| ≤ loss N :=
  abs_sub_le_iff.mpr ⟨by linarith [planted_le S N], by linarith [solve_le S N]⟩

/-! ### Negligibility transfers both ways -/

theorem negligible_of_close {p q b : ℕ → ℝ} (hp : negligible p) (hb : negligible b)
    (hq : ∀ n, q n ≤ p n + b n) : negligible q := by
  intro d hd
  obtain ⟨N1, h1⟩ := hp (d+1) (by omega)
  obtain ⟨N2, h2⟩ := hb (d+1) (by omega)
  refine ⟨max (max N1 N2) 2, fun n hn => ?_⟩
  have hn1 : n ≥ N1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n ≥ N2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : (2:ℕ) ≤ n := le_trans (le_max_right _ _) hn
  have hpos : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn3
  have h2n : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn3
  have key : (2:ℝ) / (n:ℝ)^(d+1) ≤ 1 / (n:ℝ)^d := by
    have step : (2:ℝ) / (n:ℝ)^(d+1) ≤ (n:ℝ) / (n:ℝ)^(d+1) := by gcongr
    have e : (n:ℝ) / (n:ℝ)^(d+1) = 1 / (n:ℝ)^d := by
      rw [pow_succ]; field_simp
    linarith [step, e.le, e.ge]
  calc q n ≤ p n + b n := hq n
    _ ≤ 1 / (n:ℝ)^(d+1) + 1 / (n:ℝ)^(d+1) := add_le_add (h1 n hn1) (h2 n hn2)
    _ = 2 / (n:ℝ)^(d+1) := by ring
    _ ≤ 1 / (n:ℝ)^d := key

/-- For every sampler, hardness with uniform targets and hardness with planted
targets are the same statement. -/
theorem planted_negligible_iff (S : Sampler Word Word) :
    negligible (plantedSolve S) ↔ negligible (solve S) := by
  constructor
  · intro h
    exact negligible_of_close h loss_negligible fun N => by linarith [solve_le S N]
  · intro h
    exact negligible_of_close h loss_negligible fun N => by linarith [planted_le S N]

/-- The planted-target assumption and `ISISHard` are equivalent. -/
theorem planted_hard_iff :
    (∀ S : Sampler Word Word, fastSampler id id S → negligible (plantedSolve S)) ↔ ISISHard :=
  forall_congr' fun S => forall_congr' fun _ => planted_negligible_iff S

end TCS7167BinaryISIS

#print axioms TCS7167BinaryISIS.planted_gap
#print axioms TCS7167BinaryISIS.planted_hard_iff

/-! ===== Solutions.Atlas_tm_sequencing ===== -/

/-! # Deterministic step calculus and sequencing for Atlas machines

The Atlas output stream is write-only, so a machine cannot read what an earlier
machine printed. Sequencing is still possible when the second stage does not need
the first stage's printed bits: the composite emits the concatenation of the two
output streams. This file provides the calculus and that composition. -/

namespace AtlasTMSeq
open Atlas500.B

def zeros : ℕ → Bool := fun _ => false

/-- The symbols under the heads. -/
def rd {M : TM} (c : Config M) : Fin (M.tapes+1) → Fin (M.symbols+3) :=
  fun i => c.cells i (c.head i)

/-- One deterministic step, or `none` when the machine halts. -/
def stepCfg {M : TM} (c : Config M) : Option (Config M) :=
  match M.table c.q (rd c) false with
  | .halt => none
  | .step next wr mv out => some
      { q := next
        head := fun i => match mv i with
          | .left => c.head i - 1 | .stay => c.head i | .right => c.head i + 1
        cells := fun i j => if j = c.head i then wr i else c.cells i j
        revOutput := out.toList ++ c.revOutput }

theorem cfg_ext {M : TM} {c d : Config M} (hq : c.q = d.q) (hh : c.head = d.head)
    (hc : c.cells = d.cells) (ho : c.revOutput = d.revOutput) : c = d := by
  cases c; cases d; simp_all

def halted {M : TM} (c : Config M) : Prop := stepCfg c = none

def iterCfg {M : TM} : ℕ → Config M → Option (Config M)
  | 0, c => some c
  | k+1, c => (stepCfg c).bind (iterCfg k)

theorem sim_succ (M : TM) (t : ℕ) (c : Config M) :
    sim M (t+1) zeros c = (match stepCfg c with
      | none => some c.revOutput.reverse
      | some c' => sim M t zeros c') := by
  show (match M.table c.q (rd c) (zeros 0) with
      | .halt => some c.revOutput.reverse
      | .step next wr mv out => sim M t (fun j => zeros (j+1)) _) = _
  cases h : M.table c.q (rd c) false with
  | halt => simp only [stepCfg, h, zeros]
  | step next wr mv out => simp only [stepCfg, h, zeros]; rfl

theorem sim_zero (M : TM) (c : Config M) : sim M 0 zeros c = none := rfl

theorem sim_halt {M : TM} {c : Config M} (h : halted c) (t : ℕ) :
    sim M (t+1) zeros c = some c.revOutput.reverse := by
  rw [sim_succ, h]

/-- A finished run reaches a halting configuration. -/
theorem reach_halt (M : TM) : ∀ (t : ℕ) (c : Config M) (o : Word),
    sim M t zeros c = some o → ∃ k c', iterCfg k c = some c' ∧ halted c' ∧
      c'.revOutput.reverse = o ∧ k < t := by
  intro t
  induction t with
  | zero => intro c o h; simp [sim_zero] at h
  | succ t ih =>
    intro c o h
    rw [sim_succ] at h
    cases hs : stepCfg c with
    | none =>
      rw [hs] at h
      simp only at h
      exact ⟨0, c, rfl, hs, Option.some_injective _ h, Nat.succ_pos t⟩
    | some c' =>
      rw [hs] at h
      obtain ⟨k, c'', hk, hh, ho, hlt⟩ := ih c' o h
      exact ⟨k+1, c'', by simp [iterCfg, hs, hk], hh, ho, by omega⟩

theorem sim_of_iter (M : TM) : ∀ (k : ℕ) (c c' : Config M), iterCfg k c = some c' →
    ∀ (t : ℕ) (o : Word), sim M t zeros c' = some o → sim M (k+t) zeros c = some o := by
  intro k
  induction k with
  | zero => intro c c' h t o ho; simpa using (Option.some_injective _ h) ▸ ho
  | succ k ih =>
    intro c c' h t o ho
    simp only [iterCfg] at h
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some d =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      rw [show k+1+t = (k+t)+1 by omega, sim_succ, hs]
      exact ih d c' h t o ho

theorem stepCfg_prefix {M : TM} (c : Config M) (p : Word) :
    stepCfg { c with revOutput := c.revOutput ++ p } =
      (stepCfg c).map (fun d => { d with revOutput := d.revOutput ++ p }) := by
  have hrd : rd { c with revOutput := c.revOutput ++ p } = rd c := rfl
  simp only [stepCfg, hrd]
  cases M.table c.q (rd c) false with
  | halt => rfl
  | step next wr mv out => simp [List.append_assoc]

theorem sim_mono (M : TM) : ∀ (n : ℕ) (c : Config M) (o : Word), sim M n zeros c = some o →
    ∀ e, sim M (n+e) zeros c = some o := by
  intro n
  induction n with
  | zero => intro c o h; simp [sim_zero] at h
  | succ n ih =>
    intro c o h e
    rw [sim_succ] at h
    rw [Nat.add_right_comm, sim_succ]
    cases hs : stepCfg c with
    | none => rw [hs] at h; exact h
    | some d => rw [hs] at h; exact ih d o h e

/-- Output already printed is carried through a run unchanged. -/
theorem sim_prefix (M : TM) : ∀ (t : ℕ) (c : Config M) (o p : Word),
    sim M t zeros c = some o →
    sim M t zeros { c with revOutput := c.revOutput ++ p } = some (p.reverse ++ o) := by
  intro t
  induction t with
  | zero => intro c o p h; simp [sim_zero] at h
  | succ t ih =>
    intro c o p h
    rw [sim_succ] at h
    rw [sim_succ, stepCfg_prefix]
    cases hs : stepCfg c with
    | none =>
      rw [hs] at h
      simp only at h ⊢
      rw [← Option.some_injective _ h]
      simp
    | some d =>
      rw [hs] at h
      simp only [Option.map_some] at *
      exact ih d o p h

theorem iterCfg_add {M : TM} : ∀ (k n : ℕ) (c d e : Config M), iterCfg k c = some d →
    iterCfg n d = some e → iterCfg (k+n) c = some e := by
  intro k
  induction k with
  | zero => intro n c d e h1 h2; simp only [iterCfg] at h1; rw [← Option.some_injective _ h1] at h2
            simpa using h2
  | succ k ih =>
    intro n c d e h1 h2
    simp only [iterCfg] at h1 ⊢
    cases hs : stepCfg c with
    | none => rw [hs] at h1; simp at h1
    | some f =>
      rw [hs] at h1; simp only [Option.bind_some] at h1 ⊢
      rw [show k+1+n = (k+n)+1 by omega]
      simp only [iterCfg, hs, Option.bind_some]
      exact ih n f d e h1 h2

/-! ## Sequencing two machines with the same tapes and alphabet -/

/-- A transition table with a fixed alphabet and tape count. -/
abbrev Tbl (q s t : ℕ) := Fin (q+1) → (Fin (t+1) → Fin (s+3)) → Bool →
  Action (Fin (q+1)) (Fin (s+3)) (Fin (t+1))

abbrev mk (q s t : ℕ) (T : Tbl q s t) : TM := ⟨q, s, t, T⟩

variable {q₁ q₂ s t : ℕ}

/-- Run `T₁`; where it would halt, continue with `T₂` on the tapes it left. -/
def seqT (T₁ : Tbl q₁ s t) (T₂ : Tbl q₂ s t) : Tbl (q₁+1+q₂) s t :=
  fun i reads coin =>
    Fin.addCases (motive := fun _ => Action (Fin (q₁+1+q₂+1)) (Fin (s+3)) (Fin (t+1)))
      (fun a : Fin (q₁+1) => match T₁ a reads coin with
        | .halt => .step (Fin.natAdd (q₁+1) (0 : Fin (q₂+1))) reads (fun _ => .stay) none
        | .step n w m o => .step (Fin.castAdd (q₂+1) n) w m o)
      (fun b : Fin (q₂+1) => match T₂ b reads coin with
        | .halt => .halt
        | .step n w m o => .step (Fin.natAdd (q₁+1) n) w m o) i

def lift₁ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    Config (mk (q₁+1+q₂) s t (seqT T₁ T₂)) :=
  ⟨Fin.castAdd (q₂+1) c.q, c.head, c.cells, c.revOutput⟩

def lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    Config (mk (q₁+1+q₂) s t (seqT T₁ T₂)) :=
  ⟨Fin.natAdd (q₁+1) c.q, c.head, c.cells, c.revOutput⟩

/-- The handover configuration: `T₂` starts in its initial state on the tapes
`T₁` left, with the output printed so far kept. -/
def handover {T₂ : Tbl q₂ s t} {M : TM} (c : Config M) (h : M.tapes = t) (hs : M.symbols = s) :
    Config (mk q₂ s t T₂) :=
  ⟨0, fun i => c.head (h ▸ i), fun i j => hs ▸ c.cells (h ▸ i) j, c.revOutput⟩

@[simp] theorem lift₁_q {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    (lift₁ (T₂ := T₂) c).q = Fin.castAdd (q₂+1) c.q := rfl
@[simp] theorem lift₂_q {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    (lift₂ (T₁ := T₁) c).q = Fin.natAdd (q₁+1) c.q := rfl
@[simp] theorem lift₁_rd {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    rd (lift₁ (T₂ := T₂) c) = rd c := rfl
@[simp] theorem lift₂_rd {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    rd (lift₂ (T₁ := T₁) c) = rd c := rfl

theorem step_lift₁ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁)) :
    stepCfg (lift₁ (T₂ := T₂) c) = match stepCfg c with
      | some d => some (lift₁ d)
      | none => some (lift₂ (T₁ := T₁) ⟨0, c.head, c.cells, c.revOutput⟩) := by
  simp only [stepCfg, lift₁_q, lift₁_rd]
  rw [show (seqT T₁ T₂) (Fin.castAdd (q₂+1) c.q) (rd c) false =
    (match T₁ c.q (rd c) false with
      | .halt => .step (Fin.natAdd (q₁+1) (0 : Fin (q₂+1))) (rd c) (fun _ => .stay) none
      | .step n w m o => .step (Fin.castAdd (q₂+1) n) w m o) from by
    simp only [seqT, Fin.addCases_left]]
  cases h : T₁ c.q (rd c) false with
  | halt =>
    simp only [h, lift₁, lift₂]
    refine congrArg some ?_
    simp only [Config.mk.injEq, true_and, and_true]
    refine ⟨?_, rfl⟩
    funext i j
    by_cases hj : j = c.head i
    · simp [hj, rd]
    · simp [hj]
  | step n w m o => simp only [h]; rfl

theorem step_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₂ s t T₂)) :
    stepCfg (lift₂ (T₁ := T₁) c) = (stepCfg c).map lift₂ := by
  simp only [stepCfg, lift₂_q, lift₂_rd]
  rw [show (seqT T₁ T₂) (Fin.natAdd (q₁+1) c.q) (rd c) false =
    (match T₂ c.q (rd c) false with
      | .halt => .halt
      | .step n w m o => .step (Fin.natAdd (q₁+1) n) w m o) from by
    simp only [seqT, Fin.addCases_right]]
  cases h : T₂ c.q (rd c) false with
  | halt => simp only [h]; rfl
  | step n w m o => simp only [h]; rfl

/-- The second stage runs exactly as it would alone. -/
theorem sim_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} :
    ∀ (n : ℕ) (c : Config (mk q₂ s t T₂)),
      sim (mk (q₁+1+q₂) s t (seqT T₁ T₂)) n zeros (lift₂ (T₁ := T₁) c)
        = sim (mk q₂ s t T₂) n zeros c := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    rw [sim_succ, sim_succ, step_lift₂]
    cases hs : stepCfg c with
    | none => simp only [hs, Option.map_none]; rfl
    | some d => simp only [hs, Option.map_some]; exact ih d

/-- The first stage runs exactly as it would alone, then hands over. -/
theorem iter_lift₁ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} :
    ∀ (k : ℕ) (c d : Config (mk q₁ s t T₁)), iterCfg k c = some d →
      iterCfg k (lift₁ (T₂ := T₂) c) = some (lift₁ d) := by
  intro k
  induction k with
  | zero => intro c d h; simpa [iterCfg] using congrArg (Option.map lift₁) h
  | succ k ih =>
    intro c d h
    simp only [iterCfg] at h ⊢
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some e =>
      rw [hs] at h; simp only [Option.bind_some] at h
      rw [step_lift₁, hs]
      simpa using ih e d h

/-- **Sequencing.** If the first machine reaches a halt after `k` steps, the
composite hands over to the second machine, whose output is appended. -/
theorem seq_run {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} (c : Config (mk q₁ s t T₁))
    (k : ℕ) (d : Config (mk q₁ s t T₁)) (hk : iterCfg k c = some d) (hh : halted d)
    (n : ℕ) (o : Word)
    (h₂ : sim (mk q₂ s t T₂) n zeros ⟨0, d.head, d.cells, []⟩ = some o) :
    sim (mk (q₁+1+q₂) s t (seqT T₁ T₂)) (k + 1 + n) zeros (lift₁ (T₂ := T₂) c)
      = some (d.revOutput.reverse ++ o) := by
  have hstep : iterCfg (k+1) (lift₁ (T₂ := T₂) c) =
      some (lift₂ (T₁ := T₁) (T₂ := T₂) ⟨0, d.head, d.cells, d.revOutput⟩) := by
    have h1 := iter_lift₁ (T₂ := T₂) k c d hk
    have h2 : iterCfg 1 (lift₁ (T₂ := T₂) d) =
        some (lift₂ (T₁ := T₁) (T₂ := T₂) ⟨0, d.head, d.cells, d.revOutput⟩) := by
      have hh' : stepCfg d = none := hh
      simp only [iterCfg, step_lift₁, hh']
      rfl
    exact iterCfg_add k 1 _ _ _ h1 h2
  refine sim_of_iter _ (k+1) _ _ hstep n _ ?_
  rw [sim_lift₂]
  have := sim_prefix (mk q₂ s t T₂) n ⟨0, d.head, d.cells, []⟩ o d.revOutput h₂
  simpa using this

/-! ## Running a machine on a chosen subset of the tapes

`remapT σ τ T` runs `T` with its tape `i` stored at tape `σ i`, leaving every
other tape untouched. `τ` is the partial inverse of `σ`. -/

def remapT {t₂ : ℕ} (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (T : Tbl q₁ s t₂) : Tbl q₁ s t :=
  fun i reads coin => match T i (fun k => reads (σ k)) coin with
    | .halt => .halt
    | .step n w m o =>
        .step n (fun k => match τ k with | some a => w a | none => reads k)
                (fun k => match τ k with | some a => m a | none => .stay) o

variable {t₂ : ℕ} {σ : Fin (t₂+1) → Fin (t+1)} {τ : Fin (t+1) → Option (Fin (t₂+1))}
  {T : Tbl q₁ s t₂}

/-- The remapped configuration stores `c`'s tapes at the `σ`-images. -/
structure Mirrors (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (T : Tbl q₁ s t₂) (c : Config (mk q₁ s t₂ T)) (C : Config (mk q₁ s t (remapT σ τ T))) :
    Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  out : C.revOutput = c.revOutput

/-- Tapes outside the image of `σ` are not disturbed. -/
def Frozen (σ : Fin (t₂+1) → Fin (t+1)) {M M' : TM} (hM : M.tapes = t) (hM' : M'.tapes = t)
    (C : Config M) (D : Config M') : Prop :=
  ∀ k : Fin (t+1), (∀ i, σ i ≠ k) → D.head (hM' ▸ k) = C.head (hM ▸ k) ∧
    ∀ j, (D.cells (hM' ▸ k) j).val = (C.cells (hM ▸ k) j).val

theorem rd_mirror (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q₁ s t₂ T)}
    {C : Config (mk q₁ s t (remapT σ τ T))} (h : Mirrors σ τ T c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k; simp only [rd]; rw [h.head k, h.cells k]

theorem table_remap {c : Config (mk q₁ s t₂ T)} {C : Config (mk q₁ s t (remapT σ τ T))}
    (hτ : ∀ i, τ (σ i) = some i) (h : Mirrors σ τ T c C) :
    remapT σ τ T C.q (rd C) false =
      match T c.q (rd c) false with
      | .halt => .halt
      | .step n w m o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => m a | none => .stay) o := by
  simp only [remapT, h.state, rd_mirror hτ h]

theorem step_remap_none (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q₁ s t₂ T)}
    {C : Config (mk q₁ s t (remapT σ τ T))} (h : Mirrors σ τ T c C) (hc : stepCfg c = none) :
    stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_remap hτ h]
  cases hT : T c.q (rd c) false with
  | halt => rfl
  | step n w m o => rw [hT] at hc; simp at hc

theorem step_remap_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    {c d : Config (mk q₁ s t₂ T)} {C : Config (mk q₁ s t (remapT σ τ T))}
    (h : Mirrors σ τ T c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ Mirrors σ τ T d D ∧ Frozen σ rfl rfl C D := by
  simp only [stepCfg] at hc
  cases hT : T c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w m o =>
    rw [hT] at hc
    simp only [Option.some.injEq] at hc
    subst hc
    refine ⟨{ q := n
              head := fun k => match (match τ k with | some a => m a | none => Move.stay) with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then
                (match τ k with | some a => w a | none => rd C k) else C.cells k j
              revOutput := o.toList ++ C.revOutput }, ?_, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp only [stepCfg]; rw [table_remap hτ h, hT]
    · intro i
      simp only [hτ i, h.head i]
      try cases m i <;> simp [h.head i]
    · intro i j
      simp only [hτ i, h.head i, h.cells i]
      try by_cases hj : j = c.head i <;> simp [hj]
    · simp only [h.out]
    · intro k hk
      have hτk : τ k = none := by
        cases hk' : τ k with
        | none => rfl
        | some a => exact absurd (hτ' k a hk') (hk a)
      refine ⟨by simp [hτk], fun j => ?_⟩
      by_cases hj : j = C.head k <;> simp [hj, hτk, rd]

theorem Frozen.trans {M M' M'' : TM} {h : M.tapes = t} {h' : M'.tapes = t} {h'' : M''.tapes = t}
    {C : Config M} {D : Config M'} {E : Config M''}
    (h1 : Frozen σ h h' C D) (h2 : Frozen σ h' h'' D E) : Frozen σ h h'' C E := by
  intro k hk
  exact ⟨(h2 k hk).1.trans (h1 k hk).1, fun j => ((h2 k hk).2 j).trans ((h1 k hk).2 j)⟩

theorem Frozen.refl {M : TM} {h : M.tapes = t} (C : Config M) : Frozen σ h h C C :=
  fun _ _ => ⟨rfl, fun _ => rfl⟩

/-- A whole run of the remapped machine mirrors the original and freezes the
tapes outside the image. -/
theorem iter_remap (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) :
    ∀ (k : ℕ) (c d : Config (mk q₁ s t₂ T)) (C : Config (mk q₁ s t (remapT σ τ T))),
      Mirrors σ τ T c C → iterCfg k c = some d →
      ∃ D, iterCfg k C = some D ∧ Mirrors σ τ T d D ∧ Frozen σ rfl rfl C D := by
  intro k
  induction k with
  | zero =>
    intro c d C hm hk
    simp only [iterCfg, Option.some.injEq] at hk
    subst hk
    exact ⟨C, rfl, hm, Frozen.refl C⟩
  | succ k ih =>
    intro c d C hm hk
    simp only [iterCfg] at hk
    cases hs : stepCfg c with
    | none => rw [hs] at hk; simp at hk
    | some e =>
      rw [hs] at hk; simp only [Option.bind_some] at hk
      obtain ⟨E, hE, hmE, hfE⟩ := step_remap_some hτ hτ' hm hs
      obtain ⟨D, hD, hmD, hfD⟩ := ih e d E hmE hk
      exact ⟨D, by simp only [iterCfg, hE, Option.bind_some, hD], hmD, hfE.trans hfD⟩

/-- The remapped machine prints exactly what the original prints. -/
theorem sim_remap (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) :
    ∀ (n : ℕ) (c : Config (mk q₁ s t₂ T)) (C : Config (mk q₁ s t (remapT σ τ T))),
      Mirrors σ τ T c C →
      sim (mk q₁ s t (remapT σ τ T)) n zeros C = sim (mk q₁ s t₂ T) n zeros c := by
  intro n
  induction n with
  | zero => intro c C _; rfl
  | succ n ih =>
    intro c C hm
    rw [sim_succ, sim_succ]
    cases hs : stepCfg c with
    | none =>
      rw [step_remap_none hτ hm hs]
      simp only [hm.out]
    | some d =>
      obtain ⟨D, hD, hmD, _⟩ := step_remap_some hτ hτ' hm hs
      rw [hD]
      exact ih d D hmD

/-! ## Enlarging the tape alphabet

A machine with `s` symbols runs unchanged inside an alphabet with `s' ≥ s`
symbols: every cell holds the image of the symbol the original machine has
there, so reading back is exact. -/

def symEmb {s s' : ℕ} (h : s ≤ s') : Fin (s+3) → Fin (s'+3) := fun x => ⟨x.val, by omega⟩

def symClamp (s : ℕ) {s' : ℕ} : Fin (s'+3) → Fin (s+3) := fun x =>
  if h : x.val < s+3 then ⟨x.val, h⟩ else 0

theorem symClamp_symEmb {s s' : ℕ} (h : s ≤ s') (x : Fin (s+3)) :
    symClamp s (symEmb h x) = x := by
  have hx : ((symEmb h x).val) < s + 3 := x.isLt
  simp only [symClamp]
  rw [dif_pos hx]
  rfl

def liftSymT {s s' : ℕ} (h : s ≤ s') (T : Tbl q₁ s t) : Tbl q₁ s' t :=
  fun i reads coin => match T i (fun k => symClamp s (reads k)) coin with
    | .halt => .halt
    | .step n w m o => .step n (fun k => symEmb h (w k)) m o

structure SymMirrors {s s' : ℕ} (h : s ≤ s') (T : Tbl q₁ s t)
    (c : Config (mk q₁ s t T)) (C : Config (mk q₁ s' t (liftSymT h T))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head i = c.head i
  cells : ∀ i j, C.cells i j = symEmb h (c.cells i j)
  out : C.revOutput = c.revOutput

variable {s' : ℕ}

theorem table_liftSym {h : s ≤ s'} {T : Tbl q₁ s t} {c : Config (mk q₁ s t T)}
    {C : Config (mk q₁ s' t (liftSymT h T))} (hm : SymMirrors h T c C) :
    liftSymT h T C.q (rd C) false =
      match T c.q (rd c) false with
      | .halt => .halt
      | .step n w m o => .step n (fun k => symEmb h (w k)) m o := by
  have hrd : (fun k => symClamp s (rd C k)) = rd c := by
    funext k
    simp only [rd]
    rw [hm.head k, hm.cells k (c.head k), symClamp_symEmb]
  simp only [liftSymT, hm.state, hrd]
  cases T c.q (rd c) false <;> rfl

theorem step_liftSym_none {h : s ≤ s'} {T : Tbl q₁ s t} {c : Config (mk q₁ s t T)}
    {C : Config (mk q₁ s' t (liftSymT h T))} (hm : SymMirrors h T c C) (hc : stepCfg c = none) :
    stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_liftSym hm]
  cases hT : T c.q (rd c) false with
  | halt => rfl
  | step n w m o => rw [hT] at hc; simp at hc

theorem step_liftSym_some {h : s ≤ s'} {T : Tbl q₁ s t} {c d : Config (mk q₁ s t T)}
    {C : Config (mk q₁ s' t (liftSymT h T))} (hm : SymMirrors h T c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ SymMirrors h T d D := by
  simp only [stepCfg] at hc
  cases hT : T c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w m o =>
    rw [hT] at hc
    simp only [Option.some.injEq] at hc
    subst hc
    refine ⟨{ q := n
              head := fun k => match m k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then symEmb h (w k) else C.cells k j
              revOutput := o.toList ++ C.revOutput }, ?_, ⟨rfl, ?_, ?_, ?_⟩⟩
    · simp only [stepCfg]; rw [table_liftSym hm, hT]
    · intro i; cases m i <;> simp [hm.head i]
    · intro i j
      simp only [hm.head i, hm.cells i j]
      by_cases hj : j = c.head i <;> simp [hj]
    · simp only [hm.out]

theorem sim_liftSym {h : s ≤ s'} {T : Tbl q₁ s t} :
    ∀ (n : ℕ) (c : Config (mk q₁ s t T)) (C : Config (mk q₁ s' t (liftSymT h T))),
      SymMirrors h T c C →
      sim (mk q₁ s' t (liftSymT h T)) n zeros C = sim (mk q₁ s t T) n zeros c := by
  intro n
  induction n with
  | zero => intro c C _; rfl
  | succ n ih =>
    intro c C hm
    rw [sim_succ, sim_succ]
    cases hs : stepCfg c with
    | none => rw [step_liftSym_none hm hs]; simp only [hm.out]
    | some d =>
      obtain ⟨D, hD, hmD⟩ := step_liftSym_some hm hs
      rw [hD]; exact ih d D hmD

theorem iter_liftSym {h : s ≤ s'} {T : Tbl q₁ s t} :
    ∀ (k : ℕ) (c d : Config (mk q₁ s t T)) (C : Config (mk q₁ s' t (liftSymT h T))),
      SymMirrors h T c C → iterCfg k c = some d →
      ∃ D, iterCfg k C = some D ∧ SymMirrors h T d D := by
  intro k
  induction k with
  | zero =>
    intro c d C hm hk
    simp only [iterCfg, Option.some.injEq] at hk
    subst hk
    exact ⟨C, rfl, hm⟩
  | succ k ih =>
    intro c d C hm hk
    simp only [iterCfg] at hk
    cases hs : stepCfg c with
    | none => rw [hs] at hk; simp at hk
    | some e =>
      rw [hs] at hk; simp only [Option.bind_some] at hk
      obtain ⟨E, hE, hmE⟩ := step_liftSym_some hm hs
      obtain ⟨D, hD, hmD⟩ := ih e d E hmE hk
      exact ⟨D, by simp only [iterCfg, hE, Option.bind_some, hD], hmD⟩

/-! ## The input encoding -/

/-- Blank, `false` and `true` as tape symbols, in the encoding used by `initial`. -/
def sym (s : ℕ) : Bool → Fin (s+3) := fun b => if b then 2 else 1

/-- Copy tape `0` onto tape `dst`, then put both heads back at position `0`.
State `0` copies rightwards, state `1` returns, state `2` halts. -/
def copyT (s t : ℕ) (dst : Fin (t+1)) : Tbl 2 s t :=
  fun i reads _ =>
    match i with
    | 0 =>
      if reads 0 = 0 then
        .step 1 reads (fun k => if k = 0 ∨ k = dst then .left else .stay) none
      else
        .step 0 (fun k => if k = dst then reads 0 else reads k)
          (fun k => if k = 0 ∨ k = dst then .right else .stay) none
    | 1 =>
      if reads 0 = 0 then
        .step 2 reads (fun k => if k = 0 ∨ k = dst then .right else .stay) none
      else
        .step 1 reads (fun k => if k = 0 ∨ k = dst then .left else .stay) none
    | 2 => .halt

/-- The cells of tape `0` of a fresh configuration: the input, blanks elsewhere. -/
def inputCells (s : ℕ) (w : Word) : ℤ → Fin (s+3) := fun pos =>
  if pos ≥ 0 then (match w[pos.toNat]? with | none => 0 | some b => sym s b) else 0

theorem inputCells_eq (M : TM) (w : Word) (pos : ℤ) :
    (initial M w).cells 0 pos = inputCells M.symbols w pos := by
  simp only [initial, inputCells, sym]
  by_cases h : (0 : Fin (M.tapes+1)) = 0 ∧ pos ≥ 0
  · simp only [h, if_true, if_pos h.2]
    cases hw : w[pos.toNat]? with
    | none => rfl
    | some b => cases b <;> rfl
  · have h2 : ¬ (pos ≥ 0) := by tauto
    simp [h2, h]

theorem inputCells_blank (s : ℕ) (w : Word) (pos : ℤ) (h : pos < 0 ∨ w.length ≤ pos) :
    inputCells s w pos = 0 := by
  simp only [inputCells]
  rcases h with h | h
  · simp [not_le.mpr h, Int.not_le.mpr h]
  · have hp : 0 ≤ pos := le_trans (Int.ofNat_zero_le _) h
    have : w.length ≤ pos.toNat := by omega
    simp [hp, List.getElem?_eq_none this]

theorem inputCells_ne (s : ℕ) (w : Word) (pos : ℤ) (h0 : 0 ≤ pos) (h : pos < w.length) :
    inputCells s w pos ≠ 0 := by
  have hp : pos.toNat < w.length := by omega
  simp only [inputCells, if_pos h0, List.getElem?_eq_getElem hp, sym]
  cases w[pos.toNat] <;>
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega),
      Nat.mod_eq_of_lt (show 2 < s+3 by omega)]


/-! ## Starting a machine inside a composite -/

theorem initial_cells_zero (M : TM) (w : Word) {k : Fin (M.tapes+1)} (hk : k ≠ 0) (j : ℤ) :
    (initial M w).cells k j = 0 := by
  simp only [initial]
  rw [if_neg (by tauto)]

@[simp] theorem initial_q (M : TM) (w : Word) : (initial M w).q = 0 := rfl
@[simp] theorem initial_head (M : TM) (w : Word) (i : Fin (M.tapes+1)) : (initial M w).head i = 0 :=
  rfl
@[simp] theorem initial_out (M : TM) (w : Word) : (initial M w).revOutput = [] := rfl

/-- A machine may be started inside a composite as soon as its input tape holds
the input, its other tapes are blank and all its heads are at `0`. -/
theorem mirrors_of_fresh {T : Tbl q₁ s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (t₂+1))} (C : Config (mk q₁ s t (remapT σ τ T))) (w : Word)
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = (initial (mk q₁ s t₂ T) w).cells 0 j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0) :
    Mirrors σ τ T (initial (mk q₁ s t₂ T) w) C := by
  refine ⟨by simpa using hq, by simpa using hhead, fun i j => ?_, by simpa using hout⟩
  by_cases hi : i = 0
  · subst hi; exact hin j
  · rw [hblank i hi j, initial_cells_zero _ w hi j]

theorem iter_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} :
    ∀ (k : ℕ) (c d : Config (mk q₂ s t T₂)), iterCfg k c = some d →
      iterCfg k (lift₂ (T₁ := T₁) c) = some (lift₂ d) := by
  intro k
  induction k with
  | zero => intro c d h; simpa [iterCfg] using congrArg (Option.map lift₂) h
  | succ k ih =>
    intro c d h
    simp only [iterCfg] at h ⊢
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some e =>
      rw [hs] at h; simp only [Option.bind_some] at h
      rw [step_lift₂, hs]
      simpa using ih e d h

theorem halted_lift₂ {T₁ : Tbl q₁ s t} {T₂ : Tbl q₂ s t} {c : Config (mk q₂ s t T₂)}
    (h : halted c) : halted (lift₂ (T₁ := T₁) c) := by
  show stepCfg _ = none
  rw [step_lift₂]
  simp [show stepCfg c = none from h]

/-- The same input looks the same in a larger alphabet. -/
theorem symMirrors_initial {s' : ℕ} (h : s ≤ s') (T : Tbl q₁ s t) (w : Word) :
    SymMirrors h T (initial (mk q₁ s t T) w) (initial (mk q₁ s' t (liftSymT h T)) w) := by
  refine ⟨rfl, fun i => rfl, fun i j => ?_, rfl⟩
  refine Fin.val_injective ?_
  simp only [initial, symEmb]
  split_ifs with hc
  · cases hw : w[j.toNat]? with
    | none => rfl
    | some b =>
      cases b <;>
        simp [Nat.mod_eq_of_lt (show 1 < s+3 by omega), Nat.mod_eq_of_lt (show 2 < s+3 by omega),
          Nat.mod_eq_of_lt (show 1 < s'+3 by omega), Nat.mod_eq_of_lt (show 2 < s'+3 by omega)]
  · rfl

/-! ## Running a foreign machine inside a composite

Everything a reduction needs about an `FP` machine placed inside a larger
machine: it prints its own output, finishes within its own time bound, and
leaves every tape outside its own block untouched. -/

theorem foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (C : Config (mk M.states s t (remapT σ τ (liftSymT hs M.table)))) (w : Word)
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (remapT σ τ (liftSymT hs M.table)))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧
        D.revOutput.reverse = fM w ∧ Frozen σ rfl rfl C D := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  have hmC : Mirrors σ τ (liftSymT hs M.table)
      (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) C := by
    refine mirrors_of_fresh C w hq hout hhead (fun j => ?_) hblank
    rw [hin j, inputCells_eq (mk M.states s M.tapes (liftSymT hs M.table)) w j]
  obtain ⟨D, hD, hmD, hfr⟩ := iter_remap hτ hτ' n _ DL C hmC hDL
  refine ⟨n, D, le_of_lt hlt, hD, ?_, ?_, hfr⟩
  · exact step_remap_none hτ hmD (step_liftSym_none hmL hhalt)
  · rw [hmD.out, hmL.out, hoM]

end AtlasTMSeq

/-! ===== Solutions.Atlas_tm_copy ===== -/

namespace AtlasTMCopy
open Atlas500.B AtlasTMSeq

variable {s t : ℕ}

variable {dst : Fin (t+1)}

/-- A configuration of the copier: tapes `0` and `dst` have contents `c0`, `cd`
and share the head position `p`; every other tape is as in `base`. -/
def mkCfg (dst : Fin (t+1)) (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : Config (mk 2 s t (copyT s t dst)) :=
  { q := q
    head := fun k => if k = 0 ∨ k = dst then p else base.head k
    cells := fun k => if k = 0 then c0 else if k = dst then cd else base.cells k
    revOutput := base.revOutput }

@[simp] theorem rd_mkCfg_zero (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : rd (mkCfg dst q p c0 cd base) 0 = c0 p := by
  simp [rd, mkCfg]

@[simp] theorem rd_mkCfg_dst (hd : dst ≠ 0) (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : rd (mkCfg dst q p c0 cd base) dst = cd p := by
  simp [rd, mkCfg, Ne.symm hd, hd]

theorem rd_mkCfg_other {k : Fin (t+1)} (h0 : k ≠ 0) (hk : k ≠ dst) (q : Fin 3) (p : ℤ)
    (c0 cd : ℤ → Fin (s+3)) (base : Config (mk 2 s t (copyT s t dst))) :
    rd (mkCfg dst q p c0 cd base) k = base.cells k (base.head k) := by
  simp [rd, mkCfg, h0, hk]

@[simp] theorem mkCfg_q (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : (mkCfg dst q p c0 cd base).q = q := rfl

/-- One step of the copying loop. -/
theorem step_copy (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hne : c0 p ≠ 0) :
    stepCfg (mkCfg dst 0 p c0 cd base) =
      some (mkCfg dst 0 (p+1) c0 (fun j => if j = p then c0 p else cd j) base) := by
  have htab : copyT s t dst (mkCfg dst 0 p c0 cd base).q (rd (mkCfg dst 0 p c0 cd base)) false =
      .step 0 (fun k => if k = dst then c0 p else rd (mkCfg dst 0 p c0 cd base) k)
        (fun k => if k = 0 ∨ k = dst then .right else .stay) none := by
    show (if rd (mkCfg dst 0 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_neg hne]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ ?_ rfl)
  · funext k
    simp only [mkCfg]
    by_cases h : k = 0 ∨ k = dst <;> simp [h]
  · funext k j
    simp only [mkCfg, rd]
    by_cases h0 : k = 0
    · subst h0
      by_cases hj : j = p <;> simp [hj, Ne.symm hd]
    · by_cases hk : k = dst
      · rw [hk]
        by_cases hj : j = p <;> simp [hj, hd, Ne.symm hd]
      · have hor : (k = 0 ∨ k = dst) = False := by simp [h0, hk]
        simp only [hor, if_false, if_neg h0, if_neg hk]
        by_cases hj : j = base.head k
        · rw [if_pos hj, hj]
        · rw [if_neg hj]

theorem keep_cells (q : Fin 3) (p : ℤ) (c0 cd : ℤ → Fin (s+3)) (hd : dst ≠ 0)
    (base : Config (mk 2 s t (copyT s t dst))) :
    (fun k j => if j = (mkCfg dst q p c0 cd base).head k then
        rd (mkCfg dst q p c0 cd base) k else (mkCfg dst q p c0 cd base).cells k j)
      = (mkCfg dst q p c0 cd base).cells := by
  funext k j
  by_cases hj : j = (mkCfg dst q p c0 cd base).head k
  · rw [if_pos hj, hj]; rfl
  · rw [if_neg hj]

/-- Turning round at the right end. -/
theorem step_turn (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hz : c0 p = 0) :
    stepCfg (mkCfg dst 0 p c0 cd base) = some (mkCfg dst 1 (p-1) c0 cd base) := by
  have htab : copyT s t dst (mkCfg dst 0 p c0 cd base).q (rd (mkCfg dst 0 p c0 cd base)) false =
      .step 1 (rd (mkCfg dst 0 p c0 cd base))
        (fun k => if k = 0 ∨ k = dst then .left else .stay) none := by
    show (if rd (mkCfg dst 0 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_pos hz]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ (keep_cells 0 p c0 cd hd base) rfl)
  funext k
  simp only [mkCfg]
  by_cases h : k = 0 ∨ k = dst <;> simp [h]

/-- One step of the return sweep. -/
theorem step_back (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hne : c0 p ≠ 0) :
    stepCfg (mkCfg dst 1 p c0 cd base) = some (mkCfg dst 1 (p-1) c0 cd base) := by
  have htab : copyT s t dst (mkCfg dst 1 p c0 cd base).q (rd (mkCfg dst 1 p c0 cd base)) false =
      .step 1 (rd (mkCfg dst 1 p c0 cd base))
        (fun k => if k = 0 ∨ k = dst then .left else .stay) none := by
    show (if rd (mkCfg dst 1 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_neg hne]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ (keep_cells 1 p c0 cd hd base) rfl)
  funext k
  simp only [mkCfg]
  by_cases h : k = 0 ∨ k = dst <;> simp [h]

/-- Stepping back onto position `0` and stopping. -/
theorem step_done (hd : dst ≠ 0) (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) (hz : c0 p = 0) :
    stepCfg (mkCfg dst 1 p c0 cd base) = some (mkCfg dst 2 (p+1) c0 cd base) := by
  have htab : copyT s t dst (mkCfg dst 1 p c0 cd base).q (rd (mkCfg dst 1 p c0 cd base)) false =
      .step 2 (rd (mkCfg dst 1 p c0 cd base))
        (fun k => if k = 0 ∨ k = dst then .right else .stay) none := by
    show (if rd (mkCfg dst 1 p c0 cd base) 0 = 0 then _ else _) = _
    rw [rd_mkCfg_zero, if_pos hz]
  simp only [stepCfg, htab]
  refine congrArg some (cfg_ext rfl ?_ (keep_cells 1 p c0 cd hd base) rfl)
  funext k
  simp only [mkCfg]
  by_cases h : k = 0 ∨ k = dst <;> simp [h]

theorem halted_two (p : ℤ) (c0 cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) : halted (mkCfg dst 2 p c0 cd base) := by
  show stepCfg _ = none
  simp only [stepCfg]
  rfl

/-- The prefix of `c0` copied so far. -/
def copied (c0 : ℤ → Fin (s+3)) (j : ℤ) : ℤ → Fin (s+3) :=
  fun pos => if 0 ≤ pos ∧ pos < j then c0 pos else 0

theorem copy_loop (hd : dst ≠ 0) (w : Word) (base : Config (mk 2 s t (copyT s t dst))) :
    ∀ j : ℕ, j ≤ w.length →
      iterCfg j (mkCfg dst 0 0 (inputCells s w) (copied (inputCells s w) 0) base) =
        some (mkCfg dst 0 j (inputCells s w) (copied (inputCells s w) j) base) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hstep := step_copy hd (j : ℤ) (inputCells s w) (copied (inputCells s w) j) base
      (inputCells_ne s w j (by positivity) (by exact_mod_cast Nat.lt_of_succ_le hj))
    have hc : (fun x : ℤ => if x = (j : ℤ) then inputCells s w (j : ℤ)
        else copied (inputCells s w) (j : ℤ) x) = copied (inputCells s w) ((j : ℕ) + 1 : ℕ) := by
      funext x
      simp only [copied]
      by_cases hx : x = (j : ℤ)
      · have h2 : (0:ℤ) ≤ x ∧ x < (((j:ℕ)+1 : ℕ) : ℤ) := by
          constructor <;> (rw [hx]; push_cast; omega)
        rw [if_pos hx, if_pos h2, hx]
      · rw [if_neg hx]
        by_cases h1 : (0:ℤ) ≤ x ∧ x < (j : ℤ)
        · have h2 : (0:ℤ) ≤ x ∧ x < (((j:ℕ)+1 : ℕ) : ℤ) := by
            obtain ⟨a, b⟩ := h1; push_cast at b ⊢; omega
          rw [if_pos h1, if_pos h2]
        · have h2 : ¬ ((0:ℤ) ≤ x ∧ x < (((j:ℕ)+1 : ℕ) : ℤ)) := by
            push_cast at h1 ⊢
            rcases Int.lt_or_le x 0 with h | h
            · omega
            · have : ¬ x < (j:ℤ) := by tauto
              omega
          rw [if_neg h1, if_neg h2]
    refine iterCfg_add j 1 _ _ _ (ih (by omega)) ?_
    simp only [iterCfg, hstep, Option.bind_some, hc]
    norm_num

theorem back_loop (hd : dst ≠ 0) (w : Word) (cd : ℤ → Fin (s+3))
    (base : Config (mk 2 s t (copyT s t dst))) :
    ∀ i : ℕ, i ≤ w.length →
      iterCfg i (mkCfg dst 1 ((w.length : ℤ) - 1) (inputCells s w) cd base) =
        some (mkCfg dst 1 ((w.length : ℤ) - 1 - i) (inputCells s w) cd base) := by
  intro i
  induction i with
  | zero => intro _; simp [iterCfg]
  | succ i ih =>
    intro hi
    refine iterCfg_add i 1 _ _ _ (ih (by omega)) ?_
    have hpos : (0:ℤ) ≤ (w.length : ℤ) - 1 - i := by
      have : (i : ℤ) + 1 ≤ (w.length : ℤ) := by exact_mod_cast hi
      omega
    have hlt : (w.length : ℤ) - 1 - i < w.length := by omega
    have hstep := step_back hd ((w.length : ℤ) - 1 - i) (inputCells s w) cd base
      (inputCells_ne s w _ hpos hlt)
    simp only [iterCfg, hstep, Option.bind_some]
    congr 2
    push_cast
    ring

theorem copied_full (w : Word) : copied (inputCells s w) (w.length : ℤ) = inputCells s w := by
  funext pos
  simp only [copied]
  by_cases h : (0:ℤ) ≤ pos ∧ pos < (w.length : ℤ)
  · rw [if_pos h]
  · rw [if_neg h]
    refine (inputCells_blank s w pos ?_).symm
    rcases Int.lt_or_le pos 0 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)

theorem copied_zero (c0 : ℤ → Fin (s+3)) : copied c0 0 = fun _ => 0 := by
  funext pos; simp only [copied]; rw [if_neg (by omega)]

/-- The copier finishes in `2|w|+2` steps with tape `dst` holding the input and
both heads back at `0`. -/
theorem copy_run (hd : dst ≠ 0) (w : Word) (base : Config (mk 2 s t (copyT s t dst))) :
    iterCfg (2*w.length + 2) (mkCfg dst 0 0 (inputCells s w) (fun _ => 0) base)
      = some (mkCfg dst 2 0 (inputCells s w) (inputCells s w) base) := by
  have h1 := copy_loop hd w base w.length le_rfl
  rw [copied_zero] at h1
  have h2 : iterCfg 1 (mkCfg dst 0 (w.length : ℤ) (inputCells s w)
      (copied (inputCells s w) (w.length : ℤ)) base)
      = some (mkCfg dst 1 ((w.length : ℤ) - 1) (inputCells s w) (inputCells s w) base) := by
    rw [copied_full]
    have hz : inputCells s w (w.length : ℤ) = 0 := inputCells_blank s w _ (Or.inr le_rfl)
    simp only [iterCfg, step_turn hd (w.length : ℤ) (inputCells s w) (inputCells s w) base hz,
      Option.bind_some]
  have h3 := back_loop hd w (inputCells s w) base w.length le_rfl
  have h4 : iterCfg 1 (mkCfg dst 1 ((w.length : ℤ) - 1 - w.length) (inputCells s w)
      (inputCells s w) base) = some (mkCfg dst 2 0 (inputCells s w) (inputCells s w) base) := by
    have hz : inputCells s w ((w.length : ℤ) - 1 - w.length) = 0 :=
      inputCells_blank s w _ (Or.inl (by omega))
    simp only [iterCfg, step_done hd _ _ _ base hz, Option.bind_some]
    congr 2
    omega
  have hA := iterCfg_add w.length 1 _ _ _ h1 h2
  have hB := iterCfg_add w.length 1 _ _ _ h3 h4
  have := iterCfg_add (w.length + 1) (w.length + 1) _ _ _ hA hB
  rw [show 2*w.length + 2 = (w.length+1) + (w.length+1) by ring]
  exact this

theorem initial_eq (hd : dst ≠ 0) (w : Word) :
    initial (mk 2 s t (copyT s t dst)) w
      = mkCfg dst 0 0 (inputCells s w) (fun _ => 0) (initial (mk 2 s t (copyT s t dst)) w) := by
  refine cfg_ext rfl ?_ ?_ rfl
  · funext k; simp only [mkCfg, initial]; by_cases h : k = 0 ∨ k = dst <;> simp [h]
  · funext k j
    simp only [mkCfg]
    by_cases h0 : k = 0
    · subst h0
      simp only [if_true, if_pos rfl, eq_self_iff_true]
      exact inputCells_eq (mk 2 s t (copyT s t dst)) w j
    · by_cases hk : k = dst
      · rw [hk]
        simp only [if_neg (Ne.symm hd), if_true, initial]
        rw [if_neg hd, if_neg (show ¬ (dst = 0 ∧ (0:ℤ) ≤ j) from fun h => hd h.1)]
      · simp [h0, hk]

/-- From a fresh start the copier reaches its halting configuration. -/
theorem copy_from_initial (hd : dst ≠ 0) (w : Word) :
    ∃ c, iterCfg (2*w.length + 2) (initial (mk 2 s t (copyT s t dst)) w) = some c ∧ halted c ∧
      c.revOutput = [] ∧ c.head = (fun _ => 0) ∧
      (∀ j, c.cells 0 j = inputCells s w j) ∧ (∀ j, c.cells dst j = inputCells s w j) ∧
      (∀ k, k ≠ 0 → k ≠ dst → ∀ j, c.cells k j = (initial (mk 2 s t (copyT s t dst)) w).cells k j) := by
  refine ⟨_, by rw [initial_eq hd w]; exact copy_run hd w _, halted_two _ _ _ _, rfl, ?_, ?_, ?_, ?_⟩
  · funext k; simp only [mkCfg, initial]; by_cases h : k = 0 ∨ k = dst <;> simp [h]
  · intro j; simp [mkCfg]
  · intro j; simp [mkCfg, Ne.symm hd]
  · intro k h0 hk j; simp [mkCfg, h0, hk]

end AtlasTMCopy

/-! ===== Solutions.Atlas_tm_gate ===== -/

/-! # Truncating a machine's output

`gateT T g` runs `T` but prints only while tape `g` holds a nonblank cell under
its head, advancing that head once per printed bit. Starting with `m` nonblank
cells, the gated machine prints exactly the first `m` bits of `T`'s output. -/

namespace AtlasTMGate
open Atlas500.B AtlasTMSeq

variable {q s t : ℕ}

def gateT (T : Tbl q s t) (g : Fin (t+1)) : Tbl q s t :=
  fun i reads coin => match T i reads coin with
    | .halt => .halt
    | .step n w m o =>
        match o with
        | none => .step n w m none
        | some b =>
            if reads g = 0 then .step n w m none
            else .step n w (fun k => if k = g then .right else m k) (some b)

/-- `m` nonblank cells at positions `0, …, m-1`. -/
def counter (s : ℕ) (m : ℕ) : ℤ → Fin (s+3) := fun j => if 0 ≤ j ∧ j < m then 1 else 0

theorem counter_lt {m : ℕ} {j : ℕ} (h : j < m) : counter s m (j : ℤ) ≠ 0 := by
  have hc : (0:ℤ) ≤ (j:ℤ) ∧ (j:ℤ) < (m:ℤ) := ⟨by positivity, by exact_mod_cast h⟩
  simp only [counter, if_pos hc]
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega)]

theorem counter_ge {m : ℕ} {j : ℕ} (h : m ≤ j) : counter s m (j : ℤ) = 0 := by
  simp only [counter]
  rw [if_neg (by push_cast; omega)]

/-- The first `m` bits printed so far, kept in reverse like `revOutput`. -/
def gated (L : Word) (m : ℕ) : Word := ((L.reverse).take m).reverse

theorem gated_length (L : Word) (m : ℕ) : (gated L m).length = min L.length m := by
  simp [gated, Nat.min_comm]

theorem gated_cons_lt {L : Word} {m : ℕ} (h : L.length < m) (b : Bool) :
    gated (b :: L) m = b :: gated L m := by
  have h1 : (b :: L).reverse = L.reverse ++ [b] := by simp
  have h2 : (L.reverse ++ [b]).length ≤ m := by simp; omega
  simp only [gated, h1, List.take_of_length_le h2, List.reverse_append, List.reverse_reverse,
    List.take_of_length_le (show L.reverse.length ≤ m by simp; omega)]
  simp

theorem gated_cons_ge {L : Word} {m : ℕ} (h : m ≤ L.length) (b : Bool) :
    gated (b :: L) m = gated L m := by
  have h1 : (b :: L).reverse = L.reverse ++ [b] := by simp
  simp only [gated, h1]
  rw [List.take_append_of_le_length (by simpa using h)]

/-- A literal counter is a gauge for `m`. -/
theorem counter_gauge {m : ℕ} (j : ℤ) : (counter s m j = 0 ↔ ¬ (0 ≤ j ∧ j < m)) := by
  simp only [counter]
  by_cases hj : 0 ≤ j ∧ j < (m : ℤ)
  · rw [if_pos hj]
    simp only [hj, not_true, iff_false]
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega)]
  · rw [if_neg hj]; simp [hj]

/-- A copy of the input is a gauge for `|w|`. -/
theorem inputCells_gauge (w : Word) (j : ℤ) :
    (inputCells s w j = 0 ↔ ¬ (0 ≤ j ∧ j < w.length)) := by
  constructor
  · intro hz hj
    exact inputCells_ne s w j hj.1 hj.2 hz
  · intro hj
    exact inputCells_blank s w j (by by_contra hc; exact hj ⟨by omega, by omega⟩)

/-! ## The gated machine, over a machine placed on a block of tapes

`gateT (remapT σ τ T₀) g` is the machine `T₀`, placed by `σ`, printing only its
first `m` bits. Because `remapT` writes back what it reads on every tape outside
the image of `σ`, the counter tape is never disturbed. -/

variable {t₂ : ℕ} {T₀ : Tbl q s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
  {τ : Fin (t+1) → Option (Fin (t₂+1))} {g : Fin (t+1)}

structure GateRel (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (g : Fin (t+1)) (m : ℕ) (T₀ : Tbl q s t₂) (c : Config (mk q s t₂ T₀))
    (C : Config (mk q s t (gateT (remapT σ τ T₀) g))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  headg : C.head g = (min c.revOutput.length m : ℕ)
  cellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))
  out : C.revOutput = gated c.revOutput m

theorem rd_gate (hτ : ∀ i, τ (σ i) = some i) {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k
  simp only [rd]
  rw [h.head k, h.cells k]

/-- The gated machine's action, in terms of `T₀`'s. -/
theorem table_gate (hτ : ∀ i, τ (σ i) = some i) {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C) :
    gateT (remapT σ τ T₀) g C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          match o with
          | none => .step n (fun k => match τ k with | some a => w a | none => rd C k)
                            (fun k => match τ k with | some a => mv a | none => .stay) none
          | some b =>
              if rd C g = 0 then
                .step n (fun k => match τ k with | some a => w a | none => rd C k)
                        (fun k => match τ k with | some a => mv a | none => .stay) none
              else
                .step n (fun k => match τ k with | some a => w a | none => rd C k)
                        (fun k => if k = g then .right
                                  else match τ k with | some a => mv a | none => .stay) (some b) := by
  have hr : remapT σ τ T₀ C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => mv a | none => .stay) o := by
    simp only [remapT, h.state, rd_gate hτ h]
    all_goals (cases T₀ c.q (rd c) false <;> rfl)
  simp only [gateT, hr]
  all_goals (cases T₀ c.q (rd c) false with
    | halt => rfl
    | step n w mv o => cases o <;> rfl)


theorem step_gate_none (hτ : ∀ i, τ (σ i) = some i) {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C)
    (hc : stepCfg c = none) : stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_gate hτ h]
  cases hT : T₀ c.q (rd c) false with
  | halt => rfl
  | step n w mv o => rw [hT] at hc; simp at hc

/-- The counter cell under the head is nonblank exactly while bits remain. -/
theorem rd_counter {m : ℕ} {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (gateT (remapT σ τ T₀) g))} (h : GateRel σ τ g m T₀ c C) :
    (rd C g = 0 ↔ m ≤ c.revOutput.length) := by
  rw [show rd C g = C.cells g (C.head g) from rfl, h.headg, h.cellsg]
  constructor
  · intro hz
    by_contra hlt
    exact hz ⟨by positivity, by push_cast; omega⟩
  · intro hge h1
    have := h1.2
    push_cast at this
    omega

theorem step_gate_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) {m : ℕ}
    {c d : Config (mk q s t₂ T₀)} {C : Config (mk q s t (gateT (remapT σ τ T₀) g))}
    (h : GateRel σ τ g m T₀ c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ GateRel σ τ g m T₀ d D ∧
      (∀ k, (∀ i, σ i ≠ k) → k ≠ g → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j) := by
  simp only [stepCfg] at hc
  cases hT : T₀ c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w mv o =>
  rw [hT] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  set w' : Fin (t+1) → Fin (s+3) := fun k => match τ k with | some a => w a | none => rd C k with hw'
  set mv' : Fin (t+1) → Move := fun k => match τ k with | some a => mv a | none => .stay with hmv'
  have hw'g : w' g = rd C g := by simp only [hw', hg]
  have hmv'g : mv' g = Move.stay := by simp only [hmv', hg]
  have hw'σ : ∀ i, w' (σ i) = w i := by intro i; simp only [hw', hτ i]
  have hmv'σ : ∀ i, mv' (σ i) = mv i := by intro i; simp only [hmv', hτ i]
  have hout : ∀ k, (∀ i, σ i ≠ k) → τ k = none := by
    intro k hk
    cases hk' : τ k with
    | none => rfl
    | some a => exact absurd (hτ' k a hk') (hk a)
  have hw'keep : ∀ k, (∀ i, σ i ≠ k) → w' k = rd C k := by
    intro k hk; simp only [hw', hout k hk]
  have hmv'keep : ∀ k, (∀ i, σ i ≠ k) → mv' k = Move.stay := by
    intro k hk; simp only [hmv', hout k hk]
  -- the cells of a step that writes back what it reads are unchanged
  have keep : ∀ (k : Fin (t+1)) (j : ℤ), w' k = rd C k →
      (if j = C.head k then w' k else C.cells k j) = C.cells k j := by
    intro k j hk
    by_cases hj : j = C.head k
    · rw [if_pos hj, hk, hj]; rfl
    · rw [if_neg hj]
  cases o with
  | none =>
    refine ⟨{ q := n
              head := fun k => match mv' k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then w' k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_gate hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only; simp only [hmv'g]; exact h.headg
    · intro j
      show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
      rw [keep g j hw'g]; exact h.cellsg j
    · intro k hk hkg
      exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩
  | some b =>
    have hdo : (Option.some b).toList ++ c.revOutput = b :: c.revOutput := rfl
    by_cases hlt : c.revOutput.length < m
    · have hne : ¬ (rd C g = 0) := fun hz => absurd ((rd_counter h).mp hz) (by omega)
      refine ⟨{ q := n
                head := fun k => match (if k = g then Move.right else mv' k) with
                  | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
                cells := fun k j => if j = C.head k then w' k else C.cells k j
                revOutput := b :: C.revOutput }, ?_, ?_, ?_⟩
      · simp only [stepCfg]; rw [table_gate hτ h, hT]; simp only [if_neg hne]; rfl
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have hig : σ i ≠ g := fun hc => by
          have h1 : τ g = some i := by rw [← hc]; exact hτ i
          rw [hg] at h1; simp at h1
        dsimp only
        simp only [if_neg hig, hmv'σ i, h.head i]
        all_goals (cases mv i <;> rfl)
      · intro i j
        have hig : σ i ≠ g := fun hc => by
          have h1 : τ g = some i := by rw [← hc]; exact hτ i
          rw [hg] at h1; simp at h1
        dsimp only
        simp only [if_neg hig, hmv'σ i, hw'σ i, h.head i, h.cells i]
        all_goals (by_cases hj : j = c.head i <;> simp [hj])
      · dsimp only
        simp only [h.headg, if_true, hdo]
        have hm : min (b :: c.revOutput).length m = min c.revOutput.length m + 1 := by
          simp only [List.length_cons]; omega
        rw [hm]
        push_cast
        ring
      · intro j
        show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
        rw [keep g j hw'g]; exact h.cellsg j
      · dsimp only; simp only [h.out, hdo]; exact (gated_cons_lt hlt b).symm
      · intro k hk hkg
        exact ⟨by dsimp only; rw [if_neg hkg, hmv'keep k hk],
          fun j => keep k j (hw'keep k hk)⟩
    · have hz : rd C g = 0 := (rd_counter h).mpr (by omega)
      refine ⟨{ q := n
                head := fun k => match mv' k with
                  | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
                cells := fun k j => if j = C.head k then w' k else C.cells k j
                revOutput := C.revOutput }, ?_, ?_, ?_⟩
      · simp only [stepCfg]; rw [table_gate hτ h, hT]; simp only [if_pos hz]; rfl
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
      · intro i j
        dsimp only
        simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
        all_goals (by_cases hj : j = c.head i <;> simp [hj])
      · dsimp only; simp only [hmv'g, h.headg, hdo]
        congr 1
        simp only [List.length_cons]
        omega
      · intro j
        show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
        rw [keep g j hw'g]; exact h.cellsg j
      · dsimp only; simp only [h.out, hdo]; exact (gated_cons_ge (by omega) b).symm
      · intro k hk hkg
        exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩

/-- Tapes outside the machine's block and outside the counter are untouched. -/
def GateFrozen (σ : Fin (t₂+1) → Fin (t+1)) (g : Fin (t+1)) {T : Tbl q s t}
    (C D : Config (mk q s t T)) : Prop :=
  ∀ k, (∀ i, σ i ≠ k) → k ≠ g → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j

theorem iter_gate (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) {m : ℕ} :
    ∀ (n : ℕ) (c d : Config (mk q s t₂ T₀)) (C : Config (mk q s t (gateT (remapT σ τ T₀) g))),
      GateRel σ τ g m T₀ c C → iterCfg n c = some d →
      ∃ D, iterCfg n C = some D ∧ GateRel σ τ g m T₀ d D ∧ GateFrozen σ g C D := by
  intro n
  induction n with
  | zero =>
    intro c d C h hc
    simp only [iterCfg, Option.some.injEq] at hc
    subst hc
    exact ⟨C, rfl, h, fun k _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    intro c d C h hc
    simp only [iterCfg] at hc
    cases hs : stepCfg c with
    | none => rw [hs] at hc; simp at hc
    | some c' =>
      rw [hs, Option.bind_some] at hc
      obtain ⟨C', hC', hrel', hfr'⟩ := step_gate_some hτ hτ' hg h hs
      obtain ⟨D, hD, hrelD, hfrD⟩ := ih c' d C' hrel' hc
      refine ⟨D, ?_, hrelD, fun k hk hkg => ?_⟩
      · simp only [iterCfg, hC', Option.bind_some]; exact hD
      · obtain ⟨h1, h2⟩ := hfrD k hk hkg
        obtain ⟨h3, h4⟩ := hfr' k hk hkg
        exact ⟨h1.trans h3, fun j => (h2 j).trans (h4 j)⟩

theorem gate_of_fresh {m : ℕ} (w : Word)
    (C : Config (mk q s t (gateT (remapT σ τ T₀) g)))
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) :
    GateRel σ τ g m T₀ (initial (mk q s t₂ T₀) w) C := by
  refine ⟨by rw [hq]; rfl, fun i => ?_, fun i j => ?_, ?_, hcellsg, ?_⟩
  · rw [hhead i]; rfl
  · by_cases hi : i = 0
    · subst hi
      rw [hin j, inputCells_eq (mk q s t₂ T₀) w j]
    · rw [hblank i hi j, initial_cells_zero _ w hi j]
  · rw [hheadg]; rfl
  · rw [hout]; simp [gated, initial]

/-- An `FP` machine placed on a block of tapes, printing only its first `m` bits. -/
theorem gated_foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))} {g : Fin (t+1)}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) (hg : τ g = none)
    (m : ℕ) (C : Config (mk M.states s t (gateT (remapT σ τ (liftSymT hs M.table)) g)))
    (w : Word) (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (gateT (remapT σ τ (liftSymT hs M.table)) g))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧
        D.revOutput.reverse = (fM w).take m ∧ GateFrozen σ g C D ∧
        D.head g = ((min (fM w).length m : ℕ) : ℤ) ∧
        (∀ j, (D.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  obtain ⟨D, hD, hrel, hfr⟩ := iter_gate hτ hτ' hg n _ DL C
    (gate_of_fresh w C hq hout hhead hin hblank hheadg hcellsg) hDL
  have hlen : DL.revOutput = (fM w).reverse := by
    rw [hmL.out, ← hoM, List.reverse_reverse]
  refine ⟨n, D, le_of_lt hlt, hD, ?_, ?_, hfr, ?_, hrel.cellsg⟩
  · exact step_gate_none hτ hrel (step_liftSym_none hmL hhalt)
  · rw [hrel.out, gated, List.reverse_reverse, hlen, List.reverse_reverse]
  · rw [hrel.headg, hlen, List.length_reverse]

end AtlasTMGate

/-! ===== Solutions.Atlas_tm_pad ===== -/

/-! # Padding an output to a fixed width

`padT` prints `false` once per remaining nonblank cell of the gauge tape `g`, so
a gated run followed by a pad stage prints exactly `m` bits. -/

namespace AtlasTMPad
open Atlas500.B AtlasTMSeq AtlasTMGate

variable {s t : ℕ}

def padT (s t : ℕ) (g : Fin (t+1)) : Tbl 0 s t := fun _ reads _ =>
  if reads g = 0 then .halt
  else .step 0 reads (fun k => if k = g then .right else .stay) (some false)

theorem pad_loop (g : Fin (t+1)) (m : ℕ) :
    ∀ (n p : ℕ), p + n = m → ∀ (C : Config (mk 0 s t (padT s t g))),
      C.head g = (p : ℤ) → (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 0 s t (padT s t g)), iterCfg n C = some D ∧ stepCfg D = none ∧
        D.head g = (m : ℤ) ∧ D.revOutput = List.replicate n false ++ C.revOutput ∧
        (∀ k, k ≠ g → D.head k = C.head k) ∧ (∀ k, k ≠ g → ∀ j, D.cells k j = C.cells k j) ∧
        (∀ j, D.cells g j = C.cells g j) := by
  intro n
  induction n with
  | zero =>
    intro p hp C hhead hgauge
    refine ⟨C, rfl, ?_, by rw [hhead, show p = m by omega], by simp, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ => rfl⟩
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      push_cast; omega
    simp only [stepCfg, padT, if_pos hz]
  | succ n ih =>
    intro p hp C hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      have := (hgauge (p : ℤ)).mp hz
      exact this ⟨by positivity, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = g then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := false :: C.revOutput } := by
      simp only [stepCfg, padT, if_neg hne]
      congr 1
      refine cfg_ext rfl ?_ rfl rfl
      funext k
      by_cases hk : k = g <;> simp [hk]
    set C' : Config (mk 0 s t (padT s t g)) :=
      { q := 0
        head := fun k => if k = g then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := false :: C.revOutput } with hC'
    have hkeep : ∀ k j, C'.cells k j = C.cells k j := by
      intro k j
      show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hm, hout, hh, hc, hcg⟩ := ih (p+1) (by omega) C'
      (by show (if g = g then C.head g + 1 else C.head g) = _; rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by rw [hkeep g j]; exact hgauge j)
    refine ⟨D, ?_, hhalt, hm, ?_, ?_, ?_, ?_⟩
    · simp only [iterCfg, hstep, Option.bind_some]; exact hD
    · rw [hout]
      show List.replicate n false ++ (false :: C.revOutput) = List.replicate (n+1) false ++ _
      rw [show (false :: C.revOutput) = [false] ++ C.revOutput from rfl, ← List.append_assoc,
        ← List.replicate_succ']
    · intro k hk
      rw [hh k hk]
      show (if k = g then C.head k + 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k hk j; rw [hc k hk j, hkeep k j]
    · intro j; rw [hcg j, hkeep g j]

end AtlasTMPad

/-! ===== Solutions.Atlas_tm_tally ===== -/

/-! # Measuring an output with a tape

`tallyT T g` runs `T` but prints nothing: each bit `T` would print instead writes
a nonblank cell on tape `g` and advances that head. After the run, tape `g` is a
gauge for the length of `T`'s output — so the *length* of any `FP` function's
output becomes available to a later stage, which `FP` itself cannot read.

`rewindT` then returns the gauge head to `0`. -/

namespace AtlasTMTally
open Atlas500.B AtlasTMSeq AtlasTMGate

variable {q s t t₂ : ℕ} {T₀ : Tbl q s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
  {τ : Fin (t+1) → Option (Fin (t₂+1))} {g : Fin (t+1)}

/-! ## Output grows by at most one bit per step -/

theorem step_output_le {M : TM} {c d : Config M} (h : stepCfg c = some d) :
    d.revOutput.length ≤ c.revOutput.length + 1 := by
  simp only [stepCfg] at h
  cases hT : M.table c.q (rd c) false with
  | halt => rw [hT] at h; simp at h
  | step n w mv o =>
    rw [hT] at h
    simp only [Option.some.injEq] at h
    subst h
    show (o.toList ++ c.revOutput).length ≤ _
    cases o <;> simp

theorem iter_output_le {M : TM} : ∀ (n : ℕ) (c d : Config M), iterCfg n c = some d →
    d.revOutput.length ≤ c.revOutput.length + n := by
  intro n
  induction n with
  | zero =>
    intro c d h
    simp only [iterCfg, Option.some.injEq] at h
    subst h
    omega
  | succ n ih =>
    intro c d h
    simp only [iterCfg] at h
    cases hs : stepCfg c with
    | none => rw [hs] at h; simp at h
    | some c' =>
      rw [hs, Option.bind_some] at h
      have h1 := ih c' d h
      have h2 := step_output_le hs
      omega

def tallyT (T : Tbl q s t) (g : Fin (t+1)) : Tbl q s t :=
  fun i reads coin => match T i reads coin with
    | .halt => .halt
    | .step n w mv o =>
        match o with
        | none => .step n w mv none
        | some _ => .step n (fun k => if k = g then 1 else w k)
                            (fun k => if k = g then .right else mv k) none

structure TallyRel (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (g : Fin (t+1)) (T₀ : Tbl q s t₂) (c : Config (mk q s t₂ T₀))
    (C : Config (mk q s t (tallyT (remapT σ τ T₀) g))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  headg : C.head g = (c.revOutput.length : ℤ)
  cellsg : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < c.revOutput.length))
  out : C.revOutput = []

theorem rd_tally (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))} (h : TallyRel σ τ g T₀ c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k
  simp only [rd]
  rw [h.head k, h.cells k]

theorem table_tally (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))} (h : TallyRel σ τ g T₀ c C) :
    tallyT (remapT σ τ T₀) g C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          match o with
          | none => .step n (fun k => match τ k with | some a => w a | none => rd C k)
                            (fun k => match τ k with | some a => mv a | none => .stay) none
          | some _ =>
              .step n (fun k => if k = g then 1
                                else match τ k with | some a => w a | none => rd C k)
                      (fun k => if k = g then .right
                                else match τ k with | some a => mv a | none => .stay) none := by
  have hr : remapT σ τ T₀ C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => mv a | none => .stay) o := by
    simp only [remapT, h.state, rd_tally hτ h]
    all_goals (cases T₀ c.q (rd c) false <;> rfl)
  simp only [tallyT, hr]
  all_goals (cases T₀ c.q (rd c) false with
    | halt => rfl
    | step n w mv o => cases o <;> rfl)

theorem step_tally_none (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))} (h : TallyRel σ τ g T₀ c C)
    (hc : stepCfg c = none) : stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_tally hτ h]
  cases hT : T₀ c.q (rd c) false with
  | halt => rfl
  | step n w mv o => rw [hT] at hc; simp at hc

theorem step_tally_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) {c d : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (tallyT (remapT σ τ T₀) g))}
    (h : TallyRel σ τ g T₀ c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ TallyRel σ τ g T₀ d D ∧
      (∀ k, (∀ i, σ i ≠ k) → k ≠ g → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j) := by
  simp only [stepCfg] at hc
  cases hT : T₀ c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w mv o =>
  rw [hT] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  set w' : Fin (t+1) → Fin (s+3) := fun k => match τ k with | some a => w a | none => rd C k with hw'
  set mv' : Fin (t+1) → Move := fun k => match τ k with | some a => mv a | none => .stay with hmv'
  have hw'g : w' g = rd C g := by simp only [hw', hg]
  have hmv'g : mv' g = Move.stay := by simp only [hmv', hg]
  have hw'σ : ∀ i, w' (σ i) = w i := by intro i; simp only [hw', hτ i]
  have hmv'σ : ∀ i, mv' (σ i) = mv i := by intro i; simp only [hmv', hτ i]
  have hσg : ∀ i, σ i ≠ g := by
    intro i hc
    have h1 : τ g = some i := by rw [← hc]; exact hτ i
    rw [hg] at h1; simp at h1
  have hout : ∀ k, (∀ i, σ i ≠ k) → τ k = none := by
    intro k hk
    cases hk' : τ k with
    | none => rfl
    | some a => exact absurd (hτ' k a hk') (hk a)
  have hw'keep : ∀ k, (∀ i, σ i ≠ k) → w' k = rd C k := by
    intro k hk; simp only [hw', hout k hk]
  have hmv'keep : ∀ k, (∀ i, σ i ≠ k) → mv' k = Move.stay := by
    intro k hk; simp only [hmv', hout k hk]
  have keep : ∀ (k : Fin (t+1)) (j : ℤ), w' k = rd C k →
      (if j = C.head k then w' k else C.cells k j) = C.cells k j := by
    intro k j hk
    by_cases hj : j = C.head k
    · rw [if_pos hj, hk, hj]; rfl
    · rw [if_neg hj]
  have hone : (1 : Fin (s+3)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega)]
  cases o with
  | none =>
    refine ⟨{ q := n
              head := fun k => match mv' k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then w' k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_tally hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only; simp only [hmv'g]; exact h.headg
    · intro j
      show ((if j = C.head g then w' g else C.cells g j) = 0 ↔ _)
      rw [keep g j hw'g]; exact h.cellsg j
    · intro k hk hkg
      exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩
  | some b =>
    have hdo : (Option.some b).toList ++ c.revOutput = b :: c.revOutput := rfl
    refine ⟨{ q := n
              head := fun k => match (if k = g then Move.right else mv' k) with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then (if k = g then 1 else w' k)
                                  else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_tally hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i
      dsimp only
      simp only [if_neg (hσg i), hmv'σ i, h.head i]
      all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [if_neg (hσg i), hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only
      simp only [h.headg, if_true, hdo]
      simp only [List.length_cons]
      push_cast
      ring
    · intro j
      show ((if j = C.head g then (if g = g then 1 else w' g) else C.cells g j) = 0 ↔ _)
      rw [if_pos rfl, hdo, h.headg]
      by_cases hj : j = (c.revOutput.length : ℤ)
      · rw [if_pos hj, hj]
        simp only [hone, false_iff, not_not, List.length_cons]
        exact ⟨by positivity, by push_cast; omega⟩
      · rw [if_neg hj, h.cellsg j]
        simp only [List.length_cons]
        constructor
        · intro h1 h2
          refine h1 ⟨h2.1, ?_⟩
          push_cast at h2 ⊢
          rcases lt_or_eq_of_le (show j ≤ (c.revOutput.length : ℤ) by omega) with h3 | h3
          · exact h3
          · exact absurd h3 hj
        · intro h1 h2
          refine h1 ⟨h2.1, ?_⟩
          push_cast at h2 ⊢
          omega
    · intro k hk hkg
      exact ⟨by dsimp only; rw [if_neg hkg, hmv'keep k hk],
        fun j => by
          show (if j = C.head k then (if k = g then 1 else w' k) else C.cells k j) = C.cells k j
          rw [if_neg hkg]
          exact keep k j (hw'keep k hk)⟩

theorem iter_tally (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hg : τ g = none) :
    ∀ (n : ℕ) (c d : Config (mk q s t₂ T₀)) (C : Config (mk q s t (tallyT (remapT σ τ T₀) g))),
      TallyRel σ τ g T₀ c C → iterCfg n c = some d →
      ∃ D, iterCfg n C = some D ∧ TallyRel σ τ g T₀ d D ∧ GateFrozen σ g C D := by
  intro n
  induction n with
  | zero =>
    intro c d C h hc
    simp only [iterCfg, Option.some.injEq] at hc
    subst hc
    exact ⟨C, rfl, h, fun k _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    intro c d C h hc
    simp only [iterCfg] at hc
    cases hs : stepCfg c with
    | none => rw [hs] at hc; simp at hc
    | some c' =>
      rw [hs, Option.bind_some] at hc
      obtain ⟨C', hC', hrel', hfr'⟩ := step_tally_some hτ hτ' hg h hs
      obtain ⟨D, hD, hrelD, hfrD⟩ := ih c' d C' hrel' hc
      refine ⟨D, ?_, hrelD, fun k hk hkg => ?_⟩
      · simp only [iterCfg, hC', Option.bind_some]; exact hD
      · obtain ⟨h1, h2⟩ := hfrD k hk hkg
        obtain ⟨h3, h4⟩ := hfr' k hk hkg
        exact ⟨h1.trans h3, fun j => (h2 j).trans (h4 j)⟩

theorem tally_of_fresh (w : Word) (C : Config (mk q s t (tallyT (remapT σ τ T₀) g)))
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, C.cells g j = 0) :
    TallyRel σ τ g T₀ (initial (mk q s t₂ T₀) w) C := by
  refine ⟨by rw [hq]; rfl, fun i => ?_, fun i j => ?_, ?_, fun j => ?_, hout⟩
  · rw [hhead i]; rfl
  · by_cases hi : i = 0
    · subst hi
      rw [hin j, inputCells_eq (mk q s t₂ T₀) w j]
    · rw [hblank i hi j, initial_cells_zero _ w hi j]
  · rw [hheadg]; simp [initial]
  · rw [hcellsg j]
    simp only [true_iff]
    intro hc
    have h2 := hc.2
    simp only [initial, List.length_nil, Nat.cast_zero] at h2
    omega

/-- An `FP` machine placed on a block of tapes, measuring its output on tape `g`
instead of printing it. -/
theorem tally_foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))} {g : Fin (t+1)}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) (hg : τ g = none)
    (C : Config (mk M.states s t (tallyT (remapT σ τ (liftSymT hs M.table)) g)))
    (w : Word) (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadg : C.head g = 0) (hcellsg : ∀ j, C.cells g j = 0) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (tallyT (remapT σ τ (liftSymT hs M.table)) g))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧ D.revOutput = [] ∧
        D.head g = ((fM w).length : ℤ) ∧
        (∀ j, (D.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < (fM w).length))) ∧ GateFrozen σ g C D ∧
        (fM w).length ≤ n := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  obtain ⟨D, hD, hrel, hfr⟩ := iter_tally hτ hτ' hg n _ DL C
    (tally_of_fresh w C hq hout hhead hin hblank hheadg hcellsg) hDL
  have hlen : DL.revOutput.length = (fM w).length := by
    rw [hmL.out, ← hoM, List.length_reverse]
  have hbound : (fM w).length ≤ n := by
    have := iter_output_le n (initial M w) dM hiter
    rw [← hoM, List.length_reverse]
    simpa [initial] using this
  exact ⟨n, D, le_of_lt hlt, hD, step_tally_none hτ hrel (step_liftSym_none hmL hhalt),
    hrel.out, by rw [hrel.headg, hlen], by rw [← hlen]; exact hrel.cellsg, hfr, hbound⟩

/-! ## Rewinding the gauge head

After a tally the gauge head sits at the right end of the gauge. `rewindT` walks
it back: one step left, then left while the cell is nonblank, then one step right
onto position `0`. -/

def rewindT (s t : ℕ) (g : Fin (t+1)) : Tbl 2 s t := fun i reads _ =>
  match i with
  | 0 => .step 1 reads (fun k => if k = g then .left else .stay) none
  | 1 => if reads g = 0 then .step 2 reads (fun k => if k = g then .right else .stay) none
         else .step 1 reads (fun k => if k = g then .left else .stay) none
  | 2 => .halt

variable {s t : ℕ}

/-- Walking left: from position `q-1`, with the gauge nonblank on `[0, m)` and
`q ≤ m`, state `1` reaches state `2` with the head at `0` in `q+1` steps. -/
theorem rewind_back (g : Fin (t+1)) (m : ℕ) :
    ∀ (p : ℕ), p ≤ m → ∀ (C : Config (mk 2 s t (rewindT s t g))),
      C.q = 1 → C.head g = (p : ℤ) - 1 →
      (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 2 s t (rewindT s t g)), iterCfg (p+1) C = some D ∧ stepCfg D = none ∧
        D.head g = 0 ∧ D.revOutput = C.revOutput ∧
        (∀ k, k ≠ g → D.head k = C.head k) ∧ (∀ k j, D.cells k j = C.cells k j) := by
  intro p
  induction p with
  | zero =>
    intro _ C hq hhead hgauge
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      all_goals (intro hc; have h1 := hc.1; push_cast at h1; try omega)
    refine ⟨{ q := 2
              head := fun k => if k = g then C.head k + 1 else C.head k
              cells := fun k j => if j = C.head k then rd C k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simp only [iterCfg, stepCfg, hq, rewindT, if_pos hz, Option.bind_some]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g <;> simp [hk]
    · simp only [stepCfg, rewindT]
      rfl
    · show (if g = g then C.head g + 1 else C.head g) = 0
      rw [if_pos rfl, hhead]
      push_cast
      try ring
    · intro k hk
      show (if k = g then C.head k + 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
  | succ p ih =>
    intro hpm C hq hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      have h1 := (hgauge _).mp hz
      exact h1 ⟨by push_cast; omega, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 1
          head := fun k => if k = g then C.head k - 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := C.revOutput } := by
      simp only [stepCfg, hq]
      simp only [rewindT, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g <;> simp [hk]
    have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
        (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
      intro k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hh0, hout, hh, hc⟩ := ih (by omega)
      { q := 1
        head := fun k => if k = g then C.head k - 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } rfl
      (by show (if g = g then C.head g - 1 else C.head g) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
        rw [hkeep g j]; exact hgauge j)
    refine ⟨D, ?_, hhalt, hh0, hout, ?_, ?_⟩
    · simp only [iterCfg, hstep, Option.bind_some]; exact hD
    · intro k hk
      rw [hh k hk]
      show (if k = g then C.head k - 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      rw [hc k j]
      show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
      rw [hkeep k j]

/-- The whole rewind: from state `0` with the head at the right end of the gauge,
`p+2` steps put it back on position `0`. -/
theorem rewind_run (g : Fin (t+1)) (m p : ℕ) (hp : p ≤ m) (C : Config (mk 2 s t (rewindT s t g)))
    (hq : C.q = 0) (hhead : C.head g = (p : ℤ))
    (hgauge : ∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) :
    ∃ D : Config (mk 2 s t (rewindT s t g)), iterCfg (p+2) C = some D ∧ stepCfg D = none ∧
      D.head g = 0 ∧ D.revOutput = C.revOutput ∧
      (∀ k, k ≠ g → D.head k = C.head k) ∧ (∀ k j, D.cells k j = C.cells k j) := by
  have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
      (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
    intro k j
    by_cases hj : j = C.head k
    · rw [if_pos hj, hj]; rfl
    · rw [if_neg hj]
  have hstep : stepCfg C = some
      { q := 1
        head := fun k => if k = g then C.head k - 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } := by
    simp only [stepCfg, hq, rewindT]
    refine congrArg some (cfg_ext rfl ?_ rfl rfl)
    funext k
    by_cases hk : k = g <;> simp [hk]
  obtain ⟨D, hD, hhalt, hh0, hout, hh, hc⟩ := rewind_back g m p hp
    { q := 1
      head := fun k => if k = g then C.head k - 1 else C.head k
      cells := fun k j => if j = C.head k then rd C k else C.cells k j
      revOutput := C.revOutput } rfl
    (by show (if g = g then C.head g - 1 else C.head g) = _
        rw [if_pos rfl, hhead])
    (fun j => by
      show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
      rw [hkeep g j]; exact hgauge j)
  refine ⟨D, ?_, hhalt, hh0, hout, ?_, ?_⟩
  · have : p + 2 = 1 + (p+1) := by omega
    rw [this]
    refine iterCfg_add 1 (p+1) C _ D ?_ hD
    simp only [iterCfg, hstep, Option.bind_some]
  · intro k hk
    rw [hh k hk]
    show (if k = g then C.head k - 1 else C.head k) = C.head k
    rw [if_neg hk]
  · intro k j
    rw [hc k j]
    show (if j = C.head k then rd C k else C.cells k j) = C.cells k j
    rw [hkeep k j]

end AtlasTMTally

/-! ===== Solutions.Atlas_tm_record ===== -/

/-! # Recording an output on a tape

`recordT T r` runs `T` but prints nothing: each bit `T` would print is written on
tape `r` as the symbol `sym s b`, and that head advances. After the run, tape `r`
holds `T`'s whole output in exactly the format `initial` gives an input — so
another machine can be started on it.

This is what makes `FP` closed under composition. -/

namespace AtlasTMRecord
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally

variable {q s t t₂ : ℕ} {T₀ : Tbl q s t₂} {σ : Fin (t₂+1) → Fin (t+1)}
  {τ : Fin (t+1) → Option (Fin (t₂+1))} {r : Fin (t+1)}

def recordT (T : Tbl q s t) (r : Fin (t+1)) : Tbl q s t :=
  fun i reads coin => match T i reads coin with
    | .halt => .halt
    | .step n w mv o =>
        match o with
        | none => .step n w mv none
        | some b => .step n (fun k => if k = r then sym s b else w k)
                            (fun k => if k = r then .right else mv k) none

/-- One more bit at the end of a word changes one cell of its tape image. -/
theorem inputCells_snoc (L : Word) (b : Bool) (j : ℤ) :
    inputCells s (L ++ [b]) j = if j = (L.length : ℤ) then sym s b else inputCells s L j := by
  by_cases h0 : j ≥ 0
  · simp only [inputCells, if_pos h0]
    by_cases hj : j = (L.length : ℤ)
    · rw [if_pos hj, hj]
      simp only [Int.toNat_natCast]
      rw [List.getElem?_append_right (by omega)]
      simp
    · rw [if_neg hj]
      by_cases hlt : j.toNat < L.length
      · rw [List.getElem?_append_left hlt]
      · have h1 : (L ++ [b])[j.toNat]? = none := by
          refine List.getElem?_eq_none ?_
          simp only [List.length_append, List.length_singleton]
          omega
        have h2 : L[j.toNat]? = none := List.getElem?_eq_none (by omega)
        rw [h1, h2]
  · have hj : j ≠ (L.length : ℤ) := by omega
    simp only [inputCells, if_neg h0, if_neg hj]

structure RecordRel (σ : Fin (t₂+1) → Fin (t+1)) (τ : Fin (t+1) → Option (Fin (t₂+1)))
    (r : Fin (t+1)) (T₀ : Tbl q s t₂) (c : Config (mk q s t₂ T₀))
    (C : Config (mk q s t (recordT (remapT σ τ T₀) r))) : Prop where
  state : C.q = c.q
  head : ∀ i, C.head (σ i) = c.head i
  cells : ∀ i j, C.cells (σ i) j = c.cells i j
  headr : C.head r = (c.revOutput.length : ℤ)
  cellsr : ∀ j, C.cells r j = inputCells s c.revOutput.reverse j
  out : C.revOutput = []

theorem rd_record (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))} (h : RecordRel σ τ r T₀ c C) :
    (fun k => rd C (σ k)) = rd c := by
  funext k
  simp only [rd]
  rw [h.head k, h.cells k]

theorem table_record (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))} (h : RecordRel σ τ r T₀ c C) :
    recordT (remapT σ τ T₀) r C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          match o with
          | none => .step n (fun k => match τ k with | some a => w a | none => rd C k)
                            (fun k => match τ k with | some a => mv a | none => .stay) none
          | some b =>
              .step n (fun k => if k = r then sym s b
                                else match τ k with | some a => w a | none => rd C k)
                      (fun k => if k = r then .right
                                else match τ k with | some a => mv a | none => .stay) none := by
  have hr : remapT σ τ T₀ C.q (rd C) false =
      match T₀ c.q (rd c) false with
      | .halt => .halt
      | .step n w mv o =>
          .step n (fun k => match τ k with | some a => w a | none => rd C k)
                  (fun k => match τ k with | some a => mv a | none => .stay) o := by
    simp only [remapT, h.state, rd_record hτ h]
    all_goals (cases T₀ c.q (rd c) false <;> rfl)
  simp only [recordT, hr]
  all_goals (cases T₀ c.q (rd c) false with
    | halt => rfl
    | step n w mv o => cases o <;> rfl)

theorem step_record_none (hτ : ∀ i, τ (σ i) = some i) {c : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))} (h : RecordRel σ τ r T₀ c C)
    (hc : stepCfg c = none) : stepCfg C = none := by
  simp only [stepCfg] at hc ⊢
  rw [table_record hτ h]
  cases hT : T₀ c.q (rd c) false with
  | halt => rfl
  | step n w mv o => rw [hT] at hc; simp at hc

theorem step_record_some (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hr : τ r = none) {c d : Config (mk q s t₂ T₀)}
    {C : Config (mk q s t (recordT (remapT σ τ T₀) r))}
    (h : RecordRel σ τ r T₀ c C) (hc : stepCfg c = some d) :
    ∃ D, stepCfg C = some D ∧ RecordRel σ τ r T₀ d D ∧
      (∀ k, (∀ i, σ i ≠ k) → k ≠ r → D.head k = C.head k ∧ ∀ j, D.cells k j = C.cells k j) := by
  simp only [stepCfg] at hc
  cases hT : T₀ c.q (rd c) false with
  | halt => rw [hT] at hc; simp at hc
  | step n w mv o =>
  rw [hT] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  set w' : Fin (t+1) → Fin (s+3) := fun k => match τ k with | some a => w a | none => rd C k with hw'
  set mv' : Fin (t+1) → Move := fun k => match τ k with | some a => mv a | none => .stay with hmv'
  have hw'r : w' r = rd C r := by simp only [hw', hr]
  have hmv'r : mv' r = Move.stay := by simp only [hmv', hr]
  have hw'σ : ∀ i, w' (σ i) = w i := by intro i; simp only [hw', hτ i]
  have hmv'σ : ∀ i, mv' (σ i) = mv i := by intro i; simp only [hmv', hτ i]
  have hσr : ∀ i, σ i ≠ r := by
    intro i hc
    have h1 : τ r = some i := by rw [← hc]; exact hτ i
    rw [hr] at h1; simp at h1
  have hout : ∀ k, (∀ i, σ i ≠ k) → τ k = none := by
    intro k hk
    cases hk' : τ k with
    | none => rfl
    | some a => exact absurd (hτ' k a hk') (hk a)
  have hw'keep : ∀ k, (∀ i, σ i ≠ k) → w' k = rd C k := by
    intro k hk; simp only [hw', hout k hk]
  have hmv'keep : ∀ k, (∀ i, σ i ≠ k) → mv' k = Move.stay := by
    intro k hk; simp only [hmv', hout k hk]
  have keep : ∀ (k : Fin (t+1)) (j : ℤ), w' k = rd C k →
      (if j = C.head k then w' k else C.cells k j) = C.cells k j := by
    intro k j hk
    by_cases hj : j = C.head k
    · rw [if_pos hj, hk, hj]; rfl
    · rw [if_neg hj]
  cases o with
  | none =>
    refine ⟨{ q := n
              head := fun k => match mv' k with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then w' k else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_record hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i; dsimp only; simp only [hmv'σ i, h.head i]; all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only; simp only [hmv'r]; exact h.headr
    · intro j
      show (if j = C.head r then w' r else C.cells r j) = _
      rw [keep r j hw'r]; exact h.cellsr j
    · intro k hk hkr
      exact ⟨by dsimp only; rw [hmv'keep k hk], fun j => keep k j (hw'keep k hk)⟩
  | some b =>
    have hdo : (Option.some b).toList ++ c.revOutput = b :: c.revOutput := rfl
    refine ⟨{ q := n
              head := fun k => match (if k = r then Move.right else mv' k) with
                | .left => C.head k - 1 | .stay => C.head k | .right => C.head k + 1
              cells := fun k j => if j = C.head k then (if k = r then sym s b else w' k)
                                  else C.cells k j
              revOutput := C.revOutput }, ?_, ?_, ?_⟩
    · simp only [stepCfg]; rw [table_record hτ h, hT]; rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, h.out⟩
    · intro i
      dsimp only
      simp only [if_neg (hσr i), hmv'σ i, h.head i]
      all_goals (cases mv i <;> rfl)
    · intro i j
      dsimp only
      simp only [if_neg (hσr i), hmv'σ i, hw'σ i, h.head i, h.cells i]
      all_goals (by_cases hj : j = c.head i <;> simp [hj])
    · dsimp only
      simp only [h.headr, if_true, hdo]
      simp only [List.length_cons]
      push_cast
      ring
    · intro j
      show (if j = C.head r then (if r = r then sym s b else w' r) else C.cells r j) = _
      rw [if_pos rfl, h.headr, hdo]
      have hrev : (b :: c.revOutput).reverse = c.revOutput.reverse ++ [b] := by simp
      rw [hrev, inputCells_snoc, List.length_reverse]
      by_cases hj : j = (c.revOutput.length : ℤ)
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj]
        exact h.cellsr j
    · intro k hk hkr
      exact ⟨by dsimp only; rw [if_neg hkr, hmv'keep k hk],
        fun j => by
          show (if j = C.head k then (if k = r then sym s b else w' k) else C.cells k j)
            = C.cells k j
          rw [if_neg hkr]
          exact keep k j (hw'keep k hk)⟩

theorem iter_record (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k)
    (hr : τ r = none) :
    ∀ (n : ℕ) (c d : Config (mk q s t₂ T₀)) (C : Config (mk q s t (recordT (remapT σ τ T₀) r))),
      RecordRel σ τ r T₀ c C → iterCfg n c = some d →
      ∃ D, iterCfg n C = some D ∧ RecordRel σ τ r T₀ d D ∧ GateFrozen σ r C D := by
  intro n
  induction n with
  | zero =>
    intro c d C h hc
    simp only [iterCfg, Option.some.injEq] at hc
    subst hc
    exact ⟨C, rfl, h, fun k _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    intro c d C h hc
    simp only [iterCfg] at hc
    cases hs : stepCfg c with
    | none => rw [hs] at hc; simp at hc
    | some c' =>
      rw [hs, Option.bind_some] at hc
      obtain ⟨C', hC', hrel', hfr'⟩ := step_record_some hτ hτ' hr h hs
      obtain ⟨D, hD, hrelD, hfrD⟩ := ih c' d C' hrel' hc
      refine ⟨D, ?_, hrelD, fun k hk hkr => ?_⟩
      · simp only [iterCfg, hC', Option.bind_some]; exact hD
      · obtain ⟨h1, h2⟩ := hfrD k hk hkr
        obtain ⟨h3, h4⟩ := hfr' k hk hkr
        exact ⟨h1.trans h3, fun j => (h2 j).trans (h4 j)⟩

theorem record_of_fresh (w : Word) (C : Config (mk q s t (recordT (remapT σ τ T₀) r)))
    (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadr : C.head r = 0) (hcellsr : ∀ j, C.cells r j = 0) :
    RecordRel σ τ r T₀ (initial (mk q s t₂ T₀) w) C := by
  refine ⟨by rw [hq]; rfl, fun i => ?_, fun i j => ?_, ?_, fun j => ?_, hout⟩
  · rw [hhead i]; rfl
  · by_cases hi : i = 0
    · subst hi
      rw [hin j, inputCells_eq (mk q s t₂ T₀) w j]
    · rw [hblank i hi j, initial_cells_zero _ w hi j]
  · rw [hheadr]; simp [initial]
  · rw [hcellsr j]
    simp only [initial, List.reverse_nil, inputCells]
    by_cases h0 : j ≥ 0
    · rw [if_pos h0]
      simp
    · rw [if_neg h0]

/-- An `FP` machine placed on a block of tapes, writing its output on tape `r` in
the format a machine's input tape has. -/
theorem record_foreign_run {M : TM} {B k : ℕ} {fM : Word → Word}
    (hM : ∀ w, det M w (polyBound B k w.length) = some (fM w))
    {s t : ℕ} (hs : M.symbols ≤ s) {σ : Fin (M.tapes+1) → Fin (t+1)}
    {τ : Fin (t+1) → Option (Fin (M.tapes+1))} {r : Fin (t+1)}
    (hτ : ∀ i, τ (σ i) = some i) (hτ' : ∀ k a, τ k = some a → σ a = k) (hr : τ r = none)
    (C : Config (mk M.states s t (recordT (remapT σ τ (liftSymT hs M.table)) r)))
    (w : Word) (hq : C.q = 0) (hout : C.revOutput = []) (hhead : ∀ i, C.head (σ i) = 0)
    (hin : ∀ j, C.cells (σ 0) j = inputCells s w j)
    (hblank : ∀ i, i ≠ 0 → ∀ j, C.cells (σ i) j = 0)
    (hheadr : C.head r = 0) (hcellsr : ∀ j, C.cells r j = 0) :
    ∃ (n : ℕ) (D : Config (mk M.states s t (recordT (remapT σ τ (liftSymT hs M.table)) r))),
      n ≤ polyBound B k w.length ∧ iterCfg n C = some D ∧ halted D ∧ D.revOutput = [] ∧
        D.head r = ((fM w).length : ℤ) ∧ (∀ j, D.cells r j = inputCells s (fM w) j) ∧
        GateFrozen σ r C D ∧ (fM w).length ≤ n := by
  have hsim : sim M (polyBound B k w.length) zeros (initial M w) = some (fM w) := hM w
  obtain ⟨n, dM, hiter, hhalt, hoM, hlt⟩ := reach_halt M _ _ _ hsim
  obtain ⟨DL, hDL, hmL⟩ := iter_liftSym (h := hs) n (initial M w) dM
    (initial (mk M.states s M.tapes (liftSymT hs M.table)) w) (symMirrors_initial hs M.table w)
    hiter
  obtain ⟨D, hD, hrel, hfr⟩ := iter_record hτ hτ' hr n _ DL C
    (record_of_fresh w C hq hout hhead hin hblank hheadr hcellsr) hDL
  have hrev : DL.revOutput.reverse = fM w := by rw [hmL.out, hoM]
  have hbound : (fM w).length ≤ n := by
    have h1 := iter_output_le n (initial M w) dM hiter
    rw [← hoM, List.length_reverse]
    simpa [initial] using h1
  refine ⟨n, D, le_of_lt hlt, hD, step_record_none hτ hrel (step_liftSym_none hmL hhalt),
    hrel.out, ?_, fun j => ?_, hfr, hbound⟩
  · rw [hrel.headr, ← hrev, List.length_reverse]
  · rw [hrel.cellsr j, hrev]

end AtlasTMRecord

/-! ===== Solutions.Atlas_tm_emit ===== -/

/-! # Printing without reading: constants, and one bit per gauge cell -/

namespace AtlasTMEmit
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally

variable {s t : ℕ}

/-! ## A constant word -/

def constT (v : Word) (s t : ℕ) : Tbl v.length s t := fun i reads _ =>
  if h : i.val < v.length then .step ⟨i.val+1, by omega⟩ reads (fun _ => .stay) (some v[i.val])
  else .halt

theorem const_loop (v : Word) :
    ∀ (d p : ℕ), p + d = v.length → ∀ (C : Config (mk v.length s t (constT v s t))),
      C.q.val = p → C.revOutput = (v.take p).reverse →
      ∃ D : Config (mk v.length s t (constT v s t)), iterCfg d C = some D ∧ stepCfg D = none ∧
        D.revOutput = v.reverse := by
  intro d
  induction d with
  | zero =>
    intro p hp C hq hout
    refine ⟨C, rfl, ?_, ?_⟩
    · simp only [stepCfg, constT]
      rw [dif_neg (show ¬ C.q.val < v.length by omega)]
    · rw [hout, show p = v.length by omega, List.take_length]
  | succ d ih =>
    intro p hp C hq hout
    have hlt : C.q.val < v.length := by omega
    have hstep : stepCfg C = some
        { q := ⟨C.q.val+1, by show C.q.val + 1 < v.length + 1; omega⟩
          head := C.head
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := v[C.q.val] :: C.revOutput } := by
      simp only [stepCfg, constT]
      rw [dif_pos hlt]
      refine congrArg some (cfg_ext rfl rfl rfl rfl)
    obtain ⟨D, hD, hhalt, hvout⟩ := ih (p+1) (by omega)
      { q := ⟨C.q.val+1, by show C.q.val + 1 < v.length + 1; omega⟩
        head := C.head
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := v[C.q.val] :: C.revOutput } (by show C.q.val + 1 = p + 1; rw [hq])
      (by
        show v[C.q.val] :: C.revOutput = (v.take (p+1)).reverse
        rw [hout, List.take_add_one, List.reverse_append]
        simp only [List.getElem?_eq_getElem (show p < v.length by omega)]
        simp [hq])
    exact ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, hvout⟩

theorem fp_const (v : Word) : FP (fun _ => v) := by
  refine ⟨mk v.length 0 0 (constT v 0 0), v.length + 1, 0, fun w => ?_⟩
  obtain ⟨D, hD, hhalt, hout⟩ := const_loop (s := 0) (t := 0) v v.length 0 (by omega)
    (initial (mk v.length 0 0 (constT v 0 0)) w) (by simp [initial]) (by simp [initial])
  have hsim := sim_of_iter (mk v.length 0 0 (constT v 0 0)) v.length _ D hD 1 _ (sim_halt hhalt 0)
  rw [hout, List.reverse_reverse] at hsim
  have hfuel : v.length + 1 ≤ polyBound (v.length+1) 0 w.length := by
    simp [polyBound]
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hsim extra

/-! ## One bit per remaining gauge cell -/

def emitT (s t : ℕ) (g : Fin (t+1)) (b : Bool) : Tbl 0 s t := fun _ reads _ =>
  if reads g = 0 then .halt
  else .step 0 reads (fun k => if k = g then .right else .stay) (some b)

theorem emit_loop (g : Fin (t+1)) (b : Bool) (m : ℕ) :
    ∀ (n p : ℕ), p + n = m → ∀ (C : Config (mk 0 s t (emitT s t g b))),
      C.head g = (p : ℤ) → (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 0 s t (emitT s t g b)), iterCfg n C = some D ∧ stepCfg D = none ∧
        D.revOutput = List.replicate n b ++ C.revOutput := by
  intro n
  induction n with
  | zero =>
    intro p hp C hhead hgauge
    refine ⟨C, rfl, ?_, by simp⟩
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      all_goals (intro hc; have h1 := hc.2; push_cast at h1; omega)
    simp only [stepCfg, emitT, if_pos hz]
  | succ n ih =>
    intro p hp C hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      exact (hgauge (p : ℤ)).mp hz ⟨by positivity, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = g then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := b :: C.revOutput } := by
      simp only [stepCfg, emitT, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g <;> simp [hk]
    have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
        (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
      intro k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hout⟩ := ih (p+1) (by omega)
      { q := 0
        head := fun k => if k = g then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := b :: C.revOutput }
      (by show (if g = g then C.head g + 1 else C.head g) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
        rw [hkeep g j]; exact hgauge j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_⟩
    rw [hout]
    show List.replicate n b ++ ((Option.some b).toList ++ C.revOutput)
      = List.replicate (n+1) b ++ _
    rw [show (Option.some b).toList = [b] from rfl, ← List.append_assoc,
      ← List.replicate_succ']

end AtlasTMEmit

/-! ===== Solutions.Atlas_tm_mul ===== -/

/-! # A loop: one pass over a gauge for each cell of another gauge

`mulT g1 g2` prints `|g2|` marks for each cell of `g1`, rewinding `g2` between
passes, so it prints `|g1| * |g2|` marks in all. This is the first gadget whose
control flow returns to an earlier state. -/

namespace AtlasTMMul
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally AtlasTMEmit

variable {s t : ℕ}

/-- State 0 tests the outer gauge, state 1 prints one mark per inner-gauge cell,
state 2 walks the inner gauge back; then the outer gauge advances and state 0 is
entered again. -/
def mulT (s t : ℕ) (g1 g2 : Fin (t+1)) : Tbl 2 s t := fun i reads _ =>
  if i.val = 0 then
    (if reads g1 = 0 then .halt
     else .step 1 reads (fun _ => .stay) none)
  else if i.val = 1 then
    (if reads g2 = 0 then .step 2 reads (fun k => if k = g2 then .left else .stay) none
     else .step 1 reads (fun k => if k = g2 then .right else .stay) (some true))
  else
    (if reads g2 = 0 then
        .step 0 reads (fun k => if k = g1 then .right else if k = g2 then .right else .stay) none
     else .step 2 reads (fun k => if k = g2 then .left else .stay) none)

variable {g1 g2 : Fin (t+1)}

theorem keep (C : Config (mk 2 s t (mulT s t g1 g2))) (k : Fin (t+1)) (j : ℤ) :
    (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
  by_cases hj : j = C.head k
  · rw [if_pos hj, hj]; rfl
  · rw [if_neg hj]

/-! ## The printing pass -/

theorem mul_emit (m2 : ℕ) :
    ∀ (n p : ℕ), p + n = m2 → ∀ (C : Config (mk 2 s t (mulT s t g1 g2))),
      C.q.val = 1 → C.head g2 = (p : ℤ) →
      (∀ j, (C.cells g2 j = 0 ↔ ¬ (0 ≤ j ∧ j < m2))) →
      ∃ D : Config (mk 2 s t (mulT s t g1 g2)),
        iterCfg n C = some D ∧ D.q.val = 1 ∧ D.head g2 = (m2 : ℤ) ∧
        (∀ k, k ≠ g2 → D.head k = C.head k) ∧
        (∀ k j, D.cells k j = C.cells k j) ∧
        D.revOutput = List.replicate n true ++ C.revOutput := by
  intro n
  induction n with
  | zero =>
    intro p hp C hq hhead hgauge
    exact ⟨C, rfl, hq, by rw [hhead, show p = m2 by omega], fun k _ => rfl, fun k j => rfl, by simp⟩
  | succ n ih =>
    intro p hp C hq hhead hgauge
    have hne : rd C g2 ≠ 0 := by
      rw [show rd C g2 = C.cells g2 (C.head g2) from rfl, hhead]
      intro hz
      exact (hgauge (p : ℤ)).mp hz ⟨by positivity, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 1
          head := fun k => if k = g2 then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := true :: C.revOutput } := by
      simp only [stepCfg, mulT]
      rw [if_neg (show ¬ C.q.val = 0 by omega), if_pos hq, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g2 <;> simp [hk]
    obtain ⟨D, hD, hq', hhead', hheadk, hcells, hout⟩ := ih (p+1) (by omega)
      { q := 1
        head := fun k => if k = g2 then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := true :: C.revOutput } rfl
      (by show (if g2 = g2 then C.head g2 + 1 else C.head g2) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g2 then rd C g2 else C.cells g2 j) = 0 ↔ _)
        rw [keep C g2 j]; exact hgauge j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hq', hhead', ?_, ?_, ?_⟩
    · intro k hk
      rw [hheadk k hk]
      show (if k = g2 then C.head k + 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      rw [hcells k j]
      exact keep C k j
    · rw [hout]
      show List.replicate n true ++ ((Option.some true).toList ++ C.revOutput)
        = List.replicate (n+1) true ++ _
      rw [show (Option.some true).toList = [true] from rfl, ← List.append_assoc,
        ← List.replicate_succ']

/-! ## Walking the inner gauge back -/

theorem mul_rewind (m2 : ℕ) :
    ∀ (n : ℕ), n ≤ m2 → ∀ (C : Config (mk 2 s t (mulT s t g1 g2))),
      C.q.val = 2 → C.head g2 = (n : ℤ) - 1 →
      (∀ j, (C.cells g2 j = 0 ↔ ¬ (0 ≤ j ∧ j < m2))) →
      ∃ D : Config (mk 2 s t (mulT s t g1 g2)),
        iterCfg n C = some D ∧ D.q.val = 2 ∧ D.head g2 = -1 ∧
        (∀ k, k ≠ g2 → D.head k = C.head k) ∧
        (∀ k j, D.cells k j = C.cells k j) ∧ D.revOutput = C.revOutput := by
  intro n
  induction n with
  | zero =>
    intro _ C hq hhead _
    exact ⟨C, rfl, hq, by rw [hhead]; simp, fun k _ => rfl, fun k j => rfl, rfl⟩
  | succ n ih =>
    intro hn C hq hhead hgauge
    have hne : rd C g2 ≠ 0 := by
      rw [show rd C g2 = C.cells g2 (C.head g2) from rfl, hhead]
      intro hz
      refine (hgauge _).mp hz ⟨by push_cast; omega, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 2
          head := fun k => if k = g2 then C.head k - 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := C.revOutput } := by
      simp only [stepCfg, mulT]
      rw [if_neg (show ¬ C.q.val = 0 by omega), if_neg (show ¬ C.q.val = 1 by omega), if_neg hne]
      refine congrArg some (cfg_ext ?_ ?_ rfl rfl)
      · exact Fin.val_injective (by simpa using hq.symm)
      · funext k
        by_cases hk : k = g2 <;> simp [hk]
    obtain ⟨D, hD, hq', hhead', hheadk, hcells, hout⟩ := ih (by omega)
      { q := 2
        head := fun k => if k = g2 then C.head k - 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } rfl
      (by show (if g2 = g2 then C.head g2 - 1 else C.head g2) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g2 then rd C g2 else C.cells g2 j) = 0 ↔ _)
        rw [keep C g2 j]; exact hgauge j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hq', hhead', ?_, ?_, hout⟩
    · intro k hk
      rw [hheadk k hk]
      show (if k = g2 then C.head k - 1 else C.head k) = C.head k
      rw [if_neg hk]
    · intro k j
      rw [hcells k j]
      exact keep C k j

/-! ## The outer loop -/

theorem mul_loop (hne12 : g1 ≠ g2) (m1 m2 : ℕ) :
    ∀ (n p : ℕ), p + n = m1 → ∀ (C : Config (mk 2 s t (mulT s t g1 g2))),
      C.q.val = 0 → C.head g1 = (p : ℤ) → C.head g2 = 0 →
      (∀ j, (C.cells g1 j = 0 ↔ ¬ (0 ≤ j ∧ j < m1))) →
      (∀ j, (C.cells g2 j = 0 ↔ ¬ (0 ≤ j ∧ j < m2))) →
      ∃ D : Config (mk 2 s t (mulT s t g1 g2)),
        iterCfg (n * (2*m2+3)) C = some D ∧ stepCfg D = none ∧
        D.revOutput = List.replicate (n*m2) true ++ C.revOutput := by
  intro n
  induction n with
  | zero =>
    intro p hp C hq hh1 hh2 hg1 hg2
    refine ⟨C, by simp [iterCfg], ?_, by simp⟩
    have hz : rd C g1 = 0 := by
      rw [show rd C g1 = C.cells g1 (C.head g1) from rfl, hh1]
      exact (hg1 (p : ℤ)).mpr (by push_cast; omega)
    simp only [stepCfg, mulT, if_pos hq, if_pos hz]
  | succ n ih =>
    intro p hp C hq hh1 hh2 hg1 hg2
    -- enter the body
    have hz : rd C g1 ≠ 0 := by
      rw [show rd C g1 = C.cells g1 (C.head g1) from rfl, hh1]
      intro hc
      exact (hg1 (p : ℤ)).mp hc ⟨by positivity, by push_cast; omega⟩
    set C1 : Config (mk 2 s t (mulT s t g1 g2)) :=
      { q := 1
        head := C.head
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } with hC1
    have hstep0 : stepCfg C = some C1 := by
      simp only [stepCfg, mulT, if_pos hq, if_neg hz, hC1]
      exact congrArg some (cfg_ext rfl rfl rfl rfl)
    have hcellsC1 : ∀ k j, C1.cells k j = C.cells k j := fun k j => keep C k j
    -- the printing pass
    obtain ⟨C2, hC2, hq2, hh2', hheadk2, hcells2, hout2⟩ :=
      mul_emit (g1 := g1) (g2 := g2) m2 m2 0 (by omega) C1 rfl
        (by show C1.head g2 = _; rw [hC1]; exact hh2)
        (fun j => by rw [hcellsC1 g2 j]; exact hg2 j)
    -- leave the printing pass
    have hz2 : rd C2 g2 = 0 := by
      rw [show rd C2 g2 = C2.cells g2 (C2.head g2) from rfl, hh2', hcells2 g2 _, hcellsC1 g2 _]
      exact (hg2 (m2 : ℤ)).mpr (by push_cast; omega)
    set C3 : Config (mk 2 s t (mulT s t g1 g2)) :=
      { q := 2
        head := fun k => if k = g2 then C2.head k - 1 else C2.head k
        cells := fun k j => if j = C2.head k then rd C2 k else C2.cells k j
        revOutput := C2.revOutput } with hC3
    have hstep2 : stepCfg C2 = some C3 := by
      simp only [stepCfg, mulT, hC3]
      rw [if_neg (show ¬ C2.q.val = 0 by omega), if_pos hq2, if_pos hz2]
      refine congrArg some (cfg_ext ?_ ?_ rfl rfl)
      · exact Fin.val_injective (by simp)
      · funext k
        by_cases hk : k = g2 <;> simp [hk]
    have hcellsC3 : ∀ k j, C3.cells k j = C.cells k j := by
      intro k j
      show (if j = C2.head k then rd C2 k else C2.cells k j) = _
      rw [keep C2 k j, hcells2 k j, hcellsC1 k j]
    -- walk back
    obtain ⟨C4, hC4, hq4, hh4, hheadk4, hcells4, hout4⟩ :=
      mul_rewind (g1 := g1) (g2 := g2) m2 m2 (le_refl _) C3 rfl
        (by
          show (if g2 = g2 then C2.head g2 - 1 else C2.head g2) = _
          rw [if_pos rfl, hh2'])
        (fun j => by rw [hcellsC3 g2 j]; exact hg2 j)
    -- leave the walk, advancing the outer gauge
    have hz4 : rd C4 g2 = 0 := by
      rw [show rd C4 g2 = C4.cells g2 (C4.head g2) from rfl, hh4, hcells4 g2 _, hcellsC3 g2 _]
      exact (hg2 (-1 : ℤ)).mpr (by omega)
    set C5 : Config (mk 2 s t (mulT s t g1 g2)) :=
      { q := 0
        head := fun k => if k = g1 then C4.head k + 1 else if k = g2 then C4.head k + 1 else C4.head k
        cells := fun k j => if j = C4.head k then rd C4 k else C4.cells k j
        revOutput := C4.revOutput } with hC5
    have hstep4 : stepCfg C4 = some C5 := by
      simp only [stepCfg, mulT, hC5]
      rw [if_neg (show ¬ C4.q.val = 0 by omega), if_neg (show ¬ C4.q.val = 1 by omega), if_pos hz4]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = g1
      · simp [hk]
      · by_cases hk2 : k = g2 <;> simp [hk, hk2]
    have hcellsC5 : ∀ k j, C5.cells k j = C.cells k j := by
      intro k j
      show (if j = C4.head k then rd C4 k else C4.cells k j) = _
      rw [keep C4 k j, hcells4 k j, hcellsC3 k j]
    -- the body took 2*m2+3 steps
    have hbody : iterCfg (2*m2+3) C = some C5 := by
      have e1 : iterCfg 1 C = some C1 := by simp only [iterCfg, hstep0]; rfl
      have e2 : iterCfg 1 C2 = some C3 := by simp only [iterCfg, hstep2]; rfl
      have e3 : iterCfg 1 C4 = some C5 := by simp only [iterCfg, hstep4]; rfl
      have h12 := iterCfg_add 1 m2 C C1 C2 e1 hC2
      have h123 := iterCfg_add (1+m2) 1 C C2 C3 h12 e2
      have h1234 := iterCfg_add (1+m2+1) m2 C C3 C4 h123 hC4
      have h5 := iterCfg_add (1+m2+1+m2) 1 C C4 C5 h1234 e3
      rwa [show 1+m2+1+m2+1 = 2*m2+3 by ring] at h5
    -- recurse
    obtain ⟨D, hD, hhalt, hout⟩ := ih (p+1) (by omega) C5 rfl
      (by
        show (if g1 = g1 then C4.head g1 + 1 else _) = _
        rw [if_pos rfl, hheadk4 g1 hne12]
        show (if g1 = g2 then C2.head g1 - 1 else C2.head g1) + 1 = _
        rw [if_neg hne12, hheadk2 g1 hne12]
        show C.head g1 + 1 = _
        rw [hh1]; push_cast; ring)
      (by
        show (if g2 = g1 then C4.head g2 + 1 else if g2 = g2 then C4.head g2 + 1 else _) = _
        rw [if_neg (fun hc => hne12 hc.symm), if_pos rfl, hh4]; norm_num)
      (fun j => by rw [hcellsC5 g1 j]; exact hg1 j)
      (fun j => by rw [hcellsC5 g2 j]; exact hg2 j)
    refine ⟨D, ?_, hhalt, ?_⟩
    · have := iterCfg_add (2*m2+3) (n * (2*m2+3)) C C5 D hbody hD
      rwa [show 2*m2+3 + n*(2*m2+3) = (n+1)*(2*m2+3) by ring] at this
    · rw [hout]
      show List.replicate (n*m2) true ++ C5.revOutput = _
      rw [show C5.revOutput = C4.revOutput from rfl, hout4]
      show List.replicate (n*m2) true ++ C2.revOutput = _
      rw [hout2]
      show List.replicate (n*m2) true ++ (List.replicate m2 true ++ C1.revOutput) = _
      rw [show C1.revOutput = C.revOutput from rfl, ← List.append_assoc,
        ← List.replicate_add]
      congr 2
      ring

end AtlasTMMul

/-! ===== Solutions.Atlas_fp_mul ===== -/

/-! # Multiplying two measured lengths

`FP f → FP g → FP (fun w => unary ((f w).length * (g w).length))`: the two
lengths are tallied on two gauges and the loop gadget prints one mark for each
pair of cells. With it, every polynomial length bound becomes constructible. -/

namespace AtlasFPMul
open Atlas500.B AtlasTMSeq AtlasTMCopy AtlasTMGate AtlasTMTally AtlasTMRecord AtlasTMMul

theorem fp_unary_mul (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary ((f w).length * (h w).length)) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mh, Bh, kh, hhr⟩ := hh
  set s := max Mf.symbols Mh.symbols with hs
  set tf := Mf.tapes with htf
  set th := Mh.tapes with hth
  set t := tf + th + 3 with ht
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  set r : Fin (t+1) := ⟨tf+1, by omega⟩ with hrdef
  set σh : Fin (th+1) → Fin (t+1) := fun i => ⟨tf+2+i.val, by omega⟩ with hσh
  set τh : Fin (t+1) → Option (Fin (th+1)) :=
    fun k => if hk : tf+2 ≤ k.val ∧ k.val - (tf+2) < th+1 then some ⟨k.val - (tf+2), hk.2⟩ else none
    with hτhdef
  set g : Fin (t+1) := ⟨tf+th+3, by omega⟩ with hgdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτh : ∀ i, τh (σh i) = some i := by
    intro i
    have hc : tf+2 ≤ (σh i).val ∧ (σh i).val - (tf+2) < th+1 := by
      simp only [hσh]; exact ⟨by omega, by simp; omega⟩
    simp only [hτhdef, dif_pos hc]
    simp [hσh, Fin.ext_iff]
  have hτh' : ∀ k a, τh k = some a → σh a = k := by
    intro k a hk
    simp only [hτhdef] at hk
    split at hk
    · rename_i hc
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσh, Fin.ext_iff]
      omega
    · simp at hk
  have hrf : τf r = none := by
    simp only [hτfdef, hrdef]; rw [dif_neg (by simp)]
  have hgh : τh g = none := by
    simp only [hτhdef, hgdef]; rw [dif_neg (by simp; omega)]
  have hvals : ∀ i : Fin (tf+1), (σf i).val ≤ tf := fun i => by
    simp only [hσf]; have := i.isLt; omega
  have hvalsh : ∀ i : Fin (th+1), tf+2 ≤ (σh i).val ∧ (σh i).val ≤ tf+th+2 := fun i => by
    simp only [hσh]; have := i.isLt; omega
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hr0 : r ≠ 0 := by simp only [hrdef, Ne, Fin.ext_iff]; simp
  have hg0 : g ≠ 0 := by simp only [hgdef, Ne, Fin.ext_iff]; simp
  have hσh0ne : σh 0 ≠ 0 := by simp only [hσh, Ne, Fin.ext_iff]; simp
  have hrg : r ≠ g := by
    simp only [hrdef, hgdef, Ne, Fin.ext_iff]; simp; omega
  have hrσh0 : r ≠ σh 0 := by
    simp only [hrdef, hσh, Ne, Fin.ext_iff]; simp
  have hgσh0 : g ≠ σh 0 := by
    simp only [hgdef, hσh, Ne, Fin.ext_iff]; simp; omega
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  have hσhne0 : ∀ i : Fin (th+1), σh i ≠ 0 := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp at hv
  have hσhnesh0 : ∀ i : Fin (th+1), i ≠ 0 → σh i ≠ σh 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp only [Fin.val_zero]
    omega
  have hσfr : ∀ i, σf i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hrdef] at hv
    have := i.isLt; omega
  have hσfσh : ∀ (i : Fin (tf+1)) (j : Fin (th+1)), σf i ≠ σh j := by
    intro i j hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hσh] at hv
    have := i.isLt; omega
  have hσfg : ∀ i, σf i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hgdef] at hv
    have := i.isLt; omega
  have hσhg : ∀ i, σh i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hgdef] at hv
    have := i.isLt; omega
  have hσhr : ∀ i, σh i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hrdef] at hv
    omega
  -- the stages
  set Ttf : Tbl Mf.states s t :=
    tallyT (remapT σf τf (liftSymT (le_max_left Mf.symbols Mh.symbols) Mf.table)) r with hTtf
  set Tth : Tbl Mh.states s t :=
    tallyT (remapT σh τh (liftSymT (le_max_right Mf.symbols Mh.symbols) Mh.table)) g with hTth
  set I1 : Tbl (2+1+Mf.states) s t := seqT (copyT s t (σh 0)) Ttf with hI1
  set I2 : Tbl (2+1+Mf.states+1+2) s t := seqT I1 (rewindT s t r) with hI2
  set I3 : Tbl (2+1+Mf.states+1+2+1+Mh.states) s t := seqT I2 Tth with hI3
  set I4 : Tbl (2+1+Mf.states+1+2+1+Mh.states+1+2) s t := seqT I3 (rewindT s t g) with hI4
  refine ⟨mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+2) s t (seqT I4 (mulT s t r g)),
    5*Bf + 2*Bh + 2*Bf*Bh + 14, kf + kh + 1, fun w => ?_⟩
  -- stage 1: copy the input onto the second machine's input tape
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hσh0ne w
  -- stage 2: tally the first machine's output on the first gauge
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hheadf, hgaugef, hfrf, hlenf⟩ :=
    tally_foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mh.symbols) hτf hτf' hrf
      ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by show c₀.head (σf i) = 0; rw [hhead₀])
      (fun j => by show c₀.cells (σf 0) j = inputCells s w j; rw [hσf0]; exact hcell0 j)
      (fun i hi j => by
        show c₀.cells (σf i) j = 0
        rw [hother (σf i) (hσfne0 i hi) (hσfσh i 0) j]
        exact initial_cells_zero _ w (hσfne0 i hi) j)
      (by show c₀.head r = 0; rw [hhead₀])
      (fun j => by
        show c₀.cells r j = 0
        rw [hother r hr0 hrσh0 j]
        exact initial_cells_zero _ w hr0 j)
  -- stage 3: rewind the first gauge
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, hheadr', hcellsr⟩ :=
    rewind_run (s := s) r (f w).length (f w).length (le_refl _)
      ⟨0, Df.head, Df.cells, []⟩ rfl (by show Df.head r = _; rw [hheadf]) hgaugef
  -- what stages 2 and 3 leave outside the first machine's block
  have hfroz23 : ∀ (k : Fin (t+1)), (∀ i, σf i ≠ k) → k ≠ r →
      Dr.head k = c₀.head k ∧ ∀ j, Dr.cells k j = c₀.cells k j := by
    intro k hk hkr
    obtain ⟨h1, h2⟩ := hfrf k hk hkr
    exact ⟨by rw [hheadr' k hkr]; exact h1, fun j => by rw [hcellsr k j]; exact h2 j⟩
  -- stage 4: tally the second machine's output on the second gauge
  obtain ⟨nh, Dh, hnh, hDh, hhalth, houth, hheadh, hgaugeh, hfrh, hlenh⟩ :=
    tally_foreign_run (M := Mh) (fM := h) hhr (le_max_right Mf.symbols Mh.symbols) hτh hτh' hgh
      ⟨0, Dr.head, Dr.cells, []⟩ w rfl rfl
      (fun i => by
        show Dr.head (σh i) = 0
        rw [(hfroz23 (σh i) (fun j => hσfσh j i) (hσhr i)).1, hhead₀])
      (fun j => by
        show Dr.cells (σh 0) j = inputCells s w j
        rw [(hfroz23 (σh 0) (fun j => hσfσh j 0) (hσhr 0)).2 j]
        exact hcellsp j)
      (fun i hi j => by
        show Dr.cells (σh i) j = 0
        rw [(hfroz23 (σh i) (fun j => hσfσh j i) (hσhr i)).2 j,
          hother (σh i) (hσhne0 i) (hσhnesh0 i hi) j]
        exact initial_cells_zero _ w (hσhne0 i) j)
      (by
        show Dr.head g = 0
        rw [(hfroz23 g (fun i => hσfg i) (fun hc => hrg hc.symm)).1, hhead₀])
      (fun j => by
        show Dr.cells g j = 0
        rw [(hfroz23 g (fun i => hσfg i) (fun hc => hrg hc.symm)).2 j, hother g hg0 hgσh0 j]
        exact initial_cells_zero _ w hg0 j)
  -- stage 5: rewind the second gauge
  obtain ⟨Dg, hDg, hhaltg, hheadg, houtg, hheadg', hcellsg⟩ :=
    rewind_run (s := s) g (h w).length (h w).length (le_refl _)
      ⟨0, Dh.head, Dh.cells, []⟩ rfl (by show Dh.head g = _; rw [hheadh]) hgaugeh
  -- the first gauge, after stages 4 and 5
  have hfirst : Dg.head r = 0 ∧ ∀ j, (Dg.cells r j = 0 ↔ ¬ (0 ≤ j ∧ j < (f w).length)) := by
    obtain ⟨h1, h2⟩ := hfrh r (fun i => hσhr i) hrg
    constructor
    · rw [hheadg' r (fun hc => hrg hc), h1]
      show Dr.head r = 0
      exact hheadr
    · intro j
      rw [hcellsg r j, h2 j]
      show (Dr.cells r j = 0 ↔ _)
      rw [hcellsr r j]
      exact hgaugef j
  -- stage 6: the loop
  obtain ⟨Dm, hDm, hhaltm, houtm⟩ :=
    mul_loop (s := s) (g1 := r) (g2 := g) hrg (f w).length (h w).length (f w).length 0 (by omega)
      ⟨0, Dg.head, Dg.cells, []⟩ rfl (by show Dg.head r = _; exact hfirst.1)
      (by show Dg.head g = _; rw [hheadg]) (fun j => hfirst.2 j)
      (fun j => by
        show (Dg.cells g j = 0 ↔ _)
        rw [hcellsg g j]
        exact hgaugeh j)
  have hsimm : sim (mk 2 s t (mulT s t r g)) ((f w).length * (2*(h w).length+3) + 1) zeros
      (⟨0, Dg.head, Dg.cells, []⟩ : Config (mk 2 s t (mulT s t r g)))
      = some (unary ((f w).length * (h w).length)) := by
    have hfin := sim_of_iter (mk 2 s t (mulT s t r g)) _ _ Dm hDm 1 _ (sim_halt hhaltm 0)
    rw [houtm] at hfin
    simpa [unary, List.reverse_replicate] using hfin
  -- chaining the handovers
  have hinit1 : (initial (mk (2+1+Mf.states) s t I1) w)
      = lift₁ (T₂ := Ttf) (initial (mk 2 s t (copyT s t (σh 0))) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (2*w.length+2+1+nf) (initial (mk (2+1+Mf.states) s t I1) w)
      = some (lift₂ (T₁ := copyT s t (σh 0)) Df) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := Ttf) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Ttf) c₀)
        = some (lift₂ (T₁ := copyT s t (σh 0))
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mf.states s t Ttf))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t (σh 0)) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (2+1+Mf.states+1+2) s t I2) w)
      = lift₁ (T₂ := rewindT s t r) (initial (mk (2+1+Mf.states) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun2 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2))
      (initial (mk (2+1+Mf.states+1+2) s t I2) w) = some (lift₂ (T₁ := I1) Dr) := by
    rw [hinit2]
    have h1 := iter_lift₁ (T₂ := rewindT s t r) _ _ _ hrun1
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t r) (lift₂ (T₁ := copyT s t (σh 0)) Df))
        = some (lift₂ (T₁ := I1) (⟨0, Df.head, Df.cells, []⟩ :
            Config (mk 2 s t (rewindT s t r)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := copyT s t (σh 0)) Df) = none from halted_lift₂ hhaltf,
        Option.bind_some]
      rw [show (lift₂ (T₁ := copyT s t (σh 0)) Df).revOutput = [] from houtf]
      rfl
    have h3 := iter_lift₂ (T₁ := I1) ((f w).length+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit3 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w)
      = lift₁ (T₂ := Tth) (initial (mk (2+1+Mf.states+1+2) s t I2) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun3 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh)
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w) = some (lift₂ (T₁ := I2) Dh) := by
    rw [hinit3]
    have h1 := iter_lift₁ (T₂ := Tth) _ _ _ hrun2
    have h2 : iterCfg 1 (lift₁ (T₂ := Tth) (lift₂ (T₁ := I1) Dr))
        = some (lift₂ (T₁ := I2) (⟨0, Dr.head, Dr.cells, []⟩ :
            Config (mk Mh.states s t Tth))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I1) Dr) = none from halted_lift₂ hhaltr, Option.bind_some]
      rw [show (lift₂ (T₁ := I1) Dr).revOutput = [] from houtr]
      rfl
    have h3 := iter_lift₂ (T₁ := I2) nh _ Dh hDh
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit4 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      = lift₁ (T₂ := rewindT s t g) (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun4 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2))
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      = some (lift₂ (T₁ := I3) Dg) := by
    rw [hinit4]
    have h1 := iter_lift₁ (T₂ := rewindT s t g) _ _ _ hrun3
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t g) (lift₂ (T₁ := I2) Dh))
        = some (lift₂ (T₁ := I3) (⟨0, Dh.head, Dh.cells, []⟩ :
            Config (mk 2 s t (rewindT s t g)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I2) Dh) = none from halted_lift₂ hhalth, Option.bind_some]
      rw [show (lift₂ (T₁ := I2) Dh).revOutput = [] from houth]
      rfl
    have h3 := iter_lift₂ (T₁ := I3) ((h w).length+2) _ Dg hDg
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit5 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+2) s t
      (seqT I4 (mulT s t r g))) w)
      = lift₁ (T₂ := mulT s t r g)
          (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I4) (T₂ := mulT s t r g)
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2))
      (lift₂ Dg) hrun4 (halted_lift₂ hhaltg) ((f w).length * (2*(h w).length+3) + 1)
      (unary ((f w).length * (h w).length)) hsimm
  rw [← hinit5] at hfinal
  rw [show (lift₂ (T₁ := I3) Dg).revOutput.reverse = [] by
    rw [show (lift₂ (T₁ := I3) Dg).revOutput = [] by
      show Dg.revOutput = []
      rw [houtg]]
    rfl, List.nil_append] at hfinal
  -- the clock
  have hfuel : 2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1
      +((f w).length * (2*(h w).length+3) + 1)
      ≤ polyBound (5*Bf + 2*Bh + 2*Bf*Bh + 14) (kf + kh + 1) w.length := by
    set n := w.length with hn
    set K := kf + kh + 1 with hK
    have h1 : (n+1)^kf ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (n+1)^kh ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n + 1 ≤ (n+1)^K := Nat.le_self_pow (by omega) _
    have h4 : (n+1)^kf * (n+1)^kh ≤ (n+1)^K := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hfl : (f w).length ≤ Bf * (n+1)^kf := le_trans hlenf hnf
    have hhl : (h w).length ≤ Bh * (n+1)^kh := le_trans hlenh hnh
    have hprod : (f w).length * (2*(h w).length+3)
        ≤ 2*(Bf*Bh)*((n+1)^kf*(n+1)^kh) + 3*(Bf*(n+1)^kf) := by
      calc (f w).length * (2*(h w).length+3)
          ≤ (Bf * (n+1)^kf) * (2*(Bh * (n+1)^kh)+3) := Nat.mul_le_mul hfl (by omega)
        _ = 2*(Bf*Bh)*((n+1)^kf*(n+1)^kh) + 3*(Bf*(n+1)^kf) := by ring
    simp only [polyBound]
    have e1 := Nat.mul_le_mul_left Bf h1
    have e2 := Nat.mul_le_mul_left Bh h2
    have e3 := Nat.mul_le_mul_left 14 h3
    have e4 := Nat.mul_le_mul_left (2*(Bf*Bh)) h4
    have e5 := Nat.mul_le_mul_left 3 e1
    have hnf' : nf ≤ Bf * (n+1)^kf := hnf
    have hnh' : nh ≤ Bh * (n+1)^kh := hnh
    have hgoal : 2*n+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1
        +((f w).length * (2*(h w).length+3) + 1)
        ≤ 14*(n+1) + 2*(Bf*(n+1)^kf) + 2*(Bh*(n+1)^kh)
          + (2*(Bf*Bh)*((n+1)^kf*(n+1)^kh) + 3*(Bf*(n+1)^kf)) := by omega
    calc 2*n+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1
          +((f w).length * (2*(h w).length+3) + 1)
        ≤ 14*(n+1) + 2*(Bf*(n+1)^kf) + 2*(Bh*(n+1)^kh)
          + (2*(Bf*Bh)*((n+1)^kf*(n+1)^kh) + 3*(Bf*(n+1)^kf)) := hgoal
      _ ≤ 14*(n+1)^K + 2*(Bf*(n+1)^K) + 2*(Bh*(n+1)^K)
          + (2*(Bf*Bh)*(n+1)^K + 3*(Bf*(n+1)^K)) := by omega
      _ = (5*Bf + 2*Bh + 2*Bf*Bh + 14) * (n+1)^K := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPMul

/-! ===== Solutions.Atlas_fp_concat ===== -/

/-! # `FP` is closed under concatenation of outputs

Given machines for `f` and `g`, one machine prints `f w` and then `g w`: it first
copies its input to a spare tape, runs the first machine on tape `0`, and then
runs the second machine on the spare copy. -/

namespace AtlasFPConcat
open Atlas500.B AtlasTMSeq AtlasTMCopy

theorem fp_concat (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => f w ++ g w) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mg, Bg, kg, hgr⟩ := hg
  set s := max Mf.symbols Mg.symbols with hs
  set tf := Mf.tapes with htf
  set tg := Mg.tapes with htg
  set t := tf + tg + 2 with ht
  set spare : Fin (t+1) := ⟨tf+1, by omega⟩ with hspare
  have hspare0 : spare ≠ 0 := by
    simp only [hspare, Ne, Fin.ext_iff]
    simp
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if h : k.val < tf+1 then some ⟨k.val, h⟩ else none with hτfdef
  set σg : Fin (tg+1) → Fin (t+1) := fun i => ⟨tf+1+i.val, by omega⟩ with hσg
  set τg : Fin (t+1) → Option (Fin (tg+1)) :=
    fun k => if h : tf+1 ≤ k.val ∧ k.val - (tf+1) < tg+1 then some ⟨k.val - (tf+1), h.2⟩ else none
    with hτgdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτg : ∀ i, τg (σg i) = some i := by
    intro i
    have h : tf+1 ≤ (σg i).val ∧ (σg i).val - (tf+1) < tg+1 := by
      simp only [hσg]; exact ⟨by omega, by simp; omega⟩
    simp only [hτgdef, dif_pos h]
    simp [hσg, Fin.ext_iff]
  have hτg' : ∀ k a, τg k = some a → σg a = k := by
    intro k a hk
    simp only [hτgdef] at hk
    split at hk
    · rename_i h
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσg, Fin.ext_iff]
      omega
    · simp at hk
  -- the three stages
  set Tf : Tbl Mf.states s t := remapT σf τf (liftSymT (le_max_left Mf.symbols Mg.symbols) Mf.table)
    with hTf
  set Tg : Tbl Mg.states s t := remapT σg τg (liftSymT (le_max_right Mf.symbols Mg.symbols) Mg.table)
    with hTg
  set I : Tbl (2+1+Mf.states) s t := seqT (copyT s t spare) Tf with hI
  refine ⟨mk (2+1+Mf.states+1+Mg.states) s t (seqT I Tg), Bf + Bg + 7, max kf kg + 1, fun w => ?_⟩
  -- stage 0: copy the input
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hspare0 w
  -- the composite starts where the copier starts
  have hinit₁ : (initial (mk (2+1+Mf.states) s t I) w)
      = lift₁ (T₂ := Tf) (initial (mk 2 s t (copyT s t spare)) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hinit₂ : (initial (mk (2+1+Mf.states+1+Mg.states) s t (seqT I Tg)) w)
      = lift₁ (T₂ := Tg) (initial (mk (2+1+Mf.states) s t I) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  -- stage 1: run the machine for `f` on tape 0
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hσgspare : σg 0 = spare := by apply Fin.val_injective; simp [hσg, hspare]
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hfrf⟩ :=
    foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mg.symbols) hτf hτf'
      ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by
        show c₀.head (σf i) = 0
        rw [hhead₀])
      (fun j => by
        show c₀.cells (σf 0) j = inputCells s w j
        rw [hσf0]
        exact hcell0 j)
      (fun i hi j => by
        have h1 : σf i ≠ 0 := by
          intro hc
          refine hi (Fin.val_injective ?_)
          have hv := congrArg Fin.val hc
          simpa [hσf] using hv
        have h2 : σf i ≠ spare := by
          simp only [hσf, hspare, Ne, Fin.ext_iff]
          have := i.isLt
          omega
        show c₀.cells (σf i) j = 0
        rw [hother (σf i) h1 h2 j, initial_cells_zero _ w h1 j])
  -- tapes beyond the first machine's block are untouched
  have hfrozen : ∀ (kk : Fin (t+1)), tf+1 ≤ kk.val →
      Df.head kk = c₀.head kk ∧ ∀ j, (Df.cells kk j).val = (c₀.cells kk j).val := by
    intro kk hk
    refine hfrf kk (fun i hc => ?_)
    have hv := congrArg Fin.val hc
    simp only [hσf] at hv
    have := i.isLt
    omega
  have hσgval : ∀ i : Fin (tg+1), tf+1 ≤ (σg i).val := by
    intro i; simp only [hσg]; omega
  have hσg0 : ∀ i : Fin (tg+1), σg i ≠ 0 := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσg] at hv
    simp at hv
  have hσgsp : ∀ i : Fin (tg+1), i ≠ 0 → σg i ≠ spare := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simp only [hσg, hspare] at hv
    simp only [Fin.val_zero]
    omega
  -- stage 2: run the machine for `g` on the spare copy
  obtain ⟨ng, Dg, hng, hDg, hhaltg, houtg, -⟩ :=
    foreign_run (M := Mg) (fM := g) hgr (le_max_right Mf.symbols Mg.symbols) hτg hτg'
      ⟨0, Df.head, Df.cells, []⟩ w rfl rfl
      (fun i => by
        show Df.head (σg i) = 0
        rw [(hfrozen (σg i) (hσgval i)).1, hhead₀])
      (fun j => by
        show Df.cells (σg 0) j = inputCells s w j
        refine Fin.val_injective ?_
        rw [(hfrozen (σg 0) (hσgval 0)).2 j, hσgspare, hcellsp j])
      (fun i hi j => by
        show Df.cells (σg i) j = 0
        refine Fin.val_injective ?_
        rw [(hfrozen (σg i) (hσgval i)).2 j, hother (σg i) (hσg0 i) (hσgsp i hi) j,
          initial_cells_zero _ w (hσg0 i) j])
  have hsimg : sim (mk Mg.states s t Tg) (ng+1) zeros
      (⟨0, Df.head, Df.cells, []⟩ : Config (mk Mg.states s t Tg)) = some (g w) := by
    rw [← houtg]
    exact sim_of_iter _ ng _ _ hDg 1 _ (sim_halt hhaltg 0)
  -- the first two stages, as a run of the inner composite
  have hI_run : iterCfg (2*w.length+2+1+nf) (initial (mk (2+1+Mf.states) s t I) w)
      = some (lift₂ (T₁ := copyT s t spare) Df) := by
    rw [hinit₁]
    have h1 := iter_lift₁ (T₂ := Tf) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Tf) c₀)
        = some (lift₂ (T₁ := copyT s t spare)
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mf.states s t Tf))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t spare) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  -- all three stages
  have hfinal := seq_run (T₁ := I) (T₂ := Tg) (initial (mk (2+1+Mf.states) s t I) w)
      (2*w.length+2+1+nf) (lift₂ Df) hI_run (halted_lift₂ hhaltf) (ng+1) (g w) hsimg
  rw [← hinit₂] at hfinal
  have hout : (lift₂ (T₁ := copyT s t spare) Df).revOutput.reverse = f w := houtf
  rw [hout] at hfinal
  -- pad the clock
  have hfuel : 2*w.length+2+1+nf+1+(ng+1)
      ≤ polyBound (Bf + Bg + 7) (max kf kg + 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(max kf kg + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (w.length+1)^kg ≤ (w.length+1)^(max kf kg + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(max kf kg + 1) :=
      Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    have hng' : ng ≤ Bg * (w.length+1)^kg := hng
    simp only [polyBound]
    calc 2*w.length+2+1+nf+1+(ng+1) ≤ 7*(w.length+1) + nf + ng := by omega
      _ ≤ 7*(w.length+1)^(max kf kg + 1) + Bf*(w.length+1)^kf + Bg*(w.length+1)^kg := by
          have := Nat.mul_le_mul_left 7 h3
          omega
      _ ≤ 7*(w.length+1)^(max kf kg + 1) + Bf*(w.length+1)^(max kf kg + 1)
            + Bg*(w.length+1)^(max kf kg + 1) := by
          have := Nat.mul_le_mul_left Bf h1
          have := Nat.mul_le_mul_left Bg h2
          omega
      _ = (Bf + Bg + 7) * (w.length+1)^(max kf kg + 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPConcat

/-! ===== Solutions.Atlas_fp_pack ===== -/

/-! # Building structured inputs

A reduction has to hand the next machine a *tuple*, and `tuple` needs each
field's length in unary — a quantity the model cannot read off an output stream.
`fp_unary_len` supplies it by tallying the output on a gauge tape and then
printing one `true` per gauge cell; `fp_frame` and `fp_tuple2` follow. -/

namespace AtlasFPPack
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally AtlasTMEmit AtlasFPConcat

theorem fp_unary_len (f : Word → Word) (hf : FP f) : FP (fun w => unary (f w).length) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  set s := Mf.symbols with hs
  set tf := Mf.tapes with htf
  set t := tf + 1 with ht
  set g : Fin (t+1) := ⟨tf+1, by omega⟩ with hgdef
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hgf : τf g = none := by
    simp only [hτfdef, hgdef]
    rw [dif_neg (by simp)]
  have hg0 : g ≠ 0 := by
    simp only [hgdef, Ne, Fin.ext_iff]
    simp
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  set Th : Tbl Mf.states s t :=
    tallyT (remapT σf τf (liftSymT (le_refl Mf.symbols) Mf.table)) g with hTh
  set I1 : Tbl (Mf.states+1+2) s t := seqT Th (rewindT s t g) with hI1
  refine ⟨mk (Mf.states+1+2+1+0) s t (seqT I1 (emitT s t g true)), 3*Bf + 5, max kf 1,
    fun w => ?_⟩
  -- stage 1: measure the output of `f` on the gauge tape
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hheadf, hgaugef, -, hlenf⟩ :=
    tally_foreign_run (M := Mf) (fM := f) hfr (le_refl Mf.symbols) hτf hτf' hgf
      (initial (mk Mf.states s t Th) w) w rfl rfl
      (fun i => by simp [initial])
      (fun j => by rw [hσf0]; exact inputCells_eq (mk Mf.states s t Th) w j)
      (fun i hi j => initial_cells_zero _ w (hσfne0 i hi) j)
      (by simp [initial])
      (fun j => initial_cells_zero _ w hg0 j)
  -- stage 2: rewind the gauge head
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, -, hcellsr⟩ :=
    rewind_run (s := s) g (f w).length (f w).length (le_refl _)
      ⟨0, Df.head, Df.cells, []⟩ rfl (by show Df.head g = _; rw [hheadf]) hgaugef
  -- stage 3: one `true` per gauge cell
  obtain ⟨De, hDe, hhalte, houte⟩ :=
    emit_loop (s := s) g true (f w).length (f w).length 0 (by omega)
      ⟨0, Dr.head, Dr.cells, []⟩ (by show Dr.head g = _; rw [hheadr]; rfl)
      (fun j => by
        show (Dr.cells g j = 0 ↔ _)
        rw [hcellsr g j]
        exact hgaugef j)
  have hsime : sim (mk 0 s t (emitT s t g true)) ((f w).length+1) zeros
      (⟨0, Dr.head, Dr.cells, []⟩ : Config (mk 0 s t (emitT s t g true)))
      = some (unary (f w).length) := by
    have hh := sim_of_iter (mk 0 s t (emitT s t g true)) (f w).length _ De hDe 1 _
      (sim_halt hhalte 0)
    rw [houte] at hh
    simpa [unary] using hh
  -- chaining
  have hinit1 : (initial (mk (Mf.states+1+2) s t I1) w)
      = lift₁ (T₂ := rewindT s t g) (initial (mk Mf.states s t Th) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (nf+1+((f w).length+2)) (initial (mk (Mf.states+1+2) s t I1) w)
      = some (lift₂ (T₁ := Th) Dr) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := rewindT s t g) nf _ Df hDf
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t g) Df)
        = some (lift₂ (T₁ := Th) (⟨0, Df.head, Df.cells, []⟩ : Config (mk 2 s t (rewindT s t g))))
        := by
      simp only [iterCfg, step_lift₁, show stepCfg Df = none from hhaltf, Option.bind_some]
      rw [houtf]
    have h3 := iter_lift₂ (T₁ := Th) ((f w).length+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (Mf.states+1+2+1+0) s t (seqT I1 (emitT s t g true))) w)
      = lift₁ (T₂ := emitT s t g true) (initial (mk (Mf.states+1+2) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I1) (T₂ := emitT s t g true)
      (initial (mk (Mf.states+1+2) s t I1) w) (nf+1+((f w).length+2)) (lift₂ Dr) hrun1
      (halted_lift₂ hhaltr) ((f w).length+1) (unary (f w).length) hsime
  rw [← hinit2] at hfinal
  rw [show (lift₂ (T₁ := Th) Dr).revOutput.reverse = [] by
    rw [show (lift₂ (T₁ := Th) Dr).revOutput = [] from houtr]; rfl, List.nil_append] at hfinal
  -- the clock
  have hfuel : nf+1+((f w).length+2)+1+((f w).length+1)
      ≤ polyBound (3*Bf + 5) (max kf 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(max kf 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(max kf 1) := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    simp only [polyBound]
    calc nf+1+((f w).length+2)+1+((f w).length+1) ≤ 3*nf + 5*(w.length+1) := by omega
      _ ≤ 3*(Bf*(w.length+1)^(max kf 1)) + 5*(w.length+1)^(max kf 1) := by
          have e1 := Nat.mul_le_mul_left Bf h1
          have e2 := Nat.mul_le_mul_left 5 h3
          omega
      _ = (3*Bf + 5) * (w.length+1)^(max kf 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

theorem fp_frame (f : Word → Word) (hf : FP f) : FP (fun w => frame (f w)) := by
  have h := fp_concat (fun w => unary (f w).length ++ [false]) f
    (fp_concat (fun w => unary (f w).length) (fun _ => [false]) (fp_unary_len f hf)
      (fp_const [false])) hf
  simpa only [frame, unary] using h

theorem fp_tuple2 (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => tuple [f w, g w]) := by
  have h := fp_concat (fun w => frame (f w)) (fun w => frame (g w)) (fp_frame f hf)
    (fp_frame g hg)
  simpa only [tuple, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

end AtlasFPPack

/-! ===== Solutions.Atlas_tm_scan ===== -/

/-! # Reading the input tape

Two small machines that parse the header of a `frame`: one prints the leading
run of `true`s, the other skips it (and the separator) and prints the rest. -/

namespace AtlasTMScan
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMEmit

variable {s t : ℕ}

/-- The length of the leading run of `true`s: a `frame`'s header. -/
def runLen (w : Word) : ℕ := (w.takeWhile id).length

theorem runLen_spec (w : Word) :
    (∀ p, p < runLen w → w[p]? = some true) ∧ w[runLen w]? ≠ some true := by
  induction w with
  | nil => exact ⟨fun p hp => absurd hp (by simp [runLen]), by simp⟩
  | cons b u ih =>
    cases b with
    | false => exact ⟨fun p hp => absurd hp (by simp [runLen, List.takeWhile]), by simp [runLen,
        List.takeWhile]⟩
    | true =>
      have hr : runLen (true :: u) = runLen u + 1 := by
        simp [runLen, List.takeWhile]
      refine ⟨fun p hp => ?_, ?_⟩
      · cases p with
        | zero => simp
        | succ p =>
          have : p < runLen u := by omega
          simpa using ih.1 p this
      · rw [hr]
        simpa using ih.2

theorem runLen_le (w : Word) : runLen w ≤ w.length := by
  simp only [runLen]
  exact (List.takeWhile_sublist _).length_le

/-- The cell at a position inside the header is the symbol for `true`. -/
theorem cell_true {w : Word} {p : ℕ} (hp : p < runLen w) :
    inputCells s w (p : ℤ) = sym s true := by
  simp only [inputCells, if_pos (show ((p : ℤ)) ≥ 0 by positivity), Int.toNat_natCast,
    (runLen_spec w).1 p hp]

/-- The cell just past the header is not the symbol for `true`. -/
theorem cell_not_true (w : Word) : inputCells s w ((runLen w : ℕ) : ℤ) ≠ sym s true := by
  simp only [inputCells, if_pos (show (((runLen w : ℕ) : ℤ)) ≥ 0 by positivity),
    Int.toNat_natCast]
  cases hw : w[runLen w]? with
  | none =>
    simp only [sym, if_pos rfl]
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < s+3 by omega)]
  | some b =>
    cases b with
    | true => exact absurd hw (runLen_spec w).2
    | false =>
      simp only [sym]
      simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < s+3 by omega),
        Nat.mod_eq_of_lt (show 1 < s+3 by omega)]

/-! ## The header, in unary -/

def headerT (s t : ℕ) : Tbl 0 s t := fun _ reads _ =>
  if reads 0 = sym s true then .step 0 reads (fun k => if k = 0 then .right else .stay) (some true)
  else .halt

theorem header_loop (w : Word) :
    ∀ (d p : ℕ), p + d = runLen w → ∀ (C : Config (mk 0 s t (headerT s t))),
      C.head 0 = (p : ℤ) → (∀ j, C.cells 0 j = inputCells s w j) →
      ∃ D : Config (mk 0 s t (headerT s t)), iterCfg d C = some D ∧ stepCfg D = none ∧
        D.revOutput = List.replicate d true ++ C.revOutput := by
  intro d
  induction d with
  | zero =>
    intro p hp C hhead hcells
    refine ⟨C, rfl, ?_, by simp⟩
    have hz : rd C 0 ≠ sym s true := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells,
        show ((p : ℤ)) = ((runLen w : ℕ) : ℤ) by exact_mod_cast (by omega : p = runLen w)]
      exact cell_not_true w
    simp only [stepCfg, headerT, if_neg hz]
  | succ d ih =>
    intro p hp C hhead hcells
    have heq : rd C 0 = sym s true := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact cell_true (show p < runLen w by omega)
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = 0 then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := true :: C.revOutput } := by
      simp only [stepCfg, headerT, if_pos heq]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    have hkeep : ∀ (k : Fin (t+1)) (j : ℤ),
        (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
      intro k j
      by_cases hj : j = C.head k
      · rw [if_pos hj, hj]; rfl
      · rw [if_neg hj]
    obtain ⟨D, hD, hhalt, hout⟩ := ih (p+1) (by omega)
      { q := 0
        head := fun k => if k = 0 then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := true :: C.revOutput }
      (by show (if (0 : Fin (t+1)) = 0 then C.head 0 + 1 else C.head 0) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show (if j = C.head 0 then rd C 0 else C.cells 0 j) = inputCells s w j
        rw [hkeep 0 j]; exact hcells j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_⟩
    rw [hout]
    show List.replicate d true ++ ((Option.some true).toList ++ C.revOutput)
      = List.replicate (d+1) true ++ _
    rw [show (Option.some true).toList = [true] from rfl, ← List.append_assoc,
      ← List.replicate_succ']

theorem fp_header : FP (fun w => unary (runLen w)) := by
  refine ⟨mk 0 0 0 (headerT 0 0), 1, 1, fun w => ?_⟩
  obtain ⟨D, hD, hhalt, hout⟩ := header_loop (s := 0) (t := 0) w (runLen w) 0 (by omega)
    (initial (mk 0 0 0 (headerT 0 0)) w) (by simp [initial])
    (fun j => inputCells_eq (mk 0 0 0 (headerT 0 0)) w j)
  have hsim := sim_of_iter (mk 0 0 0 (headerT 0 0)) (runLen w) _ D hD 1 _ (sim_halt hhalt 0)
  rw [hout] at hsim
  simp only [initial, List.append_nil, List.reverse_replicate] at hsim
  have hfuel : runLen w + 1 ≤ polyBound 1 1 w.length := by
    have := runLen_le w
    simp only [polyBound, pow_one, one_mul]
    omega
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  have : unary (runLen w) = List.replicate (runLen w) true := rfl
  rw [this]
  exact sim_mono _ _ _ _ hsim extra

/-! ## Skipping the header and printing the rest -/

def skipT (s t : ℕ) : Tbl 1 s t := fun i reads _ =>
  if i.val = 0 then
    (if reads 0 = sym s true
     then .step 0 reads (fun k => if k = 0 then .right else .stay) none
     else .step 1 reads (fun k => if k = 0 then .right else .stay) none)
  else
    (if reads 0 = 0 then .halt
     else .step 1 reads (fun k => if k = 0 then .right else .stay)
            (some (decide (reads 0 = sym s true))))

/-- The cell at a position past the end of the input is blank. -/
theorem cell_blank {w : Word} {p : ℕ} (hp : w.length ≤ p) : inputCells s w (p : ℤ) = 0 := by
  refine inputCells_blank s w (p : ℤ) (Or.inr ?_)
  exact_mod_cast hp

theorem cell_bit {w : Word} {p : ℕ} (hp : p < w.length) :
    inputCells s w (p : ℤ) = sym s (w[p]'hp) ∧ inputCells s w (p : ℤ) ≠ 0 := by
  have hg : w[p]? = some (w[p]'hp) := List.getElem?_eq_getElem hp
  constructor
  · simp only [inputCells, if_pos (show ((p : ℤ)) ≥ 0 by positivity), Int.toNat_natCast, hg]
  · simp only [inputCells, if_pos (show ((p : ℤ)) ≥ 0 by positivity), Int.toNat_natCast, hg]
    cases w[p]'hp <;>
      simp [sym, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega),
        Nat.mod_eq_of_lt (show 2 < s+3 by omega)]

/-- One step of the printing phase, and of the skipping phase: both keep every
cell as it is and move only tape `0`. -/
theorem keep_step {M : TM} (C : Config M) (k : Fin (M.tapes+1)) (j : ℤ) :
    (if j = C.head k then rd C k else C.cells k j) = C.cells k j := by
  by_cases hj : j = C.head k
  · rw [if_pos hj, hj]; rfl
  · rw [if_neg hj]

theorem print_loop (w : Word) :
    ∀ (d q : ℕ), q + d = w.length → ∀ (C : Config (mk 1 s t (skipT s t))),
      C.q.val = 1 → C.head 0 = (q : ℤ) → (∀ j, C.cells 0 j = inputCells s w j) →
      ∃ D : Config (mk 1 s t (skipT s t)), iterCfg d C = some D ∧ stepCfg D = none ∧
        D.revOutput = (w.drop q).reverse ++ C.revOutput := by
  intro d
  induction d with
  | zero =>
    intro q hq C hst hhead hcells
    refine ⟨C, rfl, ?_, by rw [show q = w.length by omega]; simp⟩
    have hz : rd C 0 = 0 := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact cell_blank (by omega)
    simp only [stepCfg, skipT, if_neg (show ¬ C.q.val = 0 by omega), if_pos hz]
  | succ d ih =>
    intro q hq C hst hhead hcells
    have hlt : q < w.length := by omega
    have hcell : rd C 0 = sym s (w[q]'hlt) := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact (cell_bit hlt).1
    have hne : rd C 0 ≠ 0 := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact (cell_bit hlt).2
    have hbit : decide (rd C 0 = sym s true) = (w[q]'hlt) := by
      rw [hcell]
      cases hb : w[q]'hlt <;>
        simp [sym, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega),
          Nat.mod_eq_of_lt (show 2 < s+3 by omega)]
    have hstep : stepCfg C = some
        { q := 1
          head := fun k => if k = 0 then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := (w[q]'hlt) :: C.revOutput } := by
      simp only [stepCfg, skipT, if_neg (show ¬ C.q.val = 0 by omega), if_neg hne, hbit]
      refine congrArg some (cfg_ext (by simp [Fin.ext_iff]) ?_ rfl rfl)
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    obtain ⟨D, hD, hhalt, hout⟩ := ih (q+1) (by omega)
      { q := 1
        head := fun k => if k = 0 then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := (w[q]'hlt) :: C.revOutput } (by simp)
      (by show (if (0 : Fin (t+1)) = 0 then C.head 0 + 1 else C.head 0) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show (if j = C.head 0 then rd C 0 else C.cells 0 j) = inputCells s w j
        rw [keep_step C 0 j]; exact hcells j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_⟩
    rw [hout]
    have hdq : w.drop q = (w[q]'hlt) :: w.drop (q+1) := List.drop_eq_getElem_cons hlt
    rw [hdq, List.reverse_cons, List.append_assoc]
    rfl

theorem print_past (w : Word) {q : ℕ} (hq : w.length ≤ q) (C : Config (mk 1 s t (skipT s t)))
    (hst : C.q.val = 1) (hhead : C.head 0 = (q : ℤ))
    (hcells : ∀ j, C.cells 0 j = inputCells s w j) : stepCfg C = none := by
  have hz : rd C 0 = 0 := by
    rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
    exact cell_blank hq
  simp only [stepCfg, skipT, if_neg (show ¬ C.q.val = 0 by omega), if_pos hz]

/-- The skipping phase: `runLen w + 1` steps put the head just past the header. -/
theorem skip_loop (w : Word) :
    ∀ (d p : ℕ), p + d = runLen w → ∀ (C : Config (mk 1 s t (skipT s t))),
      C.q.val = 0 → C.head 0 = (p : ℤ) → (∀ j, C.cells 0 j = inputCells s w j) →
      ∃ D : Config (mk 1 s t (skipT s t)), iterCfg (d+1) C = some D ∧ D.q.val = 1 ∧
        D.head 0 = ((runLen w + 1 : ℕ) : ℤ) ∧ (∀ j, D.cells 0 j = inputCells s w j) ∧
        D.revOutput = C.revOutput := by
  intro d
  induction d with
  | zero =>
    intro p hp C hst hhead hcells
    have hz : rd C 0 ≠ sym s true := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells,
        show ((p : ℤ)) = ((runLen w : ℕ) : ℤ) by exact_mod_cast (by omega : p = runLen w)]
      exact cell_not_true w
    refine ⟨{ q := 1
              head := fun k => if k = 0 then C.head k + 1 else C.head k
              cells := fun k j => if j = C.head k then rd C k else C.cells k j
              revOutput := C.revOutput }, ?_, by simp, ?_, ?_, rfl⟩
    · simp only [iterCfg, stepCfg, skipT, if_pos hst, if_neg hz, Option.bind_some]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    · show (if (0 : Fin (t+1)) = 0 then C.head 0 + 1 else C.head 0) = _
      rw [if_pos rfl, hhead, show p = runLen w by omega]
      push_cast
      ring
    · intro j
      show (if j = C.head 0 then rd C 0 else C.cells 0 j) = inputCells s w j
      rw [keep_step C 0 j]; exact hcells j
  | succ d ih =>
    intro p hp C hst hhead hcells
    have heq : rd C 0 = sym s true := by
      rw [show rd C 0 = C.cells 0 (C.head 0) from rfl, hhead, hcells]
      exact cell_true (show p < runLen w by omega)
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = 0 then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := C.revOutput } := by
      simp only [stepCfg, skipT, if_pos hst, if_pos heq]
      refine congrArg some (cfg_ext (by simp [Fin.ext_iff]) ?_ rfl rfl)
      funext k
      by_cases hk : k = 0 <;> simp [hk]
    obtain ⟨D, hD, h1, h2, h3, h4⟩ := ih (p+1) (by omega)
      { q := 0
        head := fun k => if k = 0 then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput } (by simp)
      (by show (if (0 : Fin (t+1)) = 0 then C.head 0 + 1 else C.head 0) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show (if j = C.head 0 then rd C 0 else C.cells 0 j) = inputCells s w j
        rw [keep_step C 0 j]; exact hcells j)
    exact ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, h1, h2, h3, h4⟩

theorem fp_skip_header : FP (fun w => w.drop (runLen w + 1)) := by
  refine ⟨mk 1 0 0 (skipT 0 0), 2, 1, fun w => ?_⟩
  obtain ⟨A, hA, hAq, hAhead, hAcells, hAout⟩ := skip_loop (s := 0) (t := 0) w (runLen w) 0
    (by omega) (initial (mk 1 0 0 (skipT 0 0)) w) (by simp [initial]) (by simp [initial])
    (fun j => inputCells_eq (mk 1 0 0 (skipT 0 0)) w j)
  have hsim : sim (mk 1 0 0 (skipT 0 0)) (w.length + 2) zeros
      (initial (mk 1 0 0 (skipT 0 0)) w) = some (w.drop (runLen w + 1)) := by
    by_cases hc : runLen w + 1 ≤ w.length
    · obtain ⟨D, hD, hhalt, hout⟩ := print_loop (s := 0) (t := 0) w (w.length - (runLen w + 1))
        (runLen w + 1) (by omega) A hAq (by rw [hAhead]) hAcells
      have hstep : iterCfg ((runLen w + 1) + (w.length - (runLen w + 1)))
          (initial (mk 1 0 0 (skipT 0 0)) w) = some D := iterCfg_add _ _ _ _ _ hA hD
      have hfin := sim_of_iter (mk 1 0 0 (skipT 0 0)) _ _ D hstep 1 _ (sim_halt hhalt 0)
      rw [hout, hAout] at hfin
      simp only [initial, List.append_nil, List.reverse_reverse] at hfin
      have : (runLen w + 1) + (w.length - (runLen w + 1)) + 1 ≤ w.length + 2 := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le this
      rw [he]
      exact sim_mono _ _ _ _ hfin e
    · have hrl : runLen w = w.length := by
        have := runLen_le w
        omega
      have hhalt := print_past (s := 0) (t := 0) w (q := runLen w + 1) (by omega) A hAq
        (by rw [hAhead]) hAcells
      have hfin := sim_of_iter (mk 1 0 0 (skipT 0 0)) _ _ A hA 1 _ (sim_halt hhalt 0)
      rw [hAout] at hfin
      simp only [initial, List.reverse_nil] at hfin
      rw [show w.drop (runLen w + 1) = [] by rw [hrl]; simp]
      have : runLen w + 1 + 1 ≤ w.length + 2 := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le this
      rw [he]
      exact sim_mono _ _ _ _ hfin e
  have hfuel : w.length + 2 ≤ polyBound 2 1 w.length := by
    simp only [polyBound, pow_one]
    omega
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hsim extra

end AtlasTMScan

/-! ===== Solutions.Atlas_tm_walk ===== -/

/-! # Walking and printing a work tape

`walkT a g` advances tape `a`'s head once per nonblank cell of the gauge `g`;
`printT a` prints the word written on tape `a` from its head onwards. Together
they let a later stage start reading a recorded output at a measured offset. -/

namespace AtlasTMWalk
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMScan

variable {s t : ℕ}

/-! ## Advancing a head along a gauge -/

def walkT (s t : ℕ) (a g : Fin (t+1)) : Tbl 0 s t := fun _ reads _ =>
  if reads g = 0 then .halt
  else .step 0 reads (fun k => if k = a ∨ k = g then .right else .stay) none

theorem walk_loop (a g : Fin (t+1)) (hag : a ≠ g) (m : ℕ) :
    ∀ (n p : ℕ), p + n = m → ∀ (C : Config (mk 0 s t (walkT s t a g))),
      C.head g = (p : ℤ) → (∀ j, (C.cells g j = 0 ↔ ¬ (0 ≤ j ∧ j < m))) →
      ∃ D : Config (mk 0 s t (walkT s t a g)), iterCfg n C = some D ∧ stepCfg D = none ∧
        D.head a = C.head a + (n : ℤ) ∧ D.revOutput = C.revOutput ∧
        (∀ k j, D.cells k j = C.cells k j) := by
  intro n
  induction n with
  | zero =>
    intro p hp C hhead hgauge
    refine ⟨C, rfl, ?_, by push_cast; ring, rfl, fun _ _ => rfl⟩
    have hz : rd C g = 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead, hgauge]
      all_goals (intro hc; have h1 := hc.2; push_cast at h1; omega)
    simp only [stepCfg, walkT, if_pos hz]
  | succ n ih =>
    intro p hp C hhead hgauge
    have hne : rd C g ≠ 0 := by
      rw [show rd C g = C.cells g (C.head g) from rfl, hhead]
      intro hz
      exact (hgauge (p : ℤ)).mp hz ⟨by positivity, by push_cast; omega⟩
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = a ∨ k = g then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := C.revOutput } := by
      simp only [stepCfg, walkT, if_neg hne]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = a ∨ k = g <;> simp [hk]
    obtain ⟨D, hD, hhalt, hha, hout, hcells⟩ := ih (p+1) (by omega)
      { q := 0
        head := fun k => if k = a ∨ k = g then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := C.revOutput }
      (by show (if g = a ∨ g = g then C.head g + 1 else C.head g) = _
          rw [if_pos (Or.inr rfl), hhead]; push_cast; ring)
      (fun j => by
        show ((if j = C.head g then rd C g else C.cells g j) = 0 ↔ _)
        rw [keep_step C g j]; exact hgauge j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_, hout, ?_⟩
    · rw [hha]
      show (if a = a ∨ a = g then C.head a + 1 else C.head a) + (n : ℤ) = _
      rw [if_pos (Or.inl rfl)]
      push_cast
      ring
    · intro k j
      rw [hcells k j]
      exact keep_step C k j

/-! ## Printing a work tape from its head -/

def printT (s t : ℕ) (a : Fin (t+1)) : Tbl 0 s t := fun _ reads _ =>
  if reads a = 0 then .halt
  else .step 0 reads (fun k => if k = a then .right else .stay)
         (some (decide (reads a = sym s true)))

theorem printTape_loop (a : Fin (t+1)) (v : Word) :
    ∀ (d q : ℕ), q + d = v.length → ∀ (C : Config (mk 0 s t (printT s t a))),
      C.head a = (q : ℤ) → (∀ j, C.cells a j = inputCells s v j) →
      ∃ D : Config (mk 0 s t (printT s t a)), iterCfg d C = some D ∧ stepCfg D = none ∧
        D.revOutput = (v.drop q).reverse ++ C.revOutput := by
  intro d
  induction d with
  | zero =>
    intro q hq C hhead hcells
    refine ⟨C, rfl, ?_, by rw [show q = v.length by omega]; simp⟩
    have hz : rd C a = 0 := by
      rw [show rd C a = C.cells a (C.head a) from rfl, hhead, hcells]
      exact cell_blank (by omega)
    simp only [stepCfg, printT, if_pos hz]
  | succ d ih =>
    intro q hq C hhead hcells
    have hlt : q < v.length := by omega
    have hcell : rd C a = sym s (v[q]'hlt) := by
      rw [show rd C a = C.cells a (C.head a) from rfl, hhead, hcells]
      exact (cell_bit hlt).1
    have hne : rd C a ≠ 0 := by
      rw [show rd C a = C.cells a (C.head a) from rfl, hhead, hcells]
      exact (cell_bit hlt).2
    have hbit : decide (rd C a = sym s true) = (v[q]'hlt) := by
      rw [hcell]
      cases hb : v[q]'hlt <;>
        simp [sym, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < s+3 by omega),
          Nat.mod_eq_of_lt (show 2 < s+3 by omega)]
    have hstep : stepCfg C = some
        { q := 0
          head := fun k => if k = a then C.head k + 1 else C.head k
          cells := fun k j => if j = C.head k then rd C k else C.cells k j
          revOutput := (v[q]'hlt) :: C.revOutput } := by
      simp only [stepCfg, printT, if_neg hne, hbit]
      refine congrArg some (cfg_ext rfl ?_ rfl rfl)
      funext k
      by_cases hk : k = a <;> simp [hk]
    obtain ⟨D, hD, hhalt, hout⟩ := ih (q+1) (by omega)
      { q := 0
        head := fun k => if k = a then C.head k + 1 else C.head k
        cells := fun k j => if j = C.head k then rd C k else C.cells k j
        revOutput := (v[q]'hlt) :: C.revOutput }
      (by show (if a = a then C.head a + 1 else C.head a) = _
          rw [if_pos rfl, hhead]; push_cast; ring)
      (fun j => by
        show (if j = C.head a then rd C a else C.cells a j) = inputCells s v j
        rw [keep_step C a j]; exact hcells j)
    refine ⟨D, by simp only [iterCfg, hstep, Option.bind_some]; exact hD, hhalt, ?_⟩
    rw [hout]
    have hdq : v.drop q = (v[q]'hlt) :: v.drop (q+1) := List.drop_eq_getElem_cons hlt
    rw [hdq, List.reverse_cons, List.append_assoc]
    rfl

theorem printTape_past (a : Fin (t+1)) (v : Word) {q : ℕ} (hq : v.length ≤ q)
    (C : Config (mk 0 s t (printT s t a))) (hhead : C.head a = (q : ℤ))
    (hcells : ∀ j, C.cells a j = inputCells s v j) : stepCfg C = none := by
  have hz : rd C a = 0 := by
    rw [show rd C a = C.cells a (C.head a) from rfl, hhead, hcells]
    exact cell_blank hq
  simp only [stepCfg, printT, if_pos hz]

end AtlasTMWalk

/-! ===== Solutions.Atlas_fp_gauge ===== -/

/-! # Polynomial length bounds are constructible

With length-multiplication available, every polynomial `B*(n+1)^k` can be laid
down in unary by an FP function: `fp_polyBound`. This is what lets a machine
allocate a clock or a scratch region whose length is its own time bound. -/

namespace AtlasFPGauge
open Atlas500.B AtlasTMSeq AtlasTMWalk AtlasTMEmit AtlasFPMul AtlasFPPack AtlasFPConcat

/-- The identity is FP: print tape 0 from the left. -/
theorem fp_id : FP (fun w : Word => w) := by
  refine ⟨mk 0 0 0 (printT 0 0 0), 1, 1, fun w => ?_⟩
  obtain ⟨D, hD, hhalt, hout⟩ := printTape_loop (s := 0) (t := 0) 0 w w.length 0 (by omega)
    (initial (mk 0 0 0 (printT 0 0 0)) w) (by simp [initial])
    (fun j => inputCells_eq (mk 0 0 0 (printT 0 0 0)) w j)
  have hsim := sim_of_iter (mk 0 0 0 (printT 0 0 0)) w.length _ D hD 1 _ (sim_halt hhalt 0)
  rw [hout] at hsim
  simp only [List.drop_zero, List.append_nil, List.reverse_reverse, initial] at hsim
  have hfuel : w.length + 1 ≤ polyBound 1 1 w.length := by
    simp only [polyBound, pow_one, one_mul]; omega
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hsim extra

/-- `unary (|w| + 1)`. -/
theorem fp_len_succ : FP (fun w : Word => unary (w.length + 1)) := by
  have h := fp_concat (fun w => unary w.length) (fun _ => [true])
    (fp_unary_len _ fp_id) (fp_const [true])
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  show unary w.length ++ [true] = unary (w.length + 1)
  simp [unary, List.replicate_succ']

/-- Every power of `|w| + 1` is constructible in unary. -/
theorem fp_pow_gauge (k : ℕ) : FP (fun w : Word => unary ((w.length + 1) ^ k)) := by
  induction k with
  | zero =>
    have h := fp_const [true]
    refine Eq.mp (congrArg FP (funext fun w => ?_)) h
    show [true] = unary ((w.length + 1) ^ 0)
    simp [unary]
  | succ k ih =>
    have h := fp_unary_mul (fun w => unary ((w.length + 1) ^ k)) (fun w => unary (w.length + 1))
      ih fp_len_succ
    refine Eq.mp (congrArg FP (funext fun w => ?_)) h
    show unary ((unary ((w.length + 1) ^ k)).length * (unary (w.length + 1)).length) = _
    simp only [unary, List.length_replicate]
    rw [pow_succ]

/-- **Every polynomial time bound can be written down in unary.** -/
theorem fp_polyBound (B k : ℕ) : FP (fun w : Word => unary (polyBound B k w.length)) := by
  have h := fp_unary_mul (fun _ => unary B) (fun w => unary ((w.length + 1) ^ k))
    (fp_const _) (fp_pow_gauge k)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  show unary ((unary B).length * (unary ((w.length + 1) ^ k)).length) = _
  simp only [unary, List.length_replicate, polyBound]

/-- Unary addition, for completeness. -/
theorem fp_unary_add (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary ((f w).length + (h w).length)) := by
  have hc := fp_concat (fun w => unary (f w).length) (fun w => unary (h w).length)
    (fp_unary_len _ hf) (fp_unary_len _ hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hc
  show unary (f w).length ++ unary (h w).length = _
  rw [unary, unary, unary, ← List.replicate_add]

end AtlasFPGauge

/-! ===== Solutions.Atlas_fp_drop_len ===== -/

/-! # Dropping a measured prefix of an output

The dual of clipping: `FP f → FP h → FP (fun w => (f w).drop (h w).length)`.
The first machine's output is *recorded* on a tape, the second's is *tallied* on
a gauge, the record head is walked forward once per gauge cell, and the rest of
the record tape is printed. -/

namespace AtlasFPDropLen
open Atlas500.B AtlasTMSeq AtlasTMCopy AtlasTMGate AtlasTMTally AtlasTMRecord AtlasTMScan
open AtlasTMWalk

theorem fp_drop_len (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => (f w).drop (h w).length) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mh, Bh, kh, hhr⟩ := hh
  set s := max Mf.symbols Mh.symbols with hs
  set tf := Mf.tapes with htf
  set th := Mh.tapes with hth
  set t := tf + th + 3 with ht
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  set r : Fin (t+1) := ⟨tf+1, by omega⟩ with hrdef
  set σh : Fin (th+1) → Fin (t+1) := fun i => ⟨tf+2+i.val, by omega⟩ with hσh
  set τh : Fin (t+1) → Option (Fin (th+1)) :=
    fun k => if hk : tf+2 ≤ k.val ∧ k.val - (tf+2) < th+1 then some ⟨k.val - (tf+2), hk.2⟩ else none
    with hτhdef
  set g : Fin (t+1) := ⟨tf+th+3, by omega⟩ with hgdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτh : ∀ i, τh (σh i) = some i := by
    intro i
    have hc : tf+2 ≤ (σh i).val ∧ (σh i).val - (tf+2) < th+1 := by
      simp only [hσh]; exact ⟨by omega, by simp; omega⟩
    simp only [hτhdef, dif_pos hc]
    simp [hσh, Fin.ext_iff]
  have hτh' : ∀ k a, τh k = some a → σh a = k := by
    intro k a hk
    simp only [hτhdef] at hk
    split at hk
    · rename_i hc
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσh, Fin.ext_iff]
      omega
    · simp at hk
  have hrf : τf r = none := by
    simp only [hτfdef, hrdef]; rw [dif_neg (by simp)]
  have hgh : τh g = none := by
    simp only [hτhdef, hgdef]; rw [dif_neg (by simp; omega)]
  have hvals : ∀ i : Fin (tf+1), (σf i).val ≤ tf := fun i => by
    simp only [hσf]; have := i.isLt; omega
  have hvalsh : ∀ i : Fin (th+1), tf+2 ≤ (σh i).val ∧ (σh i).val ≤ tf+th+2 := fun i => by
    simp only [hσh]; have := i.isLt; omega
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hr0 : r ≠ 0 := by simp only [hrdef, Ne, Fin.ext_iff]; simp
  have hg0 : g ≠ 0 := by simp only [hgdef, Ne, Fin.ext_iff]; simp
  have hσh0ne : σh 0 ≠ 0 := by simp only [hσh, Ne, Fin.ext_iff]; simp
  have hrg : r ≠ g := by
    simp only [hrdef, hgdef, Ne, Fin.ext_iff]; simp; omega
  have hrσh0 : r ≠ σh 0 := by
    simp only [hrdef, hσh, Ne, Fin.ext_iff]; simp
  have hgσh0 : g ≠ σh 0 := by
    simp only [hgdef, hσh, Ne, Fin.ext_iff]; simp; omega
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  have hσhne0 : ∀ i : Fin (th+1), σh i ≠ 0 := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp at hv
  have hσhnesh0 : ∀ i : Fin (th+1), i ≠ 0 → σh i ≠ σh 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp only [Fin.val_zero]
    omega
  have hσfr : ∀ i, σf i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hrdef] at hv
    have := i.isLt; omega
  have hσfσh : ∀ (i : Fin (tf+1)) (j : Fin (th+1)), σf i ≠ σh j := by
    intro i j hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hσh] at hv
    have := i.isLt; omega
  have hσfg : ∀ i, σf i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hgdef] at hv
    have := i.isLt; omega
  have hσhg : ∀ i, σh i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hgdef] at hv
    have := i.isLt; omega
  have hσhr : ∀ i, σh i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hrdef] at hv
    omega
  -- the stages
  set Trec : Tbl Mf.states s t :=
    recordT (remapT σf τf (liftSymT (le_max_left Mf.symbols Mh.symbols) Mf.table)) r with hTrec
  set Ttal : Tbl Mh.states s t :=
    tallyT (remapT σh τh (liftSymT (le_max_right Mf.symbols Mh.symbols) Mh.table)) g with hTtal
  set I1 : Tbl (2+1+Mf.states) s t := seqT (copyT s t (σh 0)) Trec with hI1
  set I2 : Tbl (2+1+Mf.states+1+2) s t := seqT I1 (rewindT s t r) with hI2
  set I3 : Tbl (2+1+Mf.states+1+2+1+Mh.states) s t := seqT I2 Ttal with hI3
  set I4 : Tbl (2+1+Mf.states+1+2+1+Mh.states+1+2) s t := seqT I3 (rewindT s t g) with hI4
  set I5 : Tbl (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t := seqT I4 (walkT s t r g) with hI5
  refine ⟨mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0+1+0) s t (seqT I5 (printT s t r)),
    3*Bf + 3*Bh + 16, max (max kf kh) 1, fun w => ?_⟩
  -- stage 1: copy the input onto the second machine's input tape
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hσh0ne w
  -- stage 2: record the first machine's output
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hheadf, hcellsf, hfrf, hlenf⟩ :=
    record_foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mh.symbols) hτf hτf' hrf
      ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by show c₀.head (σf i) = 0; rw [hhead₀])
      (fun j => by show c₀.cells (σf 0) j = inputCells s w j; rw [hσf0]; exact hcell0 j)
      (fun i hi j => by
        show c₀.cells (σf i) j = 0
        rw [hother (σf i) (hσfne0 i hi) (hσfσh i 0) j]
        exact initial_cells_zero _ w (hσfne0 i hi) j)
      (by show c₀.head r = 0; rw [hhead₀])
      (fun j => by
        show c₀.cells r j = 0
        rw [hother r hr0 hrσh0 j]
        exact initial_cells_zero _ w hr0 j)
  -- stage 3: rewind the record head
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, hheadr', hcellsr⟩ :=
    rewind_run (s := s) r (f w).length (f w).length (le_refl _)
      ⟨0, Df.head, Df.cells, []⟩ rfl (by show Df.head r = _; rw [hheadf])
      (fun j => by
        show (Df.cells r j = 0 ↔ _)
        rw [hcellsf j]
        exact inputCells_gauge (f w) j)
  -- what stages 2 and 3 leave outside the first machine's block
  have hfroz23 : ∀ (k : Fin (t+1)), (∀ i, σf i ≠ k) → k ≠ r →
      Dr.head k = c₀.head k ∧ ∀ j, Dr.cells k j = c₀.cells k j := by
    intro k hk hkr
    obtain ⟨h1, h2⟩ := hfrf k hk hkr
    exact ⟨by rw [hheadr' k hkr]; exact h1, fun j => by rw [hcellsr k j]; exact h2 j⟩
  -- stage 4: tally the second machine's output on the gauge
  obtain ⟨nh, Dh, hnh, hDh, hhalth, houth, hheadh, hgaugeh, hfrh, hlenh⟩ :=
    tally_foreign_run (M := Mh) (fM := h) hhr (le_max_right Mf.symbols Mh.symbols) hτh hτh' hgh
      ⟨0, Dr.head, Dr.cells, []⟩ w rfl rfl
      (fun i => by
        show Dr.head (σh i) = 0
        rw [(hfroz23 (σh i) (fun j => hσfσh j i) (hσhr i)).1, hhead₀])
      (fun j => by
        show Dr.cells (σh 0) j = inputCells s w j
        rw [(hfroz23 (σh 0) (fun j => hσfσh j 0) (hσhr 0)).2 j]
        exact hcellsp j)
      (fun i hi j => by
        show Dr.cells (σh i) j = 0
        rw [(hfroz23 (σh i) (fun j => hσfσh j i) (hσhr i)).2 j,
          hother (σh i) (hσhne0 i) (hσhnesh0 i hi) j]
        exact initial_cells_zero _ w (hσhne0 i) j)
      (by
        show Dr.head g = 0
        rw [(hfroz23 g (fun i => hσfg i) (fun hc => hrg hc.symm)).1, hhead₀])
      (fun j => by
        show Dr.cells g j = 0
        rw [(hfroz23 g (fun i => hσfg i) (fun hc => hrg hc.symm)).2 j, hother g hg0 hgσh0 j]
        exact initial_cells_zero _ w hg0 j)
  -- stage 5: rewind the gauge head
  obtain ⟨Dg, hDg, hhaltg, hheadg, houtg, hheadg', hcellsg⟩ :=
    rewind_run (s := s) g (h w).length (h w).length (le_refl _)
      ⟨0, Dh.head, Dh.cells, []⟩ rfl (by show Dh.head g = _; rw [hheadh]) hgaugeh
  -- the record tape, after stages 4 and 5
  have hrecord : Dg.head r = 0 ∧ ∀ j, Dg.cells r j = inputCells s (f w) j := by
    obtain ⟨h1, h2⟩ := hfrh r (fun i => hσhr i) hrg
    constructor
    · rw [hheadg' r (fun hc => hrg hc), h1]
      show Dr.head r = 0
      exact hheadr
    · intro j
      rw [hcellsg r j, h2 j]
      show Dr.cells r j = inputCells s (f w) j
      rw [hcellsr r j]
      exact hcellsf j
  -- stage 6: walk the record head forward, once per gauge cell
  obtain ⟨Dw, hDw, hhaltw, hheadw, houtw, hcellsw⟩ :=
    walk_loop (s := s) r g hrg (h w).length (h w).length 0 (by omega)
      ⟨0, Dg.head, Dg.cells, []⟩ (by show Dg.head g = _; rw [hheadg]; rfl)
      (fun j => by
        show (Dg.cells g j = 0 ↔ _)
        rw [hcellsg g j]
        exact hgaugeh j)
  -- stage 7: print the rest of the record tape
  have hwrecord : Dw.head r = ((h w).length : ℤ) ∧ ∀ j, Dw.cells r j = inputCells s (f w) j := by
    constructor
    · rw [hheadw]
      show Dg.head r + ((h w).length : ℤ) = _
      rw [hrecord.1]
      ring
    · intro j
      rw [hcellsw r j]
      exact hrecord.2 j
  have hsimp : sim (mk 0 s t (printT s t r)) ((f w).length + 2) zeros
      (⟨0, Dw.head, Dw.cells, []⟩ : Config (mk 0 s t (printT s t r)))
      = some ((f w).drop (h w).length) := by
    by_cases hc : (h w).length ≤ (f w).length
    · obtain ⟨D, hD, hhalt, hout⟩ := printTape_loop (s := s) r (f w)
        ((f w).length - (h w).length) (h w).length (by omega) ⟨0, Dw.head, Dw.cells, []⟩
        (by show Dw.head r = _; exact hwrecord.1) (fun j => hwrecord.2 j)
      have hfin := sim_of_iter (mk 0 s t (printT s t r)) _ _ D hD 1 _ (sim_halt hhalt 0)
      rw [hout] at hfin
      simp only [List.append_nil, List.reverse_reverse] at hfin
      have hle : (f w).length - (h w).length + 1 ≤ (f w).length + 2 := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
      rw [he]
      exact sim_mono _ _ _ _ hfin e
    · have hhalt := printTape_past (s := s) r (f w) (q := (h w).length) (by omega)
        ⟨0, Dw.head, Dw.cells, []⟩ (by show Dw.head r = _; exact hwrecord.1) (fun j => hwrecord.2 j)
      have hfin := sim_halt (M := mk 0 s t (printT s t r)) hhalt ((f w).length + 1)
      rw [show ((f w).drop (h w).length) = [] by
        refine List.drop_eq_nil_of_le (by omega)]
      simpa using hfin
  -- chaining the six handovers
  have hinit1 : (initial (mk (2+1+Mf.states) s t I1) w)
      = lift₁ (T₂ := Trec) (initial (mk 2 s t (copyT s t (σh 0))) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (2*w.length+2+1+nf) (initial (mk (2+1+Mf.states) s t I1) w)
      = some (lift₂ (T₁ := copyT s t (σh 0)) Df) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := Trec) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Trec) c₀)
        = some (lift₂ (T₁ := copyT s t (σh 0))
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mf.states s t Trec))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t (σh 0)) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (2+1+Mf.states+1+2) s t I2) w)
      = lift₁ (T₂ := rewindT s t r) (initial (mk (2+1+Mf.states) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun2 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2))
      (initial (mk (2+1+Mf.states+1+2) s t I2) w) = some (lift₂ (T₁ := I1) Dr) := by
    rw [hinit2]
    have h1 := iter_lift₁ (T₂ := rewindT s t r) _ _ _ hrun1
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t r) (lift₂ (T₁ := copyT s t (σh 0)) Df))
        = some (lift₂ (T₁ := I1) (⟨0, Df.head, Df.cells, []⟩ :
            Config (mk 2 s t (rewindT s t r)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := copyT s t (σh 0)) Df) = none from halted_lift₂ hhaltf,
        Option.bind_some]
      rw [show (lift₂ (T₁ := copyT s t (σh 0)) Df).revOutput = [] from houtf]
      rfl
    have h3 := iter_lift₂ (T₁ := I1) ((f w).length+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit3 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w)
      = lift₁ (T₂ := Ttal) (initial (mk (2+1+Mf.states+1+2) s t I2) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun3 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh)
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w) = some (lift₂ (T₁ := I2) Dh) := by
    rw [hinit3]
    have h1 := iter_lift₁ (T₂ := Ttal) _ _ _ hrun2
    have h2 : iterCfg 1 (lift₁ (T₂ := Ttal) (lift₂ (T₁ := I1) Dr))
        = some (lift₂ (T₁ := I2) (⟨0, Dr.head, Dr.cells, []⟩ :
            Config (mk Mh.states s t Ttal))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I1) Dr) = none from halted_lift₂ hhaltr, Option.bind_some]
      rw [show (lift₂ (T₁ := I1) Dr).revOutput = [] from houtr]
      rfl
    have h3 := iter_lift₂ (T₁ := I2) nh _ Dh hDh
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit4 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      = lift₁ (T₂ := rewindT s t g) (initial (mk (2+1+Mf.states+1+2+1+Mh.states) s t I3) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun4 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2))
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w)
      = some (lift₂ (T₁ := I3) Dg) := by
    rw [hinit4]
    have h1 := iter_lift₁ (T₂ := rewindT s t g) _ _ _ hrun3
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t g) (lift₂ (T₁ := I2) Dh))
        = some (lift₂ (T₁ := I3) (⟨0, Dh.head, Dh.cells, []⟩ :
            Config (mk 2 s t (rewindT s t g)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I2) Dh) = none from halted_lift₂ hhalth, Option.bind_some]
      rw [show (lift₂ (T₁ := I2) Dh).revOutput = [] from houth]
      rfl
    have h3 := iter_lift₂ (T₁ := I3) ((h w).length+2) _ Dg hDg
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit5 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t I5) w)
      = lift₁ (T₂ := walkT s t r g)
          (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2) s t I4) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun5 : iterCfg (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1
      +(h w).length) (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t I5) w)
      = some (lift₂ (T₁ := I4) Dw) := by
    rw [hinit5]
    have h1 := iter_lift₁ (T₂ := walkT s t r g) _ _ _ hrun4
    have h2 : iterCfg 1 (lift₁ (T₂ := walkT s t r g) (lift₂ (T₁ := I3) Dg))
        = some (lift₂ (T₁ := I4) (⟨0, Dg.head, Dg.cells, []⟩ :
            Config (mk 0 s t (walkT s t r g)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I3) Dg) = none from halted_lift₂ hhaltg, Option.bind_some]
      rw [show (lift₂ (T₁ := I3) Dg).revOutput = [] from houtg]
      rfl
    have h3 := iter_lift₂ (T₁ := I4) ((h w).length) _ Dw hDw
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit6 : (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0+1+0) s t
      (seqT I5 (printT s t r))) w)
      = lift₁ (T₂ := printT s t r)
          (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t I5) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I5) (T₂ := printT s t r)
      (initial (mk (2+1+Mf.states+1+2+1+Mh.states+1+2+1+0) s t I5) w)
      (2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1+(h w).length)
      (lift₂ Dw) hrun5 (halted_lift₂ hhaltw) ((f w).length + 2)
      ((f w).drop (h w).length) hsimp
  rw [← hinit6] at hfinal
  rw [show (lift₂ (T₁ := I4) Dw).revOutput.reverse = [] by
    rw [show (lift₂ (T₁ := I4) Dw).revOutput = [] by
      show Dw.revOutput = []
      rw [houtw]]
    rfl, List.nil_append] at hfinal
  -- the clock
  have hfuel : 2*w.length+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1+(h w).length+1
      +((f w).length + 2) ≤ polyBound (3*Bf + 3*Bh + 16) (max (max kf kh) 1) w.length := by
    set n := w.length with hn
    set K := max (max kf kh) 1 with hK
    have h1 : (n+1)^kf ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (n+1)^kh ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n + 1 ≤ (n+1)^K := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (n+1)^kf := hnf
    have hnh' : nh ≤ Bh * (n+1)^kh := hnh
    have hfl : (f w).length ≤ nf := hlenf
    have hhl : (h w).length ≤ nh := hlenh
    simp only [polyBound]
    calc 2*n+2+1+nf+1+((f w).length+2)+1+nh+1+((h w).length+2)+1+(h w).length+1
          +((f w).length + 2)
        ≤ 16*(n+1) + 3*nf + 3*nh := by omega
      _ ≤ 16*(n+1)^K + 3*(Bf*(n+1)^K) + 3*(Bh*(n+1)^K) := by
          have e1 := Nat.mul_le_mul_left Bf h1
          have e2 := Nat.mul_le_mul_left Bh h2
          have e3 := Nat.mul_le_mul_left 16 h3
          omega
      _ = (3*Bf + 3*Bh + 16) * (n+1)^K := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPDropLen

/-! ===== Solutions.Atlas_fp_clip ===== -/

/-! # `FP` is closed under clipping an output to the input's width

`clip v m` is `v` cut or padded with `false` to exactly `m` bits. One machine
copies its input to a spare tape, runs the machine for `f` with its printing
gated by that copy, and then pads with `false` for every cell of the copy that
is left. The copy is the gauge: it is nonblank in exactly the positions
`0, …, |w|-1`. -/

namespace AtlasFPClip
open Atlas500.B AtlasTMSeq AtlasTMCopy AtlasTMGate AtlasTMPad

def clip (v : Word) (m : ℕ) : Word := v.take m ++ List.replicate (m - v.length) false

theorem fp_clip (f : Word → Word) (hf : FP f) : FP (fun w => clip (f w) w.length) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  set s := Mf.symbols with hs
  set tf := Mf.tapes with htf
  set t := tf + 1 with ht
  set spare : Fin (t+1) := ⟨tf+1, by omega⟩ with hspare
  have hspare0 : spare ≠ 0 := by
    simp only [hspare, Ne, Fin.ext_iff]
    simp
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if h : k.val < tf+1 then some ⟨k.val, h⟩ else none with hτfdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hgnone : τf spare = none := by
    simp only [hτfdef, hspare]
    rw [dif_neg (by simp)]
  have hσfne : ∀ i, σf i ≠ spare := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hspare] at hv
    have := i.isLt
    omega
  set Tf : Tbl Mf.states s t := gateT (remapT σf τf (liftSymT (le_refl Mf.symbols) Mf.table)) spare
    with hTf
  set I : Tbl (2+1+Mf.states) s t := seqT (copyT s t spare) Tf with hI
  refine ⟨mk (2+1+Mf.states+1+0) s t (seqT I (padT s t spare)), Bf + 6, kf + 1, fun w => ?_⟩
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hspare0 w
  have hinit₁ : (initial (mk (2+1+Mf.states) s t I) w)
      = lift₁ (T₂ := Tf) (initial (mk 2 s t (copyT s t spare)) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hinit₂ : (initial (mk (2+1+Mf.states+1+0) s t (seqT I (padT s t spare))) w)
      = lift₁ (T₂ := padT s t spare) (initial (mk (2+1+Mf.states) s t I) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  -- stage 1: the gated machine for `f`
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, -, hheadf, hgaugef⟩ :=
    gated_foreign_run (M := Mf) (fM := f) hfr (le_refl Mf.symbols) hτf hτf' hgnone
      w.length ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by show c₀.head (σf i) = 0; rw [hhead₀])
      (fun j => by
        show c₀.cells (σf 0) j = inputCells s w j
        rw [hσf0]; exact hcell0 j)
      (fun i hi j => by
        have h1 : σf i ≠ 0 := by
          intro hc
          refine hi (Fin.val_injective ?_)
          have hv := congrArg Fin.val hc
          simpa [hσf] using hv
        show c₀.cells (σf i) j = 0
        rw [hother (σf i) h1 (hσfne i) j, initial_cells_zero _ w h1 j])
      (by show c₀.head spare = 0; rw [hhead₀])
      (fun j => by
        show (c₀.cells spare j = 0 ↔ _)
        rw [hcellsp j]
        exact inputCells_gauge w j)
  -- stage 2: pad with `false` for every cell of the gauge that is left
  set p := min (f w).length w.length with hp
  obtain ⟨Dp, hDp, hhaltp, -, houtp, -, -, -⟩ :=
    pad_loop (s := s) spare w.length (w.length - p) p (by omega)
      ⟨0, Df.head, Df.cells, []⟩ (by show Df.head spare = _; rw [hheadf]) hgaugef
  have hsimp : sim (mk 0 s t (padT s t spare)) (w.length - p + 1) zeros
      (⟨0, Df.head, Df.cells, []⟩ : Config (mk 0 s t (padT s t spare)))
      = some (List.replicate (w.length - p) false) := by
    refine sim_of_iter _ (w.length - p) _ _ hDp 1 _ ?_
    have := sim_halt (M := mk 0 s t (padT s t spare)) hhaltp 0
    rw [this, houtp]
    simp
  -- the first two stages, as a run of the inner composite
  have hI_run : iterCfg (2*w.length+2+1+nf) (initial (mk (2+1+Mf.states) s t I) w)
      = some (lift₂ (T₁ := copyT s t spare) Df) := by
    rw [hinit₁]
    have h1 := iter_lift₁ (T₂ := Tf) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Tf) c₀)
        = some (lift₂ (T₁ := copyT s t spare)
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mf.states s t Tf))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t spare) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hfinal := seq_run (T₁ := I) (T₂ := padT s t spare)
      (initial (mk (2+1+Mf.states) s t I) w)
      (2*w.length+2+1+nf) (lift₂ Df) hI_run (halted_lift₂ hhaltf)
      (w.length - p + 1) (List.replicate (w.length - p) false) hsimp
  rw [← hinit₂] at hfinal
  have hout : (lift₂ (T₁ := copyT s t spare) Df).revOutput.reverse = (f w).take w.length := houtf
  rw [hout] at hfinal
  have hclip : (f w).take w.length ++ List.replicate (w.length - p) false
      = clip (f w) w.length := by
    simp only [clip, hp]
    congr 2
    omega
  rw [hclip] at hfinal
  have hfuel : 2*w.length+2+1+nf+1+(w.length - p + 1) ≤ polyBound (Bf + 6) (kf + 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(kf+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(kf+1) := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    have hps : w.length - p ≤ w.length := by omega
    simp only [polyBound]
    calc 2*w.length+2+1+nf+1+(w.length - p + 1) ≤ 6*(w.length+1) + nf := by omega
      _ ≤ 6*(w.length+1)^(kf+1) + Bf*(w.length+1)^kf := by
          have := Nat.mul_le_mul_left 6 h3
          omega
      _ ≤ 6*(w.length+1)^(kf+1) + Bf*(w.length+1)^(kf+1) := by
          have := Nat.mul_le_mul_left Bf h1
          omega
      _ = (Bf + 6) * (w.length+1)^(kf+1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPClip

/-! ===== Solutions.Atlas_fp_clip_len ===== -/

/-! # Clipping an output to another output's length

Five stages: copy the input onto the second machine's input tape, run that
machine with its printing *tallied* on a gauge tape instead of printed, rewind
the gauge head, run the first machine with its printing *gated* by the gauge,
and pad. The second machine's output length, which `FP` itself can never read,
is thereby available as a width. -/

namespace AtlasFPClipLen
open Atlas500.B AtlasTMSeq AtlasTMCopy AtlasTMGate AtlasTMPad AtlasTMTally AtlasFPClip

theorem fp_clip_len (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => clip (f w) (h w).length) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mh, Bh, kh, hhr⟩ := hh
  set s := max Mf.symbols Mh.symbols with hs
  set tf := Mf.tapes with htf
  set th := Mh.tapes with hth
  set t := tf + th + 2 with ht
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  set σh : Fin (th+1) → Fin (t+1) := fun i => ⟨tf+1+i.val, by omega⟩ with hσh
  set τh : Fin (t+1) → Option (Fin (th+1)) :=
    fun k => if hk : tf+1 ≤ k.val ∧ k.val - (tf+1) < th+1 then some ⟨k.val - (tf+1), hk.2⟩ else none
    with hτhdef
  set g : Fin (t+1) := ⟨tf+th+2, by omega⟩ with hgdef
  -- the two placements are partial inverses and miss the gauge tape
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτh : ∀ i, τh (σh i) = some i := by
    intro i
    have hc : tf+1 ≤ (σh i).val ∧ (σh i).val - (tf+1) < th+1 := by
      simp only [hσh]; exact ⟨by omega, by simp; omega⟩
    simp only [hτhdef, dif_pos hc]
    simp [hσh, Fin.ext_iff]
  have hτh' : ∀ k a, τh k = some a → σh a = k := by
    intro k a hk
    simp only [hτhdef] at hk
    split at hk
    · rename_i hc
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσh, Fin.ext_iff]
      omega
    · simp at hk
  have hgf : τf g = none := by
    simp only [hτfdef, hgdef]
    rw [dif_neg (by simp; omega)]
  have hgh : τh g = none := by
    simp only [hτhdef, hgdef]
    rw [dif_neg (by simp; omega)]
  have hσfg : ∀ i, σf i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hgdef] at hv
    have := i.isLt
    omega
  have hσhg : ∀ i, σh i ≠ g := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσh, hgdef] at hv
    have := i.isLt
    omega
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hσh0ne : σh 0 ≠ 0 := by
    simp only [hσh, Ne, Fin.ext_iff]
    simp
  have hg0 : g ≠ 0 := by
    simp only [hgdef, Ne, Fin.ext_iff]
    simp
  have hgσh0 : g ≠ σh 0 := by
    simp only [hgdef, hσh, Ne, Fin.ext_iff]
    simp
    omega
  have hσfh : ∀ i j, σf i ≠ σh j := by
    intro i j hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hσh] at hv
    have := i.isLt
    omega
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  have hσhne0 : ∀ i : Fin (th+1), i ≠ 0 → σh i ≠ σh 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simp only [hσh] at hv
    simp only [Fin.val_zero]
    omega
  -- the five stages
  set Th : Tbl Mh.states s t :=
    tallyT (remapT σh τh (liftSymT (le_max_right Mf.symbols Mh.symbols) Mh.table)) g with hTh
  set Tf : Tbl Mf.states s t :=
    gateT (remapT σf τf (liftSymT (le_max_left Mf.symbols Mh.symbols) Mf.table)) g with hTf
  set I1 : Tbl (2+1+Mh.states) s t := seqT (copyT s t (σh 0)) Th with hI1
  set I2 : Tbl (2+1+Mh.states+1+2) s t := seqT I1 (rewindT s t g) with hI2
  set I3 : Tbl (2+1+Mh.states+1+2+1+Mf.states) s t := seqT I2 Tf with hI3
  refine ⟨mk (2+1+Mh.states+1+2+1+Mf.states+1+0) s t (seqT I3 (padT s t g)),
    Bf + 3*Bh + 9, max kf kh + 1, fun w => ?_⟩
  -- stage 1: copy the input onto the second machine's input tape
  obtain ⟨c₀, hc₀, hhalt₀, hout₀, hhead₀, hcell0, hcellsp, hother⟩ :=
    copy_from_initial (s := s) (t := t) hσh0ne w
  -- stage 2: tally the second machine's output onto the gauge tape
  obtain ⟨nh, Dh, hnh, hDh, hhalth, houth, hheadh, hgaugeh, hfrh, hlenh⟩ :=
    tally_foreign_run (M := Mh) (fM := h) hhr (le_max_right Mf.symbols Mh.symbols) hτh hτh' hgh
      ⟨0, c₀.head, c₀.cells, []⟩ w rfl rfl
      (fun i => by show c₀.head (σh i) = 0; rw [hhead₀])
      (fun j => by show c₀.cells (σh 0) j = inputCells s w j; exact hcellsp j)
      (fun i hi j => by
        show c₀.cells (σh i) j = 0
        have hne0 : σh i ≠ 0 := by
          intro hc
          have hv := congrArg Fin.val hc
          simp only [hσh] at hv
          simp at hv
        rw [hother (σh i) hne0 (hσhne0 i hi) j]
        exact initial_cells_zero _ w hne0 j)
      (by show c₀.head g = 0; rw [hhead₀])
      (fun j => by
        show c₀.cells g j = 0
        rw [hother g hg0 hgσh0 j]
        exact initial_cells_zero _ w hg0 j)
  -- the gauge width
  set m := (h w).length with hm
  -- stage 3: rewind the gauge head to position 0
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, hheadr', hcellsr⟩ :=
    rewind_run (s := s) g m m (le_refl m) ⟨0, Dh.head, Dh.cells, []⟩ rfl
      (by show Dh.head g = _; rw [hheadh]) hgaugeh
  have hfrozen : ∀ (k : Fin (t+1)), (∀ i, σh i ≠ k) → k ≠ g →
      Dr.head k = c₀.head k ∧ ∀ j, Dr.cells k j = c₀.cells k j := by
    intro k hk hkg
    obtain ⟨h1, h2⟩ := hfrh k hk hkg
    exact ⟨by rw [hheadr' k hkg]; exact h1, fun j => by rw [hcellsr k j]; exact h2 j⟩
  -- stage 4: the first machine, printing only while the gauge lasts
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, -, hheadf, hgaugef⟩ :=
    gated_foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mh.symbols) hτf hτf' hgf
      m ⟨0, Dr.head, Dr.cells, []⟩ w rfl rfl
      (fun i => by
        show Dr.head (σf i) = 0
        rw [(hfrozen (σf i) (fun j hc => hσfh i j hc.symm) (hσfg i)).1, hhead₀])
      (fun j => by
        show Dr.cells (σf 0) j = inputCells s w j
        rw [(hfrozen (σf 0) (fun j hc => hσfh 0 j hc.symm) (hσfg 0)).2 j, hσf0]
        exact hcell0 j)
      (fun i hi j => by
        show Dr.cells (σf i) j = 0
        rw [(hfrozen (σf i) (fun j hc => hσfh i j hc.symm) (hσfg i)).2 j,
          hother (σf i) (hσfne0 i hi) (fun hc => hσfh i 0 hc) j]
        exact initial_cells_zero _ w (hσfne0 i hi) j)
      (by show Dr.head g = 0; exact hheadr)
      (fun j => by
        show (Dr.cells g j = 0 ↔ _)
        rw [hcellsr g j]
        exact hgaugeh j)
  -- stage 5: pad to the full width
  set p := min (f w).length m with hp
  obtain ⟨Dp, hDp, hhaltp, -, houtp, -, -, -⟩ :=
    pad_loop (s := s) g m (m - p) p (by omega) ⟨0, Df.head, Df.cells, []⟩
      (by show Df.head g = _; rw [hheadf]) hgaugef
  have hsimp : sim (mk 0 s t (padT s t g)) (m - p + 1) zeros
      (⟨0, Df.head, Df.cells, []⟩ : Config (mk 0 s t (padT s t g)))
      = some (List.replicate (m - p) false) := by
    refine sim_of_iter _ (m - p) _ _ hDp 1 _ ?_
    have hh := sim_halt (M := mk 0 s t (padT s t g)) hhaltp 0
    rw [hh, houtp]
    simp
  -- chaining the stages
  have hinit1 : (initial (mk (2+1+Mh.states) s t I1) w)
      = lift₁ (T₂ := Th) (initial (mk 2 s t (copyT s t (σh 0))) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (2*w.length+2+1+nh) (initial (mk (2+1+Mh.states) s t I1) w)
      = some (lift₂ (T₁ := copyT s t (σh 0)) Dh) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := Th) (2*w.length+2) _ c₀ hc₀
    have h2 : iterCfg 1 (lift₁ (T₂ := Th) c₀)
        = some (lift₂ (T₁ := copyT s t (σh 0))
            (⟨0, c₀.head, c₀.cells, []⟩ : Config (mk Mh.states s t Th))) := by
      simp only [iterCfg, step_lift₁, show stepCfg c₀ = none from hhalt₀, Option.bind_some]
      rw [hout₀]
    have h3 := iter_lift₂ (T₁ := copyT s t (σh 0)) nh _ Dh hDh
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (2+1+Mh.states+1+2) s t I2) w)
      = lift₁ (T₂ := rewindT s t g) (initial (mk (2+1+Mh.states) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun2 : iterCfg (2*w.length+2+1+nh+1+(m+2))
      (initial (mk (2+1+Mh.states+1+2) s t I2) w) = some (lift₂ (T₁ := I1) Dr) := by
    rw [hinit2]
    have h1 := iter_lift₁ (T₂ := rewindT s t g) _ _ _ hrun1
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t g) (lift₂ (T₁ := copyT s t (σh 0)) Dh))
        = some (lift₂ (T₁ := I1)
            (⟨0, Dh.head, Dh.cells, []⟩ : Config (mk 2 s t (rewindT s t g)))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := copyT s t (σh 0)) Dh) = none from halted_lift₂ hhalth,
        Option.bind_some]
      rw [show (lift₂ (T₁ := copyT s t (σh 0)) Dh).revOutput = [] from houth]
      rfl
    have h3 := iter_lift₂ (T₁ := I1) (m+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit3 : (initial (mk (2+1+Mh.states+1+2+1+Mf.states) s t I3) w)
      = lift₁ (T₂ := Tf) (initial (mk (2+1+Mh.states+1+2) s t I2) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun3 : iterCfg (2*w.length+2+1+nh+1+(m+2)+1+nf)
      (initial (mk (2+1+Mh.states+1+2+1+Mf.states) s t I3) w)
      = some (lift₂ (T₁ := I2) Df) := by
    rw [hinit3]
    have h1 := iter_lift₁ (T₂ := Tf) _ _ _ hrun2
    have h2 : iterCfg 1 (lift₁ (T₂ := Tf) (lift₂ (T₁ := I1) Dr))
        = some (lift₂ (T₁ := I2) (⟨0, Dr.head, Dr.cells, []⟩ : Config (mk Mf.states s t Tf))) := by
      simp only [iterCfg, step_lift₁,
        show stepCfg (lift₂ (T₁ := I1) Dr) = none from halted_lift₂ hhaltr, Option.bind_some]
      rw [show (lift₂ (T₁ := I1) Dr).revOutput = [] from houtr]
      rfl
    have h3 := iter_lift₂ (T₁ := I2) nf _ Df hDf
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit4 : (initial (mk (2+1+Mh.states+1+2+1+Mf.states+1+0) s t (seqT I3 (padT s t g))) w)
      = lift₁ (T₂ := padT s t g) (initial (mk (2+1+Mh.states+1+2+1+Mf.states) s t I3) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I3) (T₂ := padT s t g)
      (initial (mk (2+1+Mh.states+1+2+1+Mf.states) s t I3) w)
      (2*w.length+2+1+nh+1+(m+2)+1+nf) (lift₂ Df) hrun3 (halted_lift₂ hhaltf)
      (m - p + 1) (List.replicate (m - p) false) hsimp
  rw [← hinit4] at hfinal
  rw [show (lift₂ (T₁ := I2) Df).revOutput.reverse = (f w).take m from houtf] at hfinal
  have hclip : (f w).take m ++ List.replicate (m - p) false = clip (f w) m := by
    simp only [clip, hp]
    congr 2
    omega
  rw [hclip] at hfinal
  -- the clock
  have hfuel : 2*w.length+2+1+nh+1+(m+2)+1+nf+1+(m - p + 1)
      ≤ polyBound (Bf + 3*Bh + 9) (max kf kh + 1) w.length := by
    have h1 : (w.length+1)^kf ≤ (w.length+1)^(max kf kh + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (w.length+1)^kh ≤ (w.length+1)^(max kf kh + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : w.length + 1 ≤ (w.length+1)^(max kf kh + 1) := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (w.length+1)^kf := hnf
    have hnh' : nh ≤ Bh * (w.length+1)^kh := hnh
    have hmn : m ≤ nh := hlenh
    simp only [polyBound]
    calc 2*w.length+2+1+nh+1+(m+2)+1+nf+1+(m - p + 1)
        ≤ 9*(w.length+1) + 3*nh + nf := by omega
      _ ≤ 9*(w.length+1)^(max kf kh + 1) + 3*(Bh*(w.length+1)^kh) + Bf*(w.length+1)^kf := by
          have := Nat.mul_le_mul_left 9 h3
          omega
      _ ≤ 9*(w.length+1)^(max kf kh + 1) + 3*(Bh*(w.length+1)^(max kf kh + 1))
            + Bf*(w.length+1)^(max kf kh + 1) := by
          have := Nat.mul_le_mul_left Bf h1
          have := Nat.mul_le_mul_left Bh h2
          omega
      _ = (Bf + 3*Bh + 9) * (w.length+1)^(max kf kh + 1) := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPClipLen

/-! ===== Solutions.Atlas_fp_comp ===== -/

/-! # Polynomial time is closed under composition

The Atlas output stream is write-only, so the usual proof — run the first
machine, feed its output to the second — is unavailable. Instead the first
machine's output is *recorded* on a spare tape, in exactly the format an input
tape has, that tape's head is rewound, and the second machine is started with
its own tape `0` placed on it. -/

namespace AtlasFPComp
open Atlas500.B AtlasTMSeq AtlasTMGate AtlasTMTally AtlasTMRecord

theorem fp_comp (f g : Word → Word) (hf : FP f) (hg : FP g) : FP (fun w => g (f w)) := by
  obtain ⟨Mf, Bf, kf, hfr⟩ := hf
  obtain ⟨Mg, Bg, kg, hgr⟩ := hg
  set s := max Mf.symbols Mg.symbols with hs
  set tf := Mf.tapes with htf
  set tg := Mg.tapes with htg
  set t := tf + tg + 1 with ht
  set σf : Fin (tf+1) → Fin (t+1) := fun i => ⟨i.val, by omega⟩ with hσf
  set τf : Fin (t+1) → Option (Fin (tf+1)) :=
    fun k => if hk : k.val < tf+1 then some ⟨k.val, hk⟩ else none with hτfdef
  set r : Fin (t+1) := ⟨tf+1, by omega⟩ with hrdef
  set σg : Fin (tg+1) → Fin (t+1) := fun i => ⟨tf+1+i.val, by omega⟩ with hσg
  set τg : Fin (t+1) → Option (Fin (tg+1)) :=
    fun k => if hk : tf+1 ≤ k.val ∧ k.val - (tf+1) < tg+1 then some ⟨k.val - (tf+1), hk.2⟩ else none
    with hτgdef
  have hτf : ∀ i, τf (σf i) = some i := by
    intro i; simp only [hτfdef, hσf, dif_pos i.isLt]
  have hτf' : ∀ k a, τf k = some a → σf a = k := by
    intro k a hk
    simp only [hτfdef] at hk
    split at hk
    · simp only [Option.some.injEq] at hk; subst hk; rfl
    · simp at hk
  have hτg : ∀ i, τg (σg i) = some i := by
    intro i
    have hc : tf+1 ≤ (σg i).val ∧ (σg i).val - (tf+1) < tg+1 := by
      simp only [hσg]; exact ⟨by omega, by simp; omega⟩
    simp only [hτgdef, dif_pos hc]
    simp [hσg, Fin.ext_iff]
  have hτg' : ∀ k a, τg k = some a → σg a = k := by
    intro k a hk
    simp only [hτgdef] at hk
    split at hk
    · rename_i hc
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [hσg, Fin.ext_iff]
      omega
    · simp at hk
  have hrf : τf r = none := by
    simp only [hτfdef, hrdef]
    rw [dif_neg (by simp)]
  have hσfr : ∀ i, σf i ≠ r := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσf, hrdef] at hv
    have := i.isLt
    omega
  have hσg0r : σg 0 = r := by apply Fin.val_injective; simp [hσg, hrdef]
  have hσf0 : σf 0 = 0 := by apply Fin.val_injective; simp [hσf]
  have hr0 : r ≠ 0 := by
    simp only [hrdef, Ne, Fin.ext_iff]
    simp
  have hσfne0 : ∀ i : Fin (tf+1), i ≠ 0 → σf i ≠ 0 := by
    intro i hi hc
    refine hi (Fin.val_injective ?_)
    have hv := congrArg Fin.val hc
    simpa [hσf] using hv
  have hσgne0 : ∀ i : Fin (tg+1), σg i ≠ 0 := by
    intro i hc
    have hv := congrArg Fin.val hc
    simp only [hσg] at hv
    simp at hv
  have hσgout : ∀ (i : Fin (tg+1)), i ≠ 0 → (∀ j, σf j ≠ σg i) ∧ σg i ≠ r := by
    intro i hi
    constructor
    · intro j hc
      have hv := congrArg Fin.val hc
      simp only [hσf, hσg] at hv
      have := j.isLt
      omega
    · intro hc
      refine hi (Fin.val_injective ?_)
      have hv := congrArg Fin.val hc
      simp only [hσg, hrdef] at hv
      simp only [Fin.val_zero]
      omega
  -- the three stages
  set Tr : Tbl Mf.states s t :=
    recordT (remapT σf τf (liftSymT (le_max_left Mf.symbols Mg.symbols) Mf.table)) r with hTr
  set Tg : Tbl Mg.states s t :=
    remapT σg τg (liftSymT (le_max_right Mf.symbols Mg.symbols) Mg.table) with hTg
  set I1 : Tbl (Mf.states+1+2) s t := seqT Tr (rewindT s t r) with hI1
  refine ⟨mk (Mf.states+1+2+1+Mg.states) s t (seqT I1 Tg),
    2*Bf + 5 + Bg*(Bf+1)^kg, max (max kf 1) (kf*kg), fun w => ?_⟩
  -- stage 1: record the first machine's output on tape r
  obtain ⟨nf, Df, hnf, hDf, hhaltf, houtf, hheadf, hcellsf, hfrf, hlenf⟩ :=
    record_foreign_run (M := Mf) (fM := f) hfr (le_max_left Mf.symbols Mg.symbols) hτf hτf' hrf
      (initial (mk Mf.states s t Tr) w) w rfl rfl
      (fun i => by simp [initial])
      (fun j => by rw [hσf0]; exact inputCells_eq (mk Mf.states s t Tr) w j)
      (fun i hi j => initial_cells_zero _ w (hσfne0 i hi) j)
      (by simp [initial])
      (fun j => initial_cells_zero _ w hr0 j)
  -- stage 2: rewind the record head
  obtain ⟨Dr, hDr, hhaltr, hheadr, houtr, hheadr', hcellsr⟩ :=
    rewind_run (s := s) r (f w).length (f w).length (le_refl _)
      ⟨0, Df.head, Df.cells, []⟩ rfl (by show Df.head r = _; rw [hheadf])
      (fun j => by
        show (Df.cells r j = 0 ↔ _)
        rw [hcellsf j]
        exact inputCells_gauge (f w) j)
  -- stage 3: the second machine, started on the recorded word
  obtain ⟨ng, Dg, hng, hDg, hhaltg, houtg, -⟩ :=
    foreign_run (M := Mg) (fM := g) hgr (le_max_right Mf.symbols Mg.symbols) hτg hτg'
      ⟨0, Dr.head, Dr.cells, []⟩ (f w) rfl rfl
      (fun i => by
        show Dr.head (σg i) = 0
        by_cases hi : i = 0
        · subst hi; rw [hσg0r]; exact hheadr
        · rw [hheadr' (σg i) (hσgout i hi).2, (hfrf (σg i) (hσgout i hi).1 (hσgout i hi).2).1]
          simp [initial])
      (fun j => by
        show Dr.cells (σg 0) j = inputCells s (f w) j
        rw [hσg0r, hcellsr r j]
        exact hcellsf j)
      (fun i hi j => by
        show Dr.cells (σg i) j = 0
        rw [hcellsr (σg i) j, (hfrf (σg i) (hσgout i hi).1 (hσgout i hi).2).2 j]
        exact initial_cells_zero _ w (hσgne0 i) j)
  have hsimg : sim (mk Mg.states s t Tg) (ng+1) zeros
      (⟨0, Dr.head, Dr.cells, []⟩ : Config (mk Mg.states s t Tg)) = some (g (f w)) := by
    rw [← houtg]
    exact sim_of_iter _ ng _ _ hDg 1 _ (sim_halt hhaltg 0)
  -- chaining
  have hinit1 : (initial (mk (Mf.states+1+2) s t I1) w)
      = lift₁ (T₂ := rewindT s t r) (initial (mk Mf.states s t Tr) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hrun1 : iterCfg (nf+1+((f w).length+2)) (initial (mk (Mf.states+1+2) s t I1) w)
      = some (lift₂ (T₁ := Tr) Dr) := by
    rw [hinit1]
    have h1 := iter_lift₁ (T₂ := rewindT s t r) nf _ Df hDf
    have h2 : iterCfg 1 (lift₁ (T₂ := rewindT s t r) Df)
        = some (lift₂ (T₁ := Tr) (⟨0, Df.head, Df.cells, []⟩ : Config (mk 2 s t (rewindT s t r))))
        := by
      simp only [iterCfg, step_lift₁, show stepCfg Df = none from hhaltf, Option.bind_some]
      rw [houtf]
    have h3 := iter_lift₂ (T₁ := Tr) ((f w).length+2) _ Dr hDr
    exact iterCfg_add _ _ _ _ _ (iterCfg_add _ 1 _ _ _ h1 h2) h3
  have hinit2 : (initial (mk (Mf.states+1+2+1+Mg.states) s t (seqT I1 Tg)) w)
      = lift₁ (T₂ := Tg) (initial (mk (Mf.states+1+2) s t I1) w) :=
    cfg_ext (Fin.val_injective rfl) rfl rfl rfl
  have hfinal := seq_run (T₁ := I1) (T₂ := Tg) (initial (mk (Mf.states+1+2) s t I1) w)
      (nf+1+((f w).length+2)) (lift₂ Dr) hrun1 (halted_lift₂ hhaltr) (ng+1) (g (f w)) hsimg
  rw [← hinit2] at hfinal
  rw [show (lift₂ (T₁ := Tr) Dr).revOutput.reverse = [] by
    rw [show (lift₂ (T₁ := Tr) Dr).revOutput = [] from houtr]; rfl, List.nil_append] at hfinal
  -- the clock
  have hfuel : nf+1+((f w).length+2)+1+(ng+1)
      ≤ polyBound (2*Bf + 5 + Bg*(Bf+1)^kg) (max (max kf 1) (kf*kg)) w.length := by
    set n := w.length with hn
    set K := max (max kf 1) (kf*kg) with hK
    have hx : 1 ≤ n+1 := by omega
    have h1 : (n+1)^kf ≤ (n+1)^K := Nat.pow_le_pow_right hx (by omega)
    have h2 : (n+1)^(kf*kg) ≤ (n+1)^K := Nat.pow_le_pow_right hx (by omega)
    have h3 : n + 1 ≤ (n+1)^K := Nat.le_self_pow (by omega) _
    have hnf' : nf ≤ Bf * (n+1)^kf := hnf
    have hA : (f w).length ≤ Bf * (n+1)^kf := le_trans hlenf hnf'
    -- the second machine's clock, in terms of the input length
    have hstep : Bf * (n+1)^kf + 1 ≤ (Bf+1) * (n+1)^kf := by
      have : 1 ≤ (n+1)^kf := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hng' : ng ≤ Bg * ((f w).length+1)^kg := hng
    have hng2 : ng ≤ Bg * ((Bf+1)^kg * (n+1)^(kf*kg)) := by
      refine le_trans hng' (Nat.mul_le_mul_left Bg ?_)
      calc ((f w).length+1)^kg ≤ ((Bf+1) * (n+1)^kf)^kg :=
            Nat.pow_le_pow_left (le_trans (by omega) hstep) kg
        _ = (Bf+1)^kg * ((n+1)^kf)^kg := by rw [Nat.mul_pow]
        _ = (Bf+1)^kg * (n+1)^(kf*kg) := by rw [← Nat.pow_mul]
    simp only [polyBound]
    calc nf+1+((f w).length+2)+1+(ng+1)
        ≤ 2*(Bf * (n+1)^kf) + 5*(n+1) + ng := by omega
      _ ≤ 2*(Bf * (n+1)^K) + 5*(n+1)^K + Bg * ((Bf+1)^kg * (n+1)^K) := by
          have e1 := Nat.mul_le_mul_left Bf h1
          have e2 := Nat.mul_le_mul_left 5 h3
          have e3 : Bg * ((Bf+1)^kg * (n+1)^(kf*kg)) ≤ Bg * ((Bf+1)^kg * (n+1)^K) :=
            Nat.mul_le_mul_left Bg (Nat.mul_le_mul_left _ h2)
          omega
      _ = (2*Bf + 5 + Bg*(Bf+1)^kg) * (n+1)^K := by ring
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hfuel
  show det _ w _ = _
  simp only [det]
  rw [hextra]
  exact sim_mono _ _ _ _ hfinal extra

end AtlasFPComp

/-! ===== Solutions.Atlas_fp_field ===== -/

/-! # Projections: reading a field out of a tuple

`tuple` is the model's input encoding, so a reduction must be able to take it
apart. Both halves come from the two measured-width laws applied to the same
pair of machines: the header printer and the header skipper. -/

namespace AtlasFPField
open Atlas500.B AtlasTMScan AtlasFPClip AtlasFPClipLen AtlasFPDropLen AtlasFPComp

/-! ## What a tuple looks like to the parser -/

theorem takeWhile_run (k : ℕ) (rest : Word) :
    (List.replicate k true ++ (false :: rest)).takeWhile id = List.replicate k true := by
  induction k with
  | zero => simp [List.takeWhile]
  | succ k ih => simpa [List.replicate_succ, List.takeWhile] using ih

theorem drop_run (k : ℕ) (rest : Word) :
    (List.replicate k true ++ (false :: rest)).drop (k+1) = rest := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih

theorem tuple_cons_eq (x : Word) (xs : List Word) :
    tuple (x :: xs) = List.replicate x.length true ++ (false :: (x ++ tuple xs)) := by
  simp [tuple, frame, List.append_assoc]

theorem runLen_tuple (x : Word) (xs : List Word) : runLen (tuple (x :: xs)) = x.length := by
  rw [runLen, tuple_cons_eq, takeWhile_run, List.length_replicate]

theorem drop_header_tuple (x : Word) (xs : List Word) :
    (tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1) = x ++ tuple xs := by
  rw [runLen_tuple, tuple_cons_eq, drop_run]

/-! ## The head field -/

theorem fp_field_head : ∃ p : Word → Word, FP p ∧ ∀ (x : Word) (xs : List Word),
    p (tuple (x :: xs)) = x := by
  refine ⟨fun w => clip (w.drop (runLen w + 1)) (unary (runLen w)).length,
    fp_clip_len _ _ fp_skip_header fp_header, fun x xs => ?_⟩
  have h2 : (unary (runLen (tuple (x :: xs)))).length = x.length := by
    simp [unary, runLen_tuple]
  show clip ((tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1))
      (unary (runLen (tuple (x :: xs)))).length = x
  rw [drop_header_tuple x xs, h2, clip, List.take_left' rfl]
  rw [show x.length - (x ++ tuple xs).length = 0 by simp]
  simp

/-! ## The tail fields -/

theorem fp_field_tail : ∃ p : Word → Word, FP p ∧ ∀ (x : Word) (xs : List Word),
    p (tuple (x :: xs)) = tuple xs := by
  refine ⟨fun w => (w.drop (runLen w + 1)).drop (unary (runLen w)).length,
    fp_drop_len _ _ fp_skip_header fp_header, fun x xs => ?_⟩
  have h2 : (unary (runLen (tuple (x :: xs)))).length = x.length := by
    simp [unary, runLen_tuple]
  show ((tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1)).drop
      (unary (runLen (tuple (x :: xs)))).length = tuple xs
  rw [drop_header_tuple x xs, h2, List.drop_left' rfl]

/-! ## Every field, by composition -/

theorem fp_field (i : ℕ) : ∃ p : Word → Word, FP p ∧
    ∀ (xs : List Word) (hi : i < xs.length), p (tuple xs) = xs[i] := by
  induction i with
  | zero =>
    obtain ⟨p, hp, hspec⟩ := fp_field_head
    refine ⟨p, hp, fun xs hi => ?_⟩
    cases xs with
    | nil => simp at hi
    | cons x rest => simpa using hspec x rest
  | succ i ih =>
    obtain ⟨p, hp, hspec⟩ := ih
    obtain ⟨q, hq, hqspec⟩ := fp_field_tail
    refine ⟨fun w => p (q w), fp_comp q p hq hp, fun xs hi => ?_⟩
    cases xs with
    | nil => simp at hi
    | cons x rest =>
      have hlt : i < rest.length := by simpa using hi
      show p (q (tuple (x :: rest))) = _
      rw [hqspec x rest, hspec rest hlt]
      simp

end AtlasFPField

/-! ===== Solutions.Atlas_fp_arith ===== -/

/-! # Branch-free arithmetic on measured lengths

`drop` truncates, so truncated subtraction of lengths is available; with it,
minimum, maximum and the comparison indicator need no conditional branch. -/

namespace AtlasFPArith
open Atlas500.B AtlasTMEmit AtlasFPConcat AtlasFPPack AtlasFPMul AtlasFPGauge
open AtlasFPDropLen AtlasFPClipLen

/-- Truncated subtraction. -/
theorem fp_unary_sub (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary ((f w).length - (h w).length)) := by
  have hd := fp_unary_len _ (fp_drop_len f h hf hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  simp

/-- Minimum, as `a - (a - b)`. -/
theorem fp_unary_min (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary (min (f w).length (h w).length)) := by
  have hd := fp_unary_sub f (fun w => unary ((f w).length - (h w).length)) hf
    (fp_unary_sub f h hf hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  congr 1
  simp only [unary, List.length_replicate]
  omega

/-- Maximum, as `b + (a - b)`. -/
theorem fp_unary_max (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary (max (f w).length (h w).length)) := by
  have hd := fp_unary_add h (fun w => unary ((f w).length - (h w).length)) hh
    (fp_unary_sub f h hf hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  congr 1
  simp only [unary, List.length_replicate]
  omega

/-- The comparison indicator: one mark when `|f w| ≤ |h w|`, none otherwise.
A conditional with no branch in the machine. -/
theorem fp_le_indicator (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary (if (f w).length ≤ (h w).length then 1 else 0)) := by
  have hd := fp_unary_sub (fun _ => [true]) (fun w => unary ((f w).length - (h w).length))
    (fp_const [true]) (fp_unary_sub f h hf hh)
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  congr 1
  simp only [unary, List.length_replicate, List.length_cons, List.length_nil]
  by_cases hc : (f w).length ≤ (h w).length
  · rw [if_pos hc]; omega
  · rw [if_neg hc]; omega

/-- A constant, in unary. -/
theorem fp_unary_const (c : ℕ) : FP (fun _ : Word => unary c) := fp_const (unary c)

/-- Scaling a measured length by a constant. -/
theorem fp_unary_smul (c : ℕ) (f : Word → Word) (hf : FP f) :
    FP (fun w => unary (c * (f w).length)) := by
  have hd := fp_unary_mul (fun _ => unary c) f (fp_unary_const c) hf
  refine Eq.mp (congrArg FP (funext fun w => ?_)) hd
  congr 2
  simp [unary]

end AtlasFPArith

/-! ===== Solutions.Atlas_fp_fields ===== -/

/-! # Field extractors with a length bound on every input

`fp_field` gives the fields of a tuple existentially, which is not enough when a
construction has to bound the length of its own state on *arbitrary* words — a
bounded iteration asks exactly that. These extractors are concrete functions with
a proved bound `|hdF w| ≤ |w|` that holds whatever `w` is, well formed or not. -/

namespace AtlasFPFields
open Atlas500.B AtlasTMScan AtlasTMEmit AtlasFPClip AtlasFPClipLen AtlasFPDropLen
open AtlasFPComp AtlasFPField AtlasFPConcat AtlasFPPack AtlasFPGauge AtlasFPArith

/-! ## Named field extractors, with length bounds for every input -/

def hdF (w : Word) : Word := clip (w.drop (runLen w + 1)) (unary (runLen w)).length
def tlF (w : Word) : Word := (w.drop (runLen w + 1)).drop (unary (runLen w)).length

theorem fp_hdF : FP hdF := fp_clip_len _ _ fp_skip_header fp_header
theorem fp_tlF : FP tlF := fp_drop_len _ _ fp_skip_header fp_header

theorem clip_len (v : Word) (m : ℕ) : (clip v m).length = m := by
  simp only [clip, List.length_append, List.length_take, List.length_replicate]
  omega

@[simp] theorem hdF_len (w : Word) : (hdF w).length = runLen w := by
  rw [hdF, clip_len]
  simp [unary]

theorem hdF_le (w : Word) : (hdF w).length ≤ w.length := by
  rw [hdF_len]; exact runLen_le w

theorem tlF_le (w : Word) : (tlF w).length ≤ w.length := by
  simp only [tlF, List.length_drop]
  omega

theorem hdF_tuple (x : Word) (xs : List Word) : hdF (tuple (x :: xs)) = x := by
  have h2 : (unary (runLen (tuple (x :: xs)))).length = x.length := by
    simp [unary, runLen_tuple]
  show clip ((tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1))
      (unary (runLen (tuple (x :: xs)))).length = x
  rw [drop_header_tuple x xs, h2, clip, List.take_left' rfl]
  rw [show x.length - (x ++ tuple xs).length = 0 by simp]
  simp

theorem tlF_tuple (x : Word) (xs : List Word) : tlF (tuple (x :: xs)) = tuple xs := by
  have h2 : (unary (runLen (tuple (x :: xs)))).length = x.length := by
    simp [unary, runLen_tuple]
  show ((tuple (x :: xs)).drop (runLen (tuple (x :: xs)) + 1)).drop
      (unary (runLen (tuple (x :: xs)))).length = tuple xs
  rw [drop_header_tuple x xs, h2, List.drop_left' rfl]

theorem fp_state4 (a b c d : Word → Word) (ha : FP a) (hb : FP b) (hc : FP c) (hd : FP d) :
    FP (fun w => tuple [a w, b w, c w, d w]) := by
  have h : FP (fun w => frame (a w) ++ (frame (b w) ++ (frame (c w) ++ (frame (d w) ++ [])))) :=
    fp_concat _ _ (fp_frame _ ha) (fp_concat _ _ (fp_frame _ hb)
      (fp_concat _ _ (fp_frame _ hc) (fp_concat _ _ (fp_frame _ hd) (fp_const []))))
  refine Eq.mp (congrArg FP (funext fun w => ?_)) h
  simp [tuple, List.flatMap]


end AtlasFPFields

/-! ===== Solutions.Atlas_sampler_comp ===== -/

/-! # Fast samplers are closed under polynomial-time post-processing

Every reduction that uses an adversary as a subroutine has the same shape: run
the adversary on the challenge it already expects, then reshape its reply. The
security definition quantifies only over *fast* samplers, so such a reduction is
admissible only if reshaping keeps a sampler fast. It does: the randomness budget
is unchanged, so the two samplers agree on which random tapes are in scope, and
the witness for the reshaped one is the old witness followed by the reshaping
function, with the challenge recovered from the first field of the pair. -/

namespace AtlasSamplerComp
open Atlas500.B AtlasFPComp AtlasFPPack AtlasFPFields

/-- Run `S`, then apply `g` to the challenge paired with the reply. -/
def post (S : Sampler Word Word) (g : Word → Word) : Sampler Word Word :=
  ⟨S.B, S.k, fun x r => g (tuple [x, S.sample x r])⟩

theorem randLen_post (S : Sampler Word Word) (g : Word → Word) (x : Word) :
    randLen (post S g) id x = randLen S id x := rfl

theorem fastSampler_post (S : Sampler Word Word) (hS : fastSampler id id S)
    (g : Word → Word) (hg : FP g) : fastSampler id id (post S g) := by
  obtain ⟨F, hF, hFs⟩ := hS
  refine ⟨fun u => g (tuple [hdF u, F u]), fp_comp _ _ (fp_tuple2 _ _ fp_hdF hF) hg, ?_⟩
  intro x r hr
  show g (tuple [hdF (tuple [x, r]), F (tuple [x, r])]) = g (tuple [x, S.sample x r])
  rw [hdF_tuple x [r]]
  have h := hFs x r hr
  simp only [id] at h
  rw [h]

end AtlasSamplerComp

/-! ===== Solutions.ISIS_converse ===== -/

/-! # From one-wayness of the candidate back to binary ISIS

The forward direction (`inversion_transfer`) bounds the inversion probability of
`candidate` by the ISIS success probability. This is the converse: a solver for
binary ISIS becomes an inverter for `candidate`, so if `candidate` is one way
then binary ISIS is hard.

The reduction is almost trivial on the challenge side, because the two games
hand out the same word: the inverter's challenge `tuple [unary N, candidate w, []]`
*is* the ISIS challenge `tuple [unary N, output N A t, []]`. What the reduction
must do is on the reply side — turn a claimed binary solution into a full
preimage of the challenge, which means re-emitting the matrix that the challenge
already contains. That reshaping is isolated here as a hypothesis `rebuild`; this
file proves that any such reshaping suffices, and that the resulting inverter is
a legal (fast) sampler. -/

namespace TCS7167BinaryISIS
open Atlas500.B AtlasFPFields AtlasSamplerComp
open scoped BigOperators

theorem negligible_mono {p q : ℕ → ℝ} (hp : negligible p) (h : ∀ n, q n ≤ p n) :
    negligible q := by
  intro d hd
  obtain ⟨N, hN⟩ := hp d hd
  exact ⟨N, fun n hn => le_trans (h n) (hN n hn)⟩

/-- The reduction's post-processor, as a function of `tuple [challenge, reply]`. -/
def reshape (rebuild : Word → Word → Word) (u : Word) : Word := rebuild (hdF u) (hdF (tlF u))

theorem reshape_pair (rebuild : Word → Word → Word) (c z : Word) :
    reshape rebuild (tuple [c, z]) = rebuild c z := by
  rw [reshape, hdF_tuple c [z], tlF_tuple c [z], hdF_tuple z []]

/-- The inverter's game at a fixed matrix and plant. -/
noncomputable def invGame (I : Sampler Word Word) (N : ℕ)
    (A : Matrix (level N)) (x : Plant (level N)) : ℝ :=
  mean I id (tuple [unary N, output N A (syndrome A x), []])
    (fun z => indicator (candidate z = output N A (syndrome A x)))

/-- Any polynomial-time reshaping that turns a correct ISIS answer into a
preimage of the challenge carries one-wayness of `candidate` back to `ISISHard`. -/
theorem isis_hard_of_oneWay (rebuild : Word → Word → Word)
    (hfp : ∃ g, FP g ∧ ∀ c z, g (tuple [c, z]) = rebuild c z)
    (hcorrect : ∀ (N : ℕ) (A : Matrix (level N)) (t : Syndrome (level N)) (z : Word),
      syndrome A (guess N z) = t →
      candidate (rebuild (tuple [unary N, output N A t, []]) z) = output N A t) :
    oneWay false false candidate → ISISHard := by
  obtain ⟨g, hg, hgz⟩ := hfp
  rintro ⟨-, how⟩
  rw [← planted_hard_iff]
  intro S hS
  have hI : fastSampler id id (post S g) := fastSampler_post S hS _ hg
  have hneg := how (post S g) hI (fun _ => [])
    ⟨0, 0, by simp [polyBound]⟩ (fun _ _ => rfl)
  refine negligible_mono hneg (fun N => ?_)
  have hind : ∀ (y z : Word), ((false = true → z.length = N) ∧ candidate z = y)
      = (candidate z = y) := by
    intro y z
    simp
  simp only [hind]
  have hrw : (fun w : Cube N => mean (post S g) id
        (tuple [unary N, candidate (List.ofFn w), []])
        fun z => indicator (candidate z = candidate (List.ofFn w)))
      = (fun w : Cube N =>
          invGame (post S g) N ((layout N) w).1.2 ((layout N) w).1.1) :=
    funext fun w => by rw [invGame, candidate_on_cube]
  rw [hrw, layout_average N (invGame (post S g) N)]
  have hp : plantedSolve S N
      = avg (fun A : Matrix (level N) => avg fun x : Plant (level N) =>
          test S N A (syndrome A x)) := rfl
  rw [hp]
  refine avg_mono fun A => avg_mono fun x => ?_
  unfold test invGame mean
  rw [dollars_eq_avg, dollars_eq_avg]
  refine avg_mono fun r => ?_
  have hsample : ∀ c r' : Word, (post S g).sample c r' = rebuild c (S.sample c r') :=
    fun c r' => by
      show g (tuple [c, S.sample c r']) = _
      rw [hgz]
  show indicator (syndrome A (guess N (S.sample _ _)) = syndrome A x)
    ≤ indicator (candidate ((post S g).sample _ _) = _)
  rw [hsample]
  unfold indicator
  split_ifs with h1 h2
  · norm_num
  · exact absurd (hcorrect N A (syndrome A x) _ h1) h2
  · norm_num
  · norm_num

/-- `reshape` is a witness for the hypothesis of `isis_hard_of_oneWay`, so an
`FP` two-argument formatter is enough. -/
theorem fp_pair_of_reshape (rebuild : Word → Word → Word) (h : FP (reshape rebuild)) :
    ∃ g, FP g ∧ ∀ c z, g (tuple [c, z]) = rebuild c z :=
  ⟨reshape rebuild, h, reshape_pair rebuild⟩

end TCS7167BinaryISIS

open Atlas500.B TCS7167BinaryISIS in
theorem solution (rebuild : Word → Word → Word)
    (hfp : ∃ g, FP g ∧ ∀ c z, g (tuple [c, z]) = rebuild c z)
    (hcorrect : ∀ (N : ℕ) (A : Matrix (level N)) (t : Syndrome (level N)) (z : Word),
      syndrome A (guess N z) = t →
      candidate (rebuild (tuple [unary N, output N A t, []]) z) = output N A t) :
    oneWay false false candidate → ISISHard :=
  TCS7167BinaryISIS.isis_hard_of_oneWay rebuild hfp hcorrect