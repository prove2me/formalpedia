-- Prove2me | solution 1 for CityBGW.mult_secure
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:28:26.155169+00:00
-- url     : https://prove2.me/submissions/b9144857-124b-4705-a907-40102b866ac5

import Definitions.hex_92.hex_de.Def_CityBGW


namespace CityBGW
open Finset Polynomial

set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The polynomial `s + ∑ c_j X^{j+1}`. -/
noncomputable def polyP {m : ℕ} (s : F) (c : Fin m → F) : F[X] :=
  C s + ∑ j : Fin m, C (c j) * X ^ (j.val + 1)

lemma polyP_eval {m : ℕ} (s : F) (c : Fin m → F) (x : F) :
    (polyP s c).eval x = poly s c x := by
  simp [polyP, poly, eval_finsetSum]

lemma polyP_degree_lt {m : ℕ} (s : F) (c : Fin m → F) : (polyP s c).degree < (m + 1 : ℕ) := by
  unfold polyP
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos m)
  · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast (by omega : j.val + 1 < m + 1)

lemma basis_eval_zero {n : ℕ} (α : Fin n → F) (i : Fin n) :
    (Lagrange.basis univ α i).eval 0 = lam α i := by
  rw [Lagrange.basis, eval_prod, lam]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Lagrange.basisDivisor]
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  rw [div_eq_mul_inv, ← neg_sub (α k) (α i), inv_neg]; ring

lemma recon_eval {n : ℕ} (α : Fin n → F) (hα : Function.Injective α) (P : F[X])
    (hP : P.degree < n) : ∑ i, lam α i * P.eval (α i) = P.eval 0 := by
  have h := Lagrange.eq_interpolate (s := univ) (v := α) (hα.injOn) (by simpa using hP)
  conv_rhs => rw [h]
  simp [Lagrange.interpolate_apply, eval_finsetSum, basis_eval_zero, mul_comm]

theorem recombine' {n m : ℕ} (α : Fin n → F) (hα : Function.Injective α) (hm : m < n)
    (s : F) (c : Fin m → F) :
    recon α (share α s c) = s := by
  have h := recon_eval α hα (polyP s c)
    (lt_of_lt_of_le (polyP_degree_lt s c) (by exact_mod_cast hm))
  simp only [polyP_eval] at h
  rw [recon]; simp only [share]; rw [h, ← polyP_eval]
  simp [polyP, eval_finsetSum]

end CityBGW


namespace CityBGW
open Finset Polynomial
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma recon_prod {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α) (hn : 2 * t + 1 ≤ n)
    (sa sb : F) (ca cb : Fin t → F) :
    ∑ i, lam α i * (share α sa ca i * share α sb cb i) = sa * sb := by
  have hdeg : (polyP sa ca * polyP sb cb).degree < n := by
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    have h1 := polyP_degree_lt sa ca
    have h2 := polyP_degree_lt sb cb
    have h1' : (polyP sa ca).degree ≤ (t : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one] at h1; exact Order.le_of_lt_succ h1
    have h2' : (polyP sb cb).degree ≤ (t : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one] at h2; exact Order.le_of_lt_succ h2
    calc (polyP sa ca).degree + (polyP sb cb).degree ≤ (t : WithBot ℕ) + t := add_le_add h1' h2'
      _ < n := by exact_mod_cast (by omega : t + t < n)
  have h := recon_eval α hα _ hdeg
  simp only [eval_mul, polyP_eval] at h
  simp only [share]
  rw [h]; simp [poly]

theorem mult_correct' {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (hn : 2 * t + 1 ≤ n) (sa sb : F) (ca cb : Fin t → F) (r : Coins n t F) :
    ∃ e : Fin t → F, mulOut α (share α sa ca) (share α sb cb) r = share α (sa * sb) e := by
  refine ⟨fun j => ∑ i, lam α i * r i j, ?_⟩
  funext k
  have := recon_prod α hα hn sa sb ca cb
  simp only [mulOut, subshare, share, poly] at this ⊢
  rw [Finset.sum_congr rfl (fun x _ => mul_add (lam α x) _ _), Finset.sum_add_distrib, this]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_; ring

end CityBGW


namespace CityBGW
open Finset Polynomial
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma prob_equiv {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (E : Ω → Prop) :
    prob (fun ω => E (e ω)) = prob E := by
  classical
  unfold prob
  congr 2
  rw [show (univ.filter E) = (univ.filter fun ω => E (e ω)).map e.toEmbedding from ?_,
    Finset.card_map]
  · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    simp

lemma prob_congr {Ω : Type*} [Fintype Ω] {E E' : Ω → Prop} (h : ∀ ω, E ω ↔ E' ω) :
    prob E = prob E' := by
  have : E = E' := funext fun ω => propext (h ω)
  rw [this]

/-- The vanishing polynomial `∏_{i ∈ T} (1 - X / α i)`. -/
noncomputable def vanishB {n : ℕ} (α : Fin n → F) (T : Finset (Fin n)) : F[X] :=
  ∏ i ∈ T, (C 1 - C (α i)⁻¹ * X)

lemma vanishB_natDegree {n : ℕ} (α : Fin n → F) (T : Finset (Fin n)) :
    (vanishB α T).natDegree ≤ T.card := by
  unfold vanishB
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ i ∈ T, (C 1 - C (α i)⁻¹ * X).natDegree ≤ 1 := fun i _ =>
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  calc ∑ i ∈ T, (C 1 - C (α i)⁻¹ * X).natDegree ≤ ∑ _i ∈ T, (1 : ℕ) :=
        Finset.sum_le_sum (f := fun i => (C 1 - C (α i)⁻¹ * X).natDegree) this
    _ = T.card := by simp

lemma vanishB_eval_zero {n : ℕ} (α : Fin n → F) (T : Finset (Fin n)) :
    (vanishB α T).eval 0 = 1 := by
  simp [vanishB, eval_prod]

lemma vanishB_eval_mem {n : ℕ} (α : Fin n → F) (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n))
    {i : Fin n} (hi : i ∈ T) : (vanishB α T).eval (α i) = 0 := by
  rw [vanishB, eval_prod]
  exact Finset.prod_eq_zero hi (by simp [h0 i])

/-- `∑_{j<t} P_{j+1} x^{j+1} = P(x) - P(0)` when `natDegree P ≤ t`. -/
lemma tail_sum_eval (P : F[X]) {t : ℕ} (hP : P.natDegree ≤ t) (x : F) :
    ∑ j : Fin t, P.coeff (j.val + 1) * x ^ (j.val + 1) = P.eval x - P.eval 0 := by
  rw [eval_eq_sum_range' (n := t + 1) (by omega), Finset.sum_range_succ',
    ← coeff_zero_eq_eval_zero, Finset.sum_range (fun i => P.coeff (i + 1) * x ^ (i + 1))]
  simp

/-- Adding `κ · (D - D(0))` to a sharing, where `D` vanishes on `T` and `D(0) = 1`. -/
lemma share_vanish {n t : ℕ} (α : Fin n → F) (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n))
    (hT : T.card ≤ t) (s κ : F) (c : Fin t → F) {i : Fin n} (hi : i ∈ T) :
    share α s (fun j => c j + κ * (vanishB α T).coeff (j.val + 1)) i = share α (s - κ) c i := by
  have h := tail_sum_eval (vanishB α T) ((vanishB_natDegree α T).trans hT) (α i)
  rw [vanishB_eval_mem α h0 T hi, vanishB_eval_zero] at h
  simp only [share, poly, add_mul, Finset.sum_add_distrib]
  have : ∑ j : Fin t, κ * (vanishB α T).coeff (j.val + 1) * α i ^ (j.val + 1) = -κ := by
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, h]; ring
  rw [this]; ring

lemma share_add {n m : ℕ} (α : Fin n → F) (s s' : F) (c c' : Fin m → F) (i : Fin n) :
    share α (s + s') (c + c') i = share α s c i + share α s' c' i := by
  simp only [share, poly, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem beaver_private' {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n)) (hT : T.card ≤ t)
    (sa sb sa' sb' : F) (ca cb ca' cb' : Fin t → F)
    (ha : ∀ k ∈ T, share α sa ca k = share α sa' ca' k)
    (hb : ∀ k ∈ T, share α sb cb k = share α sb' cb' k)
    (v : (T → F × F × F) × (Fin n → F) × (Fin n → F)) :
    prob (fun τ : Triple t F => beaverView α T (share α sa ca) (share α sb cb) τ = v) =
      prob (fun τ : Triple t F => beaverView α T (share α sa' ca') (share α sb' cb') τ = v) := by
  set D := vanishB α T
  set ds := sa' - sa; set dc := ca' - ca; set es := sb' - sb; set ec := cb' - cb
  let fwd : Triple t F → Triple t F := fun τ =>
    (τ.1 + ds, τ.2.1 + es, τ.2.2.1 + dc, τ.2.2.2.1 + ec,
      fun j => τ.2.2.2.2 j + ((τ.1 + ds) * (τ.2.1 + es) - τ.1 * τ.2.1) * D.coeff (j.val + 1))
  let bwd : Triple t F → Triple t F := fun τ =>
    (τ.1 - ds, τ.2.1 - es, τ.2.2.1 - dc, τ.2.2.2.1 - ec,
      fun j => τ.2.2.2.2 j - (τ.1 * τ.2.1 - (τ.1 - ds) * (τ.2.1 - es)) * D.coeff (j.val + 1))
  let Ψ : Triple t F ≃ Triple t F :=
    { toFun := fwd, invFun := bwd
      left_inv := by
        rintro ⟨x, y, cx, cy, cz⟩
        simp only [fwd, bwd, add_sub_cancel_right, Prod.mk.injEq, true_and]
        try (funext j; ring)
      right_inv := by
        rintro ⟨x, y, cx, cy, cz⟩
        simp only [fwd, bwd, sub_add_cancel, Prod.mk.injEq, true_and]
        try (funext j; ring) }
  -- the difference sharings vanish on `T`
  have hda : ∀ k ∈ T, share α ds dc k = 0 := by
    intro k hk
    have := share_add α sa ds ca dc k
    simp only [ds, dc, add_sub_cancel] at this
    rw [ha k hk] at this; linear_combination -this
  have hdb : ∀ k ∈ T, share α es ec k = 0 := by
    intro k hk
    have := share_add α sb es cb ec k
    simp only [es, ec, add_sub_cancel] at this
    rw [hb k hk] at this; linear_combination -this
  conv_rhs => rw [← prob_equiv Ψ]
  refine prob_congr fun τ => ?_
  obtain ⟨x, y, cx, cy, cz⟩ := τ
  have key : beaverView α T (share α sa' ca') (share α sb' cb') (Ψ (x, y, cx, cy, cz)) =
      beaverView α T (share α sa ca) (share α sb cb) (x, y, cx, cy, cz) := by
    simp only [Ψ, Equiv.coe_fn_mk, fwd, beaverView, tripleShares, opened]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext k
      simp only
      have hk := k.2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show share α (x + ds) (cx + dc) k = share α x cx k
        rw [share_add, hda k hk, add_zero]
      · show share α (y + es) (cy + ec) k = share α y cy k
        rw [share_add, hdb k hk, add_zero]
      · show share α ((x + ds) * (y + es)) _ k = share α (x * y) cz k
        rw [share_vanish α h0 T hT _ _ cz hk]; congr 1; ring
    · funext i
      show share α sa' ca' i - share α (x + ds) (cx + dc) i = share α sa ca i - share α x cx i
      rw [share_add, show sa' = sa + ds by simp [ds], show ca' = ca + dc by simp [dc], share_add]
      ring
    · funext i
      show share α sb' cb' i - share α (y + es) (cy + ec) i = share α sb cb i - share α y cy i
      rw [share_add, show sb' = sb + es by simp [es], show cb' = cb + ec by simp [ec], share_add]
      ring
  rw [key]

end CityBGW


namespace CityBGW
open Finset Polynomial
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma prob_equiv' {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun ω => E (e ω)) = prob E := by
  classical
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  rw [show (univ.filter E) = (univ.filter fun ω => E (e ω)).map e.toEmbedding from ?_,
    Finset.card_map]
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  simp

lemma prob_dummy {A Ω : Type*} [Fintype A] [Nonempty A] [Fintype Ω] (E : Ω → Prop) :
    prob (fun x : A × Ω => E x.2) = prob E := by
  classical
  unfold prob
  rw [show (univ.filter fun x : A × Ω => E x.2) = (univ : Finset A) ×ˢ (univ.filter E) by
    ext x; simp]
  rw [Finset.card_product, Fintype.card_prod]
  simp only [Finset.card_univ, Nat.cast_mul]
  have : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_left _ _ this]

lemma lam_ne_zero {n : ℕ} (α : Fin n → F) (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    (i : Fin n) : lam α i ≠ 0 := by
  unfold lam
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  exact div_ne_zero (h0 k) (sub_ne_zero.2 fun h => hki (hα h))

lemma mulOut_eq {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (hn : 2 * t + 1 ≤ n) (sa sb : F) (ca cb : Fin t → F) (r : Coins n t F) :
    mulOut α (share α sa ca) (share α sb cb) r =
      share α (sa * sb) (fun j => ∑ i, lam α i * r i j) := by
  funext k
  have := recon_prod α hα hn sa sb ca cb
  simp only [mulOut, subshare, share, poly] at this ⊢
  rw [Finset.sum_congr rfl (fun x _ => mul_add (lam α x) _ _), Finset.sum_add_distrib, this]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_; ring

end CityBGW

namespace CityBGW
open Finset Polynomial
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem mult_secure' {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) (hn : 2 * t + 1 ≤ n) (T : Finset (Fin n)) (hT : T.card ≤ t) :
    ∃ sim : (T → F × F) → (T → F) → Coins n t F → View n t F T,
      ∀ (sa sb : F) (ca cb : Fin t → F) (v : View n t F T) (w : Fin n → F),
        prob (fun r : Coins n t F =>
            (view α T (share α sa ca) (share α sb cb) r,
              mulOut α (share α sa ca) (share α sb cb) r) = (v, w)) =
        prob (fun p : (Fin t → F) × Coins n t F =>
            (sim (fun k => (share α sa ca k, share α sb cb k))
                (fun k => share α (sa * sb) p.1 k) p.2,
              share α (sa * sb) p.1) = (v, w)) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ T := by
    by_contra h; push Not at h
    have := Finset.card_le_card (fun i (_ : i ∈ (univ : Finset (Fin n))) => h i)
    simp at this; omega
  have hl0 := lam_ne_zero α hα h0 i0
  set D := vanishB α T
  let msg : (T → F × F) → Coins n t F → Fin n → T → F := fun inp ρ i k =>
    if h : i ∈ T then poly ((inp ⟨i, h⟩).1 * (inp ⟨i, h⟩).2) (ρ i) (α k)
    else poly 0 (ρ i) (α k)
  let sim : (T → F × F) → (T → F) → Coins n t F → View n t F T := fun inp out ρ =>
    (inp, fun k => ρ k, fun i k => if i = i0 then
        (out k - ∑ i' ∈ univ.erase i0, lam α i' * msg inp ρ i' k) / lam α i0
      else msg inp ρ i k)
  refine ⟨sim, ?_⟩
  intro sa sb ca cb v w
  set a := share α sa ca
  set b := share α sb cb
  -- coins of honest parties other than `i0`, as the simulator uses them
  let shift : Coins n t F → Coins n t F := fun r i =>
    if i ∈ T then r i else fun j => r i j - a i * b i * D.coeff (j.val + 1)
  let unshift : Coins n t F → Coins n t F := fun ρ i =>
    if i ∈ T then ρ i else fun j => ρ i j + a i * b i * D.coeff (j.val + 1)
  have hsu : ∀ r, unshift (shift r) = r := by
    intro r; funext i j; by_cases hi : i ∈ T <;> simp [shift, unshift, hi]
  have hus : ∀ ρ, shift (unshift ρ) = ρ := by
    intro ρ; funext i j; by_cases hi : i ∈ T <;> simp [shift, unshift, hi]
  let fwd : (Fin t → F) × Coins n t F → (Fin t → F) × Coins n t F := fun zr =>
    (fun j => ∑ i, lam α i * zr.2 i j, Function.update (shift zr.2) i0 zr.1)
  let bwd : (Fin t → F) × Coins n t F → (Fin t → F) × Coins n t F := fun eρ =>
    (eρ.2 i0, Function.update (unshift eρ.2) i0
      (fun j => (eρ.1 j - ∑ i ∈ univ.erase i0, lam α i * unshift eρ.2 i j) / lam α i0))
  let Ψ : (Fin t → F) × Coins n t F ≃ (Fin t → F) × Coins n t F :=
    { toFun := fwd, invFun := bwd
      left_inv := by
        rintro ⟨z, r⟩
        have hu : ∀ i, i ≠ i0 → unshift (Function.update (shift r) i0 z) i = r i := by
          intro i hi
          have : unshift (Function.update (shift r) i0 z) i = unshift (shift r) i := by
            simp only [unshift, Function.update_of_ne hi]
          rw [this, hsu]
        simp only [fwd, bwd, Function.update_self, Prod.mk.injEq, true_and]
        funext i j
        by_cases hi : i = i0
        · rw [hi]
          simp only [Function.update_self]
          have e1 : ∑ i' ∈ univ.erase i0, lam α i' * unshift (Function.update (shift r) i0 z) i' j =
              ∑ i' ∈ univ.erase i0, lam α i' * r i' j :=
            Finset.sum_congr rfl (fun i' hi' => by rw [hu i' (Finset.ne_of_mem_erase hi')])
          rw [e1, ← Finset.add_sum_erase univ (fun i => lam α i * r i j) (Finset.mem_univ i0)]
          field_simp; ring
        · rw [Function.update_of_ne hi, hu i hi]
      right_inv := by
        rintro ⟨e, ρ⟩
        simp only [fwd, bwd, Prod.mk.injEq]
        constructor
        · funext j
          set Xv : Fin t → F := fun j => (e j - ∑ i ∈ univ.erase i0, lam α i * unshift ρ i j) / lam α i0
          rw [← Finset.add_sum_erase univ (fun i => lam α i * Function.update (unshift ρ) i0 Xv i j)
            (Finset.mem_univ i0)]
          have e1 : ∑ i' ∈ univ.erase i0, lam α i' * Function.update (unshift ρ) i0 Xv i' j =
              ∑ i' ∈ univ.erase i0, lam α i' * unshift ρ i' j :=
            Finset.sum_congr rfl (fun i' hi' => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')])
          simp only [Function.update_self]
          rw [e1]; simp only [Xv]
          field_simp; ring
        · funext i
          by_cases hi : i = i0
          · rw [hi]; simp
          · rw [Function.update_of_ne hi]
            funext j
            by_cases hiT : i ∈ T <;> simp [shift, unshift, hiT, Function.update_of_ne hi] }
  -- pointwise identification
  have key : ∀ zr : (Fin t → F) × Coins n t F,
      (view α T a b zr.2, mulOut α a b zr.2) =
        (sim (fun k => (a k, b k)) (fun k => share α (sa * sb) (Ψ zr).1 k) (Ψ zr).2,
          share α (sa * sb) (Ψ zr).1) := by
    rintro ⟨z, r⟩
    have hout : mulOut α a b r = share α (sa * sb) (Ψ (z, r)).1 := mulOut_eq α hα hn sa sb ca cb r
    rw [← hout]
    refine Prod.ext ?_ rfl
    -- messages of parties other than i0
    have hmsg : ∀ i, i ≠ i0 → ∀ k : T,
        msg (fun k => (a k, b k)) (Ψ (z, r)).2 i k = subshare α a b r i k := by
      intro i hi k
      simp only [msg, Ψ, Equiv.coe_fn_mk, fwd, Function.update_of_ne hi, shift, subshare]
      by_cases hiT : i ∈ T
      · simp [hiT]
      · simp only [hiT, dite_false, if_false]
        have := share_vanish α h0 T hT 0 (-(a i * b i)) (r i) k.2
        simp only [share] at this
        rw [show (fun j : Fin t => r i j - a i * b i * D.coeff (j.val + 1)) =
          (fun j => r i j + -(a i * b i) * (vanishB α T).coeff (j.val + 1)) from
            funext fun j => by ring, this]
        ring_nf
    simp only [view, sim]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
    · funext k
      simp only [Ψ, Equiv.coe_fn_mk, fwd]
      have hk : (k : Fin n) ≠ i0 := fun h => hi0 (h ▸ k.2)
      rw [Function.update_of_ne hk]; simp [shift, k.2]
    · funext i k
      by_cases hi : i = i0
      · rw [if_pos hi, hi]
        have e1 : ∑ i' ∈ univ.erase i0, lam α i' * msg (fun k => (a k, b k)) (Ψ (z, r)).2 i' k =
            ∑ i' ∈ univ.erase i0, lam α i' * subshare α a b r i' k :=
          Finset.sum_congr rfl (fun i' hi' => by rw [hmsg i' (Finset.ne_of_mem_erase hi') k])
        rw [e1]
        simp only [mulOut]
        rw [← Finset.add_sum_erase univ (fun i => lam α i * subshare α a b r i k)
          (Finset.mem_univ i0)]
        field_simp; ring
      · rw [if_neg hi, hmsg i hi k]
  rw [← prob_dummy (A := Fin t → F)]
  rw [show (fun x : (Fin t → F) × Coins n t F =>
      (view α T a b x.2, mulOut α a b x.2) = (v, w)) =
      (fun x => (fun p : (Fin t → F) × Coins n t F =>
        (sim (fun k => (a k, b k)) (fun k => share α (sa * sb) p.1 k) p.2,
          share α (sa * sb) p.1) = (v, w)) (Ψ x)) from funext fun x => by rw [key x]]
  convert prob_equiv' Ψ _ using 3
  exact Iff.rfl

end CityBGW

open CityBGW in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) (hn : 2 * t + 1 ≤ n) (T : Finset (Fin n)) (hT : T.card ≤ t) :
    ∃ sim : (T → F × F) → (T → F) → Coins n t F → View n t F T,
      ∀ (sa sb : F) (ca cb : Fin t → F) (v : View n t F T) (w : Fin n → F),
        prob (fun r : Coins n t F =>
            (view α T (share α sa ca) (share α sb cb) r,
              mulOut α (share α sa ca) (share α sb cb) r) = (v, w)) =
        prob (fun p : (Fin t → F) × Coins n t F =>
            (sim (fun k => (share α sa ca k, share α sb cb k))
                (fun k => share α (sa * sb) p.1 k) p.2,
              share α (sa * sb) p.1) = (v, w)) := by
  apply mult_secure' <;> assumption
