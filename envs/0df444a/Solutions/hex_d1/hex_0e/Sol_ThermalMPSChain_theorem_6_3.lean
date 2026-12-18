-- Prove2me | solution 1 for ThermalMPSChain.theorem_6_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:01:42.183107+00:00
-- url     : https://prove2.me/submissions/78d883f5-3d5d-4a66-a39d-898d22219597

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Theorems.hex_f0.hex_72.Thm_ThermalMPSChain_lemma_6_6
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace T63Aux

variable {m : ℕ}

/-- `I ⊗ B` on `m + 1` qubits -/
def lift (B : Op m) : Op (m + 1) := fun x y =>
  (if x 0 = y 0 then 1 else 0) * B (Fin.tail x) (Fin.tail y)

/-- the block of `F` with the first qubit in `|0⟩` -/
def restr (F : Op (m + 1)) : Op m := fun x y => F (Fin.cons 0 x) (Fin.cons 0 y)

lemma sum_split {M : Type} [AddCommMonoid M] (f : Config (m + 1) → M) :
    ∑ x, f x = ∑ a : Fin 2, ∑ x : Config m, f (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin 2)) (fun p => f (Fin.cons p.1 p.2)) f
    (fun p => rfl)).symm

lemma sum_split_gen {α : Type} [Fintype α] {M : Type} [AddCommMonoid M]
    (f : (Fin (m + 1) → α) → M) :
    ∑ x, f x = ∑ a : α, ∑ x : Fin m → α, f (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => α)) (fun p => f (Fin.cons p.1 p.2)) f
    (fun p => rfl)).symm

lemma lift_mul (A B : Op m) : lift A * lift B = lift (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, lift]
  rw [sum_split]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_two]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with hx | hx <;>
    rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with hy | hy <;> simp [hx, hy]

lemma lift_ct (A : Op m) : (lift A)ᴴ = lift Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, lift, star_mul']
  by_cases h : x 0 = y 0
  · simp [h]
  · have h' : ¬ y 0 = x 0 := fun e => h e.symm
    simp [h, h']

lemma lift_one : lift (1 : Op m) = 1 := by
  ext x y
  simp only [lift, Matrix.one_apply]
  by_cases h0 : x 0 = y 0
  · by_cases ht : Fin.tail x = Fin.tail y
    · have hxy : x = y := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h0
        · exact congrFun ht j
      simp [hxy]
    · have hxy : x ≠ y := fun hxy => ht (by rw [hxy])
      simp [hxy, ht]
  · have hxy : x ≠ y := fun hxy => h0 (by rw [hxy])
    simp [hxy, h0]

lemma lift_add (A B : Op m) : lift (A + B) = lift A + lift B := by
  ext x y; simp only [lift, Matrix.add_apply]; ring

lemma lift_smul (c : ℂ) (A : Op m) : lift (c • A) = c • lift A := by
  ext x y; simp only [lift, Matrix.smul_apply, smul_eq_mul]; ring

lemma lift_pin (A B : Op m) (s : Fin 6) : lift A * pinFirst s B = pinFirst s (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, lift, pinFirst]
  rw [sum_split]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_two]
  rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with hx | hx
  · simp only [hx, if_true, one_mul, Fin.zero_eta, if_neg (show ¬ (0 : Fin 2) = 1 by decide), zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; ring
  · simp only [hx, if_neg (show ¬ (1 : Fin 2) = 0 by decide), zero_mul, Finset.sum_const_zero,
      zero_add, if_true, one_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; ring

lemma pin_lift (A B : Op m) (s : Fin 6) : pinFirst s B * lift A = pinFirst s (B * A) := by
  ext x y
  simp only [Matrix.mul_apply, lift, pinFirst]
  rw [sum_split]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_two]
  rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with hy | hy
  · simp only [hy, if_true, one_mul, mul_one, if_neg (show ¬ (1 : Fin 2) = 0 by decide), zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; ring
  · simp only [hy, if_neg (show ¬ (0 : Fin 2) = 1 by decide), zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, if_true, one_mul, mul_one]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; ring

lemma conj_pin (Y B : Op m) (s : Fin 6) :
    lift Y * pinFirst s B * (lift Y)ᴴ = pinFirst s (Y * B * Yᴴ) := by
  rw [lift_pin, lift_ct, pin_lift]

lemma cons_tail_ne (a : Fin 2) (z : Config (m + 1)) (i : Fin (m + 1)) (hi : i ≠ 0) :
    (Fin.cons a (Fin.tail z) : Config (m + 1)) i = z i := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
  simp [Fin.cons_succ, Fin.tail]

lemma lift_restr (F : Op (m + 1)) (S : Set (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∉ S)
    (hF : IsSupportedOn F S) : F = lift (restr F) := by
  obtain ⟨OS, hOS⟩ := hF
  have hne : ∀ i : ↥S, i.1 ≠ 0 := fun i h => h0 (h ▸ i.2)
  ext x y
  simp only [lift, restr]
  by_cases hxy : x 0 = y 0
  · rw [if_pos hxy, one_mul, hOS x y, hOS]
    have hres : ∀ z : Config (m + 1), (fun i : ↥S => (Fin.cons 0 (Fin.tail z) : Config (m + 1)) i.1) =
        (fun i : ↥S => z i.1) := fun z => funext fun i => cons_tail_ne 0 z i.1 (hne i)
    rw [hres x, hres y]
    congr 1
    apply propext
    constructor
    · intro h i hi
      by_cases hi0 : i = 0
      · subst hi0; simp
      · rw [cons_tail_ne 0 x i hi0, cons_tail_ne 0 y i hi0]; exact h i hi
    · intro h i hi
      by_cases hi0 : i = 0
      · subst hi0; exact hxy
      · have := h i hi
        rwa [cons_tail_ne 0 x i hi0, cons_tail_ne 0 y i hi0] at this
  · rw [if_neg hxy, zero_mul, hOS x y, if_neg]
    intro h
    exact hxy (h 0 h0)

lemma lift_list (l : List (Op m)) : (l.map lift).prod = lift l.prod := by
  induction l with
  | nil => simp [lift_one]
  | cons A l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, lift_mul]

lemma prod_split (X : ℕ → Op (m + 1)) :
    ((List.range' 1 (m + 1)).map X).reverse.prod =
      ((List.range' 2 m).map X).reverse.prod * X 1 := by
  rw [List.range'_succ]
  simp [List.reverse_cons, List.prod_append]

lemma prod_lift (X : ℕ → Op (m + 1)) (X' : ℕ → Op m)
    (h : ∀ i ∈ Finset.Icc 1 m, X (i + 1) = lift (X' i)) :
    ((List.range' 2 m).map X).reverse.prod = lift (((List.range' 1 m).map X').reverse.prod) := by
  have h1 : (List.range' 2 m).map X = ((List.range' 1 m).map X').map lift := by
    rw [List.map_map]
    have : List.range' 2 m = (List.range' 1 m).map (· + 1) := by
      rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp]
      omega
    rw [this, List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range'_1] at hi
    simp only [Function.comp]
    exact h i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
  rw [h1, ← List.map_reverse, lift_list]

lemma restr_supp (F : Op (m + 1)) (a b : ℕ) (ha : 2 ≤ a)
    (hF : IsSupportedOn F (siteSet (m + 1) a b)) : IsSupportedOn (restr F) (siteSet m (a - 1) (b - 1)) := by
  obtain ⟨OS, hOS⟩ := hF
  have hmem : ∀ i' : Fin m, i'.succ ∈ siteSet (m + 1) a b ↔ i' ∈ siteSet m (a - 1) (b - 1) := by
    intro i'
    simp only [siteSet, Set.mem_setOf_eq, Fin.val_succ]
    omega
  have hne : ∀ i : ↥(siteSet (m + 1) a b), i.1 ≠ 0 := by
    intro i h
    have := i.2
    rw [h] at this
    simp only [siteSet, Set.mem_setOf_eq, Fin.val_zero] at this
    omega
  let pr : ↥(siteSet (m + 1) a b) → ↥(siteSet m (a - 1) (b - 1)) := fun i =>
    ⟨i.1.pred (hne i), (hmem _).mp (by rw [Fin.succ_pred]; exact i.2)⟩
  refine ⟨fun u v => OS (fun i => u (pr i)) (fun i => v (pr i)), fun x' y' => ?_⟩
  simp only [restr]
  rw [hOS]
  have hcond : (∀ i, i ∉ siteSet (m + 1) a b →
      (Fin.cons 0 x' : Config (m + 1)) i = (Fin.cons 0 y' : Config (m + 1)) i) ↔
      (∀ i', i' ∉ siteSet m (a - 1) (b - 1) → x' i' = y' i') := by
    constructor
    · intro h i' hi'
      have := h i'.succ (fun hs => hi' ((hmem i').mp hs))
      simpa using this
    · intro h i hi
      by_cases hi0 : i = 0
      · subst hi0; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        simp only [Fin.cons_succ]
        exact h j (fun hj => hi ((hmem j).mpr hj))
  have harg : ∀ z' : Config m, (fun i : ↥(siteSet (m + 1) a b) => (Fin.cons 0 z' : Config (m + 1)) i.1) =
      (fun i => (fun i' : ↥(siteSet m (a - 1) (b - 1)) => z' i') (pr i)) := by
    intro z'
    funext i
    simp only [pr]
    have h := Fin.succ_pred i.1 (hne i)
    rw [show (Fin.cons 0 z' : Config (m + 1)) i.1 =
      (Fin.cons 0 z' : Config (m + 1)) ((i.1.pred (hne i)).succ) by rw [h], Fin.cons_succ]
  by_cases hc : ∀ i', i' ∉ siteSet m (a - 1) (b - 1) → x' i' = y' i'
  · rw [if_pos (hcond.mpr hc), if_pos hc, harg x', harg y']
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]

/-- the embedding `v ↦ |0⟩ ⊗ v` -/
noncomputable def emb (v : EuclideanSpace ℂ (Config m)) : EuclideanSpace ℂ (Config (m + 1)) :=
  WithLp.toLp 2 (fun x => if x 0 = 0 then v (Fin.tail x) else 0)

lemma emb_norm (v : EuclideanSpace ℂ (Config m)) : ‖emb v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [sum_split, Fin.sum_univ_two]
  simp [emb, Fin.cons_zero, Fin.tail_cons]

lemma emb_apply (B : Op m) (v : EuclideanSpace ℂ (Config m)) :
    Matrix.toEuclideanCLM (n := Config (m + 1)) (𝕜 := ℂ) (lift B) (emb v) =
      emb (Matrix.toEuclideanCLM (n := Config m) (𝕜 := ℂ) B v) := by
  ext x
  have h1 : (Matrix.toEuclideanCLM (n := Config (m + 1)) (𝕜 := ℂ) (lift B) (emb v)) x =
      ((lift B) *ᵥ WithLp.ofLp (emb v)) x := by
    rw [← Matrix.ofLp_toEuclideanCLM]
  have h2 : (emb (Matrix.toEuclideanCLM (n := Config m) (𝕜 := ℂ) B v)) x =
      if x 0 = 0 then (B *ᵥ WithLp.ofLp v) (Fin.tail x) else 0 := by
    simp only [emb]
    rw [← Matrix.ofLp_toEuclideanCLM]
  rw [h1, h2]
  simp only [Matrix.mulVec, dotProduct, lift, emb]
  rw [sum_split]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_two]
  by_cases hx : x 0 = 0
  · simp [hx]
  · have hx1 : x 0 = 1 := by
      rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h
      · exact absurd h hx
      · exact h
    simp [hx1]

lemma opNorm_le_lift (B : Op m) : opNorm B ≤ opNorm (lift B) := by
  unfold opNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← emb_norm (Matrix.toEuclideanCLM (n := Config m) (𝕜 := ℂ) B v), ← emb_apply, ← emb_norm v]
  exact ContinuousLinearMap.le_opNorm _ _

lemma cone_add {A B : Op m} (hA : InStabCone A) (hB : InStabCone B) : InStabCone (A + B) := by
  obtain ⟨wA, hwA, rfl⟩ := hA
  obtain ⟨wB, hwB, rfl⟩ := hB
  refine ⟨fun s => wA s + wB s, fun s => add_nonneg (hwA s) (hwB s), ?_⟩
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  push_cast
  rw [add_smul]

lemma cone_smul {A : Op m} (c : ℝ) (hc : 0 ≤ c) (hA : InStabCone A) :
    InStabCone ((c : ℂ) • A) := by
  obtain ⟨w, hw, rfl⟩ := hA
  refine ⟨fun s => c * w s, fun s => mul_nonneg hc (hw s), ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  push_cast
  rw [smul_smul]

lemma cone_zero : InStabCone (0 : Op m) := ⟨fun _ => 0, fun _ => le_refl _, by simp⟩

lemma cone_sum {ι : Type} (t : Finset ι) (A : ι → Op m) (h : ∀ i ∈ t, InStabCone (A i)) :
    InStabCone (∑ i ∈ t, A i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (cone_zero (m := m))
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact cone_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma stabProj_cons (s : Fin 6) (t : Fin m → Fin 6) :
    stabProj (Fin.cons s t : Fin (m + 1) → Fin 6) = pinFirst s (stabProj t) := by
  ext x y
  simp only [stabProj, productProj, pinFirst]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

lemma pin_smul (s : Fin 6) (c : ℂ) (B : Op m) : pinFirst s (c • B) = c • pinFirst s B := by
  ext x y; simp only [pinFirst, Matrix.smul_apply, smul_eq_mul]; ring

lemma pin_sum (s : Fin 6) {ι : Type} (t : Finset ι) (B : ι → Op m) :
    pinFirst s (∑ i ∈ t, B i) = ∑ i ∈ t, pinFirst s (B i) := by
  ext x y
  simp only [pinFirst, Matrix.sum_apply, Finset.mul_sum]

lemma cone_pin (s : Fin 6) {B : Op m} (hB : InStabCone B) : InStabCone (pinFirst s B) := by
  obtain ⟨w, hw, rfl⟩ := hB
  refine ⟨fun u => if u 0 = s then w (Fin.tail u) else 0, fun u => by
    by_cases h : u 0 = s
    · simp only [h, if_true]; exact hw _
    · simp only [h, if_false]; exact le_refl _, ?_⟩
  rw [pin_sum]
  rw [sum_split_gen (m := m) (f := fun u : Fin (m + 1) → Fin 6 =>
    (((if u 0 = s then w (Fin.tail u) else 0 : ℝ)) : ℂ) • stabProj u)]
  rw [Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro t _
    simp only [Fin.cons_zero, Fin.tail_cons, if_true]
    rw [stabProj_cons, pin_smul]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro t _
    simp [Fin.cons_zero, hb]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma restr_lift (B : Op m) : restr (lift B) = B := by
  ext x y
  simp [restr, lift, Fin.cons_zero, Fin.tail_cons]

lemma lift_sum {ι : Type} (t : Finset ι) (A : ι → Op m) :
    lift (∑ i ∈ t, A i) = ∑ i ∈ t, lift (A i) := by
  ext x y
  simp only [lift, Matrix.sum_apply, Finset.mul_sum]

end T63Aux

open T63Aux in
theorem claim (m : ℕ) : ∀ (γ : ℝ), γ ≤ 1 / 56 → ∀ (X : ℕ → Op m) (F : ℕ → ℕ → Op m),
    (∀ i ∈ Finset.Icc 1 m, X i = 1 + ∑ ℓ ∈ Finset.Icc 1 (m - i + 1), F i ℓ) →
    (∀ i ∈ Finset.Icc 1 m, ∀ ℓ ∈ Finset.Icc 1 (m - i + 1),
      IsSupportedOn (F i ℓ) (siteSet m i (i + ℓ - 1)) ∧ opNorm (F i ℓ) ≤ γ ^ ℓ) →
    ∀ (a : ℕ), a ≤ m → ∀ (A : Fin m → Fin 4), PauliSupportedIn A a → ∀ (c : ℝ),
    |c| ≤ (1 / 7 : ℝ) ^ a →
    InStabCone (((List.range' 1 m).map X).reverse.prod * (1 + (c : ℂ) • pauliString A) *
      (((List.range' 1 m).map X).reverse.prod)ᴴ) := by
  induction m with
  | zero =>
    intro γ _ X F _ _ a ha A _ c hc
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [List.range'_zero, List.map_nil, List.reverse_nil, List.prod_nil, one_mul,
      Matrix.conjTranspose_one, mul_one]
    have hS : pauliString A = (1 : Op 0) := by
      ext x y
      simp [pauliString, Matrix.one_apply, Subsingleton.elim x y]
    rw [hS]
    have hc1 : 0 ≤ 1 + c := by
      have : |c| ≤ 1 := by simpa using hc
      linarith [neg_abs_le c]
    have h1 : (1 : Op 0) + (c : ℂ) • 1 = ((1 + c : ℝ) : ℂ) • 1 := by
      push_cast
      rw [add_smul, one_smul]
    rw [h1]
    apply cone_smul _ hc1
    refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
    ext x y
    simp [stabProj, productProj, Matrix.sum_apply, Matrix.one_apply, Subsingleton.elim x y]
  | succ m ih =>
    intro γ hγ X F hX hF a ha A hA c hc
    have hQ : IsQuasilocalPerturbation γ (X 1) := by
      refine ⟨by linarith, F 1, fun j hj => ?_, ?_⟩
      · have := hF 1 (by simp) j (by simpa using hj)
        rw [show 1 + j - 1 = j by omega] at this
        exact this
      · have := hX 1 (by simp)
        rwa [show m + 1 - 1 + 1 = m + 1 by omega] at this
    obtain ⟨N, w, s, b, B, cj, hw, hb, hB, hcj, heq⟩ :=
      ThermalMPSChain.lemma_6_6 m a ha A hA c hc γ hγ (X 1) hQ
    set X' : ℕ → Op m := fun i => restr (X (i + 1)) with hX'
    set F' : ℕ → ℕ → Op m := fun i ℓ => restr (F (i + 1) ℓ) with hF'
    have hlift : ∀ i ∈ Finset.Icc 1 m, ∀ ℓ ∈ Finset.Icc 1 (m - i + 1),
        F (i + 1) ℓ = lift (F' i ℓ) := by
      intro i hi ℓ hℓ
      have hi' : i + 1 ∈ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc] at hi ⊢; omega
      have hℓ' : ℓ ∈ Finset.Icc 1 (m + 1 - (i + 1) + 1) := by
        simp only [Finset.mem_Icc] at hℓ ⊢; omega
      apply lift_restr _ (siteSet (m + 1) (i + 1) (i + 1 + ℓ - 1))
      · simp only [siteSet, Set.mem_setOf_eq, Fin.val_zero]
        simp only [Finset.mem_Icc] at hi
        omega
      · exact (hF (i + 1) hi' ℓ hℓ').1
    have hXi : ∀ i ∈ Finset.Icc 1 m,
        X (i + 1) = lift (1 + ∑ ℓ ∈ Finset.Icc 1 (m - i + 1), F' i ℓ) := by
      intro i hi
      have hi' : i + 1 ∈ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc] at hi ⊢; omega
      rw [hX (i + 1) hi', show m + 1 - (i + 1) + 1 = m - i + 1 by omega, lift_add, lift_one,
        lift_sum]
      congr 1
      exact Finset.sum_congr rfl (fun ℓ hℓ => hlift i hi ℓ hℓ)
    have hX'eq : ∀ i ∈ Finset.Icc 1 m, X' i = 1 + ∑ ℓ ∈ Finset.Icc 1 (m - i + 1), F' i ℓ := by
      intro i hi
      simp only [hX']
      rw [hXi i hi, restr_lift]
    have hXl : ∀ i ∈ Finset.Icc 1 m, X (i + 1) = lift (X' i) := by
      intro i hi
      rw [hX'eq i hi]
      exact hXi i hi
    have hF'' : ∀ i ∈ Finset.Icc 1 m, ∀ ℓ ∈ Finset.Icc 1 (m - i + 1),
        IsSupportedOn (F' i ℓ) (siteSet m i (i + ℓ - 1)) ∧ opNorm (F' i ℓ) ≤ γ ^ ℓ := by
      intro i hi ℓ hℓ
      have hi' : i + 1 ∈ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc] at hi ⊢; omega
      have hℓ' : ℓ ∈ Finset.Icc 1 (m + 1 - (i + 1) + 1) := by
        simp only [Finset.mem_Icc] at hℓ ⊢; omega
      have h1 := hF (i + 1) hi' ℓ hℓ'
      refine ⟨?_, ?_⟩
      · have hi1 := (Finset.mem_Icc.mp hi).1
        have hℓ1 := (Finset.mem_Icc.mp hℓ).1
        have := restr_supp (F (i + 1) ℓ) (i + 1) (i + 1 + ℓ - 1) (by omega) h1.1
        have e1 : i + 1 - 1 = i := by omega
        have e2 : i + 1 + ℓ - 1 - 1 = i + ℓ - 1 := by omega
        rw [e1, e2] at this
        exact this
      · calc opNorm (F' i ℓ) ≤ opNorm (lift (F' i ℓ)) := opNorm_le_lift _
          _ = opNorm (F (i + 1) ℓ) := by rw [← hlift i hi ℓ hℓ]
          _ ≤ γ ^ ℓ := h1.2
    have hW : ((List.range' 1 (m + 1)).map X).reverse.prod =
        lift (((List.range' 1 m).map X').reverse.prod) * X 1 := by
      rw [prod_split, prod_lift X X' hXl]
    rw [hW, Matrix.conjTranspose_mul]
    set L := lift (((List.range' 1 m).map X').reverse.prod) with hL
    have hassoc : L * X 1 * (1 + (c : ℂ) • pauliString A) * ((X 1)ᴴ * Lᴴ) =
        L * (X 1 * (1 + (c : ℂ) • pauliString A) * (X 1)ᴴ) * Lᴴ := by
      simp only [mul_assoc]
    rw [hassoc, heq, Finset.mul_sum, Finset.sum_mul]
    apply cone_sum
    intro j _
    rw [mul_smul_comm, smul_mul_assoc, hL, conj_pin]
    apply cone_smul _ (hw j)
    apply cone_pin
    have hbj := Finset.mem_Icc.mp (hb j)
    exact ih γ hγ X' F' hX'eq hF'' (b j - 1) (by omega) (B j)
      (fun i hi => hB j i (by omega)) (cj j) (hcj j)

/-- **Theorem 6.3 (Staircases of quasilocal perturbations of the identity are separable).**
arXiv:2602.13386v2, Theorem 6.3, p. 15.

Let `γ ≤ 1/56` and let `X_1, …, X_n` be operators on `n ≥ 1` qubits with
`X_i = I + ∑_{ℓ=1}^{n-i+1} F^{(i)}_ℓ`, `supp F^{(i)}_ℓ ⊆ [i, i + ℓ - 1]` and `‖F^{(i)}_ℓ‖ ≤ γ^ℓ`
(the `X_i` are not assumed Hermitian). Then `(X_n X_{n-1} ⋯ X_1)(X_n X_{n-1} ⋯ X_1)†` is a
nonnegative linear combination of stabilizer product states.

**Formalization Note.** `X_n ⋯ X_1` is `((List.range' 1 n).map X).reverse.prod`. -/
theorem solution (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (hγ : γ ≤ 1 / 56) (X : ℕ → Op n)
    (F : ℕ → ℕ → Op n)
    (hX : ∀ i ∈ Finset.Icc 1 n, X i = 1 + ∑ ℓ ∈ Finset.Icc 1 (n - i + 1), F i ℓ)
    (hF : ∀ i ∈ Finset.Icc 1 n, ∀ ℓ ∈ Finset.Icc 1 (n - i + 1),
      IsSupportedOn (F i ℓ) (siteSet n i (i + ℓ - 1)) ∧ opNorm (F i ℓ) ≤ γ ^ ℓ) :
    InStabCone (((List.range' 1 n).map X).reverse.prod *
      (((List.range' 1 n).map X).reverse.prod)ᴴ) := by
  have := claim n γ hγ X F hX hF 0 (Nat.zero_le n) 0 (fun _ _ => rfl) 0 (by simp)
  simpa using this
