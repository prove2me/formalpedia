-- Prove2me | solution 1 for CityOneMore.ct_kt_equiv
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:45:25.898896+00:00
-- url     : https://prove2.me/submissions/e02e6f09-bba1-4cf7-8d80-541722f84813

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

/-! ### from Basic -/
namespace CityOneMore.Sol

open Classical in
lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases (Fintype.card Ω).eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  gcongr
  exact h _

lemma prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    prob (fun w : A × B => E w.1) = prob E := by
  classical
  unfold prob
  have hc : (Finset.univ.filter (fun w : A × B => E w.1)).card =
      (Finset.univ.filter E).card * Fintype.card B := by
    rw [← Finset.card_univ, ← Finset.card_product, ← Finset.filter_product_left,
      Finset.univ_product_univ]
  rw [hc, Fintype.card_prod]
  have : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma prob_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
  unfold prob; congr

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  congr 1; funext w; exact propext (h w)

open Classical in
/-- Independence lower bound on a product space. -/
lemma prob_prod_ge {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop)
    (F : A → B → Prop) (α : ℝ) (h : ∀ a, E a → α ≤ prob (F a)) :
    α * prob E ≤ prob (fun w : A × B => E w.1 ∧ F w.1 w.2) := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rcases (Fintype.card A).eq_zero_or_pos with hA | hA
  · simp [hA]
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  rw [Nat.cast_mul, mul_div_assoc', div_le_div_iff₀ hA' (by positivity), Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  by_cases hE : E a
  · have hb := h a hE
    rw [prob_eq_sum, le_div_iff₀ hB] at hb
    have : (∑ y, if F a y then (1 : ℝ) else 0) =
        ∑ y, if (E (a, y).1 ∧ F (a, y).1 (a, y).2) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun y _ => by simp [hE])
    have h2 : (α * 1) * ((Fintype.card A : ℝ) * Fintype.card B) ≤
        (∑ y, if F a y then (1 : ℝ) else 0) * Fintype.card A := by nlinarith
    calc _ = α * 1 * ((Fintype.card A : ℝ) * Fintype.card B) := by rw [if_pos hE]
      _ ≤ _ := h2
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl (fun y _ => by by_cases hF : F a y <;> simp [hE, hF])
  · simp [hE]

/-! ## OComp lemmas -/

lemma run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (k : α → OComp Q R β) (s : S) :
    (c.bind k).run O s = (k (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k' ih => exact ih _ _

end CityOneMore.Sol

/-! ### from CtKtA -/
namespace CityOneMore.Sol

lemma prod_zpow_sum {G ι : Type} [CommGroup G] (s : Finset ι) (a : G) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add, ih]

/-- The solving step of `ctktRed` is correct when `det C` is coprime to `e`. -/
lemma solve_correct {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (φ : G ≃* G) (e : ℕ) (hφ : ∀ x, φ.symm x = x ^ e) {n m : ℕ}
    (ρ : Fin n → Fin (m + 1) → Fin e) (r : Fin n → G) (ybar : Fin (m + 1) → G)
    (out : (Fin (m + 1) → Fin n) × (Fin (m + 1) → G))
    (hx : ∀ i, out.2 i = φ (ctktTargets e ρ r ybar (out.1 i)))
    (hg : Int.gcd (Matrix.det (fun i k => ((ρ (out.1 i) k).val : ℤ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)) e = 1) (k : Fin (m + 1)) :
    ctktSolve e ρ r ybar out k = φ (ybar k) := by
  classical
  have hpe : ∀ x, φ (x ^ e) = x := fun x => by rw [← hφ]; simp
  have hyb : ∀ k, ybar k = φ (ybar k) ^ e := fun k => by rw [← hφ]; simp
  set C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun i k => ((ρ (out.1 i) k).val : ℤ) with hC
  have hz : ∀ i, out.2 i * (r (out.1 i))⁻¹ = ∏ l, φ (ybar l) ^ (C i l) := by
    intro i
    rw [hx i, ctktTargets, map_mul, hpe, mul_inv_cancel_right, map_prod]
    exact Finset.prod_congr rfl (fun l _ => by rw [map_pow, hC, zpow_natCast])
  have hw : ∏ i, (out.2 i * (r (out.1 i))⁻¹) ^ (C.adjugate k i) = φ (ybar k) ^ C.det := by
    simp only [hz, ← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    simp only [prod_zpow_sum]
    have hadj : ∀ l, ∑ i, C i l * C.adjugate k i = if k = l then C.det else 0 := by
      intro l
      have := congrFun (congrFun (Matrix.adjugate_mul C) k) l
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    simp only [hadj]
    rw [Finset.prod_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ k) h
  show (∏ i, (out.2 i * (r (out.1 i))⁻¹) ^ (C.adjugate k i)) ^ (Int.gcdA C.det e) *
    ybar k ^ (Int.gcdB C.det e) = φ (ybar k)
  rw [hw]
  rw [show ybar k ^ (Int.gcdB C.det e) = φ (ybar k) ^ ((e : ℤ) * Int.gcdB C.det e) from by
    rw [zpow_mul, zpow_natCast, ← hyb k]]
  rw [← zpow_mul, ← zpow_add, ← Int.gcd_eq_gcd_ab, hg]
  simp

section count
variable (e : ℕ) [Fact e.Prime]

/-- `Fin e ≃ ZMod e`. -/
def finZ : Fin e ≃ ZMod e where
  toFun x := (x.val : ZMod e)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv z := ZMod.natCast_zmod_val z

def matZ (k : ℕ) : (Fin k → Fin k → Fin e) ≃ Matrix (Fin k) (Fin k) (ZMod e) :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) (finZ e))

lemma gcd_iff_isUnit (k : ℕ) (C : Fin k → Fin k → Fin e) :
    Int.gcd (Matrix.det (fun i j => ((C i j).val : ℤ) : Matrix (Fin k) (Fin k) ℤ)) e = 1 ↔
      IsUnit (matZ e k C) := by
  have he : e.Prime := Fact.out
  set Cz : Matrix (Fin k) (Fin k) ℤ := fun i j => ((C i j).val : ℤ) with hCz
  have hmap : matZ e k C = Cz.map (Int.castRingHom (ZMod e)) := by
    ext i j
    show ((C i j).val : ZMod e) = ((((C i j).val : ℤ)) : ZMod e)
    simp
  have hdet : (matZ e k C).det = ((Cz.det : ℤ) : ZMod e) := by
    rw [hmap]
    exact ((Int.castRingHom (ZMod e)).map_det Cz).symm
  rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero, Ne,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  show Nat.gcd Cz.det.natAbs (e : ℤ).natAbs = 1 ↔ _
  rw [Int.natAbs_natCast, Nat.gcd_comm]
  exact he.coprime_iff_not_dvd

lemma card_isUnit (k : ℕ) [DecidablePred (fun M : Matrix (Fin k) (Fin k) (ZMod e) => IsUnit M)] :
    (Finset.univ.filter (fun M : Matrix (Fin k) (Fin k) (ZMod e) => IsUnit M)).card =
      ∏ i : Fin k, (e ^ k - e ^ (i : ℕ)) := by
  classical
  have h1 := Matrix.card_GL_field (𝔽 := ZMod e) k
  rw [ZMod.card] at h1
  rw [← h1, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine (Equiv.ofBijective (fun u : GL (Fin k) (ZMod e) =>
    (⟨u.1, u.isUnit⟩ : {M : Matrix (Fin k) (Fin k) (ZMod e) // IsUnit M})) ⟨?_, ?_⟩).symm
  · intro a b hab
    exact Units.ext (congrArg Subtype.val hab)
  · rintro ⟨M, hM⟩
    exact ⟨hM.unit, Subtype.ext hM.unit_spec⟩

lemma prod_real (k : ℕ) :
    ((∏ i : Fin k, (e ^ k - e ^ (i : ℕ)) : ℕ) : ℝ) / ((e : ℝ) ^ k) ^ k =
      ∏ i ∈ Finset.range k, (1 - 1 / (e : ℝ) ^ (i + 1)) := by
  have he : (0 : ℝ) < e := by exact_mod_cast (Fact.out : e.Prime).pos
  rw [Fin.prod_univ_eq_prod_range (fun i => e ^ k - e ^ i) k,
    ← Finset.prod_range_reflect (fun i => 1 - 1 / (e : ℝ) ^ (i + 1)) k, Nat.cast_prod]
  have : ((e : ℝ) ^ k) ^ k = ∏ _i ∈ Finset.range k, (e : ℝ) ^ k := by simp
  rw [this, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hle : e ^ i ≤ e ^ k := Nat.pow_le_pow_right (Fact.out : e.Prime).pos hi.le
  rw [Nat.cast_sub hle]
  push_cast
  have hk : k - 1 - i + 1 = k - i := by omega
  rw [hk, sub_div, div_self (by positivity)]
  congr 1
  have : (e : ℝ) ^ k = e ^ i * e ^ (k - i) := by rw [← pow_add]; congr 1; omega
  rw [this]
  field_simp

lemma prob_det [NeZero e] (k : ℕ) :
    prob (fun C : Fin k → Fin k → Fin e =>
      Int.gcd (Matrix.det (fun i j => ((C i j).val : ℤ) : Matrix (Fin k) (Fin k) ℤ)) e = 1) =
      ∏ i ∈ Finset.range k, (1 - 1 / (e : ℝ) ^ (i + 1)) := by
  classical
  rw [prob_congr (gcd_iff_isUnit e k), prob_equiv (matZ e k) (fun M => IsUnit M),
    prob_eq_card_div, card_isUnit, ← prod_real e k]
  congr 1
  rw [← Fintype.card_congr (matZ e k)]
  simp

end count

/-- Restricting a uniform function along an injection gives a uniform function. -/
lemma prob_comp_inj {N K R : Type} [Fintype N] [Fintype K] [Fintype R] [Nonempty R]
    [DecidableEq N] [DecidableEq K] (π : K → N) (hπ : Function.Injective π) (E : (K → R) → Prop) :
    prob (fun ρ : N → R => E (fun i => ρ (π i))) = prob E := by
  classical
  let e1 : (N → R) ≃ ({j // j ∈ Set.range π} → R) × ({j // ¬ j ∈ Set.range π} → R) :=
    Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range π) (fun _ => R)
  let e2 : ({j // j ∈ Set.range π} → R) ≃ (K → R) :=
    Equiv.arrowCongr (Equiv.ofInjective π hπ).symm (Equiv.refl R)
  let e : (N → R) ≃ (K → R) × ({j // ¬ j ∈ Set.range π} → R) :=
    e1.trans (Equiv.prodCongr e2 (Equiv.refl _))
  have he : ∀ ρ, (e ρ).1 = fun i => ρ (π i) := by
    intro ρ; funext i
    simp [e, e1, e2, Equiv.arrowCongr, Equiv.piEquivPiSubtypeProd]
  have := prob_equiv e (fun w => E w.1)
  simp only [he] at this
  rw [this, prob_fst]

end CityOneMore.Sol

/-! ### from CtKt -/
namespace CityOneMore.Sol

theorem ct_kt_equiv' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (gap : Bool) (φ : G ≃* G) (e : ℕ) [Fact e.Prime] [NeZero e]
    (hφ : ∀ x, φ.symm x = x ^ e) (n m : ℕ) (A : CTAdv G n m) (B : KTAdv G m) :
    (∏ i ∈ Finset.range (m + 1), (1 - 1 / (e : ℝ) ^ (i + 1))) * advCT gap φ n m A
        ≤ advKT gap φ m (ctktRed e n m A) ∧
      advKT gap φ m B ≤ advCT gap φ (m + 1) m (ktAsCt B) := by
  classical
  refine ⟨?_, ?_⟩
  · -- change of variables r ↦ y
    let T : (Fin n → Fin (m + 1) → Fin e) → (Fin (m + 1) → G) → (Fin n → G) ≃ (Fin n → G) :=
      fun ρ ybar => Equiv.piCongrRight
        (fun j => φ.symm.toEquiv.trans (Equiv.mulLeft (∏ k, ybar k ^ (ρ j k).val)))
    have hT : ∀ ρ ybar r, T ρ ybar r = ctktTargets e ρ r ybar := by
      intro ρ ybar r; funext j
      simp [T, ctktTargets, hφ]
    let Ψ : (A.Ω × (Fin n → Fin (m + 1) → Fin e) × (Fin n → G)) × (Fin (m + 1) → G) ≃
        (A.Ω × (Fin n → G)) × ((Fin n → Fin (m + 1) → Fin e) × (Fin (m + 1) → G)) :=
      { toFun := fun w => ((w.1.1, T w.1.2.1 w.2 w.1.2.2), (w.1.2.1, w.2))
        invFun := fun v => ((v.1.1, v.2.1, (T v.2.1 v.2.2).symm v.1.2), v.2.2)
        left_inv := by intro w; simp
        right_inv := by intro v; simp }
    let Gd : (Fin (m + 1) → Fin (m + 1) → Fin e) → Prop := fun C =>
      Int.gcd (Matrix.det (fun i k => ((C i k).val : ℤ) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)) e = 1
    let πf : A.Ω × (Fin n → G) → Fin (m + 1) → Fin n := fun a =>
      ((A.comp a.1 a.2).run (omO gap φ m) 0).1.1
    let E : A.Ω × (Fin n → G) → Prop := ctWins gap φ n m A
    let F : A.Ω × (Fin n → G) → (Fin n → Fin (m + 1) → Fin e) × (Fin (m + 1) → G) → Prop :=
      fun a b => Gd (fun i => b.1 (πf a i))
    have h1 : (∏ i ∈ Finset.range (m + 1), (1 - 1 / (e : ℝ) ^ (i + 1))) * prob E ≤
        prob (fun v : (A.Ω × (Fin n → G)) ×
          ((Fin n → Fin (m + 1) → Fin e) × (Fin (m + 1) → G)) => E v.1 ∧ F v.1 v.2) := by
      apply prob_prod_ge
      intro a ha
      have hinj : Function.Injective (πf a) := ha.1
      have := prob_fst (B := Fin (m + 1) → G)
        (fun ρ : Fin n → Fin (m + 1) → Fin e => Gd (fun i => ρ (πf a i)))
      show _ ≤ prob (fun b : (Fin n → Fin (m + 1) → Fin e) × (Fin (m + 1) → G) =>
        Gd (fun i => b.1 (πf a i)))
      rw [this, prob_comp_inj (πf a) hinj Gd]
      exact le_of_eq (prob_det e (m + 1)).symm
    have h2 : prob (fun v : (A.Ω × (Fin n → G)) ×
          ((Fin n → Fin (m + 1) → Fin e) × (Fin (m + 1) → G)) => E v.1 ∧ F v.1 v.2) ≤
        advKT gap φ m (ctktRed e n m A) := by
      rw [← prob_equiv Ψ]
      apply prob_mono
      rintro ⟨⟨ω, ρ, r⟩, ybar⟩ ⟨hE, hF⟩
      simp only [Ψ, Equiv.coe_fn_mk, hT] at hE hF
      intro k
      show (((A.comp ω (ctktTargets e ρ r ybar)).bind fun out =>
        OComp.ret (ctktSolve e ρ r ybar out)).run (omO gap φ m) 0).1 k = φ (ybar k)
      rw [run_bind]
      exact solve_correct φ e hφ ρ r ybar _ hE.2 hF k
    exact h1.trans h2
  · apply prob_mono
    intro w hw
    show Function.Injective _ ∧ _
    simp only [ktAsCt, run_bind, OComp.run]
    exact ⟨Function.injective_id, hw⟩

lemma prod_ge_aux (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 3) (s : ℕ) :
    1 - x - x ^ 2 + x ^ (s + 2) ≤ ∏ i ∈ Finset.range (s + 1), (1 - x ^ (i + 1)) := by
  have hx1 : x ≤ 1 := by linarith
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ]
    set P := ∏ i ∈ Finset.range (s + 1), (1 - x ^ (i + 1))
    set t := x ^ (s + 2) with ht
    have ht0 : 0 ≤ t := pow_nonneg hx0 _
    have ht2 : t ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx1 (by omega)
    have ht1 : t ≤ 1 := pow_le_one₀ hx0 hx1
    have e1 : x ^ (s + 1 + 2) = t * x := by rw [ht]; ring
    rw [e1]
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht2),
      mul_le_mul_of_nonneg_right ih (sub_nonneg.2 ht1)]

theorem ct_kt_five_ninths' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (gap : Bool) (φ : G ≃* G) (e : ℕ) [Fact e.Prime] [NeZero e] (he : 3 ≤ e)
    (hφ : ∀ x, φ.symm x = x ^ e) (n m : ℕ) (A : CTAdv G n m) :
    advCT gap φ n m A ≤ 9 / 5 * advKT gap φ m (ctktRed e n m A) := by
  have h := (ct_kt_equiv' gap φ e hφ n m A (ctktRed e n m A) |>.1)
  have he' : (3 : ℝ) ≤ e := by exact_mod_cast he
  have hx0 : (0 : ℝ) ≤ 1 / e := by positivity
  have hx : (1 : ℝ) / e ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) he'
  have hP := prod_ge_aux (1 / (e : ℝ)) hx0 hx m
  simp only [one_div_pow] at hP
  have hpow : (0 : ℝ) ≤ 1 / (e : ℝ) ^ (m + 2) := by positivity
  have h59 : (5 : ℝ) / 9 ≤ ∏ i ∈ Finset.range (m + 1), (1 - 1 / (e : ℝ) ^ (i + 1)) := by
    have : (1 : ℝ) / (e : ℝ) ^ 2 ≤ 1 / 9 := by
      rw [← one_div_pow]
      calc (1 / (e : ℝ)) ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ hx0 hx 2
        _ = 1 / 9 := by norm_num
    linarith
  have ha : 0 ≤ advCT gap φ n m A := prob_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h59 ha]

end CityOneMore.Sol

open CityOneMore CityOneMore.Sol in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (gap : Bool) (φ : G ≃* G) (e : ℕ) [Fact e.Prime] [NeZero e]
    (hφ : ∀ x, φ.symm x = x ^ e) (n m : ℕ) (A : CTAdv G n m) (B : KTAdv G m) :
    (∏ i ∈ Finset.range (m + 1), (1 - 1 / (e : ℝ) ^ (i + 1))) * advCT gap φ n m A
        ≤ advKT gap φ m (ctktRed e n m A) ∧
      advKT gap φ m B ≤ advCT gap φ (m + 1) m (ktAsCt B) :=
  ct_kt_equiv' gap φ e hφ n m A B
