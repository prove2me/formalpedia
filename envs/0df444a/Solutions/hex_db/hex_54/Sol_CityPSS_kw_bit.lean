-- Prove2me | solution 1 for CityPSS.kw_bit
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:51.02903+00:00
-- url     : https://prove2.me/submissions/85d6f57c-89c8-4be8-a567-5b2877213a52

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS.Sol

/-! ### from Basic -/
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

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ w, E w) :
    prob E = 1 := by
  classical
  unfold prob
  have : (Finset.univ.filter E) = Finset.univ := by
    ext w; simp [h w]
  rw [this, Finset.card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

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

/-! ## OComp lemmas -/

lemma run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (k : α → OComp Q R β) (s : S) :
    (c.bind k).run O s = (k (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k' ih => exact ih _ _

lemma queryAll_length {Q R A S : Type} (O : S → Q → R × S) (tag : A → Q) (l : List A)
    (s : S) : ((queryAll tag l).run O s).1.length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [queryAll, OComp.run, run_bind]
    simp [ih]

/-! ### from Easy -/
theorem pss_correct' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {M Rs W Γ : Type} [AddCommGroup Rs] (f : G ≃* G) (enc : G ≃ W × Rs × Γ)
    (h : M × Rs → W) (g : W → Rs × Γ) (m : M) (r : Rs) :
    pssVerify f enc h g m (pssSign f enc h g m r) ∧
      (enc (f (pssSign f enc h g m r))).2.1 - (g (enc (f (pssSign f enc h g m r))).1).1 = r := by
  simp [pssVerify, pssSign]

theorem prog_uniform' {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {P : Type}
    [Fintype P] [DecidableEq P] (f : G ≃* G) (y : G) (c : P → Bool) (E : (P → G) → Prop) :
    prob (fun s : P → G => E (fun p => if c p then y * f (s p) else f (s p))) = prob E := by
  let e : (P → G) ≃ (P → G) := Equiv.piCongrRight (fun p =>
    if c p then f.toEquiv.trans (Equiv.mulLeft y) else f.toEquiv)
  have he : ∀ s : P → G, e s = fun p => if c p then y * f (s p) else f (s p) := by
    intro s; funext p
    by_cases hc : c p <;> simp [e, hc]
  rw [← prob_equiv e E]
  simp only [he]

section FDH
variable {G : Type} [CommGroup G] {M : Type}

lemma queryAll_inl_fdh (f : G ≃* G) (H : M → G) (l : List M) (L : List M) :
    (queryAll Sum.inl l).run (fdhO f H) L = (l.map H, L) := by
  induction l generalizing L with
  | nil => rfl
  | cons a as ih =>
    simp only [queryAll, OComp.run, run_bind]
    simp [ih, fdhO]

lemma queryAll_inr_fdh (f : G ≃* G) (H : M → G) (l : List M) (L : List M) :
    (queryAll Sum.inr l).run (fdhO f H) L = (l.map (fun m => f.symm (H m)), L ++ l) := by
  induction l generalizing L with
  | nil => simp [queryAll, OComp.run]
  | cons a as ih =>
    simp only [queryAll, OComp.run, run_bind]
    simp [ih, fdhO]

lemma mem_others {q : ℕ} (i j : Fin (q + 1)) : j ∈ others i ↔ j ≠ i := by
  simp [others]

lemma zip_map_self {α β : Type*} (l : List α) (g : α → β) :
    l.zip (l.map g) = l.map (fun a => (a, g a)) := by
  induction l <;> simp_all

lemma getD_map_ofFn {q : ℕ} (msgs : Fin (q + 1) → M) (H : M → G) (j : Fin (q + 1)) :
    ((List.ofFn msgs).map H).getD j.val 1 = H (msgs j) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, dif_pos j.isLt]
  rfl

lemma allValid_honest [DecidableEq G] (f : G ≃* G) {q : ℕ} (msgs : Fin (q + 1) → M) (H : M → G)
    (i : Fin (q + 1)) :
    allValid f ((List.ofFn msgs).map H) i
      (((others i).map msgs).map (fun m => f.symm (H m))) = true := by
  unfold allValid
  rw [List.all_eq_true, List.map_map, zip_map_self]
  intro p hp
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  simp only [getD_map_ofFn, Function.comp, MulEquiv.apply_symm_apply, decide_true]

theorem ideal_wins' [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] (f : G ≃* G) (q : ℕ) (msgs : Fin (q + 1) → M)
    (hm : Function.Injective msgs) :
    advFDH f (idealForger f q msgs) = 1 := by
  unfold advFDH
  apply prob_true
  rintro ⟨i, H⟩
  simp only [fdhWins, idealForger, run_bind, queryAll_inl_fdh, queryAll_inr_fdh, OComp.run]
  have hv := allValid_honest f msgs H (i : Fin (q + 1))
  simp only [hv]
  simp only [if_true, getD_map_ofFn, MulEquiv.apply_symm_apply, true_and, List.nil_append,
    List.mem_map, not_exists, not_and]
  exact ⟨getD_map_ofFn msgs H (i : Fin (q + 1)),
    fun j hj hji => (mem_others (i : Fin (q + 1)) j).1 hj (hm hji)⟩

end FDH

/-! ### from Kw -/
section KW
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type} [Fintype M]
  [DecidableEq M]

lemma kw_prefix (f : G ≃* G) (H : Bool × M → G) (c : M → Bool) {α : Type}
    (comp : OComp (KWQ M) (KWR G) α) (L0 : List M) :
    L0 <+: (comp.run (kwO f H c) L0).2 := by
  induction comp generalizing L0 with
  | ret a => exact List.prefix_refl _
  | query qq k ih =>
    rcases qq with p | m
    · exact ih _ L0
    · exact (List.prefix_append L0 [m]).trans (ih _ _)

lemma kw_run_eq (f : G ≃* G) (H : Bool × M → G) (c c' : M → Bool) {α : Type}
    (comp : OComp (KWQ M) (KWR G) α) (L0 : List M)
    (h : ∀ m ∈ (comp.run (kwO f H c) L0).2, c m = c' m) :
    comp.run (kwO f H c') L0 = comp.run (kwO f H c) L0 := by
  induction comp generalizing L0 with
  | ret a => rfl
  | query qq k ih =>
    rcases qq with p | m
    · exact ih _ L0 h
    · have hm : c m = c' m := by
        apply h
        have := kw_prefix f H c (k (kwO f H c L0 (.inr m)).1) (L0 ++ [m])
        exact this.subset (by simp)
      simp only [OComp.run, kwO, ← hm] at h ⊢
      exact ih _ _ h

def kwOut (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G))
    (w : A.Ω × (Bool × M → G) × (M → Bool)) : (M × Bool × G) × List M :=
  (A.comp w.1).run (kwO f w.2.1 w.2.2) []

omit [Fintype G] [Fintype M] in
lemma kwWins_iff (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G)) w :
    kwWins f A w ↔ f (kwOut f A w).1.2.2 = w.2.1 ((kwOut f A w).1.2.1, (kwOut f A w).1.1) ∧
      (kwOut f A w).1.1 ∉ (kwOut f A w).2 := Iff.rfl

def flipAt (c : M → Bool) (m : M) : M → Bool := Function.update c m (!c m)

omit [Fintype M] in
lemma flipAt_flipAt (c : M → Bool) (m : M) : flipAt (flipAt c m) m = c := by
  funext a; by_cases h : a = m
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

def kwφ (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G))
    (w : A.Ω × (Bool × M → G) × (M → Bool)) : A.Ω × (Bool × M → G) × (M → Bool) :=
  (w.1, w.2.1, flipAt w.2.2 (kwOut f A w).1.1)

/-- The forger's half: exactly half of the winning runs have `β* ≠ c m*`. -/
lemma kw_half (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G)) :
    prob (fun w : A.Ω × (Bool × M → G) × (M → Bool) => kwWins f A w ∧
      (kwOut f A w).1.2.1 ≠ w.2.2 (kwOut f A w).1.1) = advKW f A / 2 := by
  classical
  have hφ : ∀ w, kwWins f A w → kwOut f A (kwφ f A w) = kwOut f A w := by
    intro w hw
    apply kw_run_eq
    intro m hm
    have : m ≠ (kwOut f A w).1.1 := fun h => ((kwWins_iff f A w).1 hw).2 (h ▸ hm)
    exact (Function.update_of_ne this _ _).symm
  have hwin : ∀ w, kwWins f A w → kwWins f A (kwφ f A w) := by
    intro w hw
    have h1 := hφ w hw
    rw [kwWins_iff] at hw ⊢
    rw [h1]
    exact hw
  have hφφ : ∀ w, kwWins f A w → kwφ f A (kwφ f A w) = w := by
    intro w hw
    have h1 := hφ w hw
    obtain ⟨ω, H, c⟩ := w
    show (ω, H, flipAt (flipAt c _) (kwOut f A (kwφ f A (ω, H, c))).1.1) = _
    rw [h1, flipAt_flipAt]
  have hflip : ∀ w, kwWins f A w → ((kwOut f A (kwφ f A w)).1.2.1 ≠
      (kwφ f A w).2.2 (kwOut f A (kwφ f A w)).1.1 ↔
      ¬ (kwOut f A w).1.2.1 ≠ w.2.2 (kwOut f A w).1.1) := by
    intro w hw
    rw [hφ w hw]
    show _ ≠ flipAt w.2.2 _ _ ↔ _
    simp only [flipAt, Function.update_self]
    cases (kwOut f A w).1.2.1 <;> cases w.2.2 (kwOut f A w).1.1 <;> simp
  set S := Finset.univ.filter (kwWins f A)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun w => (kwOut f A w).1.2.1 ≠ w.2.2 (kwOut f A w).1.1)
  have hbij : (S.filter (fun w => (kwOut f A w).1.2.1 ≠ w.2.2 (kwOut f A w).1.1)).card =
      (S.filter (fun w => ¬ (kwOut f A w).1.2.1 ≠ w.2.2 (kwOut f A w).1.1)).card := by
    apply Finset.card_nbij' (kwφ f A) (kwφ f A)
    · intro w hw
      simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw ⊢
      exact ⟨hwin w hw.1, fun h => (hflip w hw.1).1 h hw.2⟩
    · intro w hw
      simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw ⊢
      refine ⟨hwin w hw.1, ?_⟩
      exact (hflip w hw.1).2 hw.2
    · intro w hw
      simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw
      exact hφφ w hw.1
    · intro w hw
      simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw
      exact hφφ w hw.1
  unfold advKW prob
  rw [Finset.filter_filter] at hsplit hbij
  rw [eq_div_iff two_ne_zero, div_mul_eq_mul_div]
  congr 1
  norm_cast
  rw [← hsplit, ← hbij]
  ring

/-- The programmed oracle of `kwRed`, as a bijection of `s`. -/
def kwH (f : G ≃* G) (c : M → Bool) (y : G) : (Bool × M → G) ≃ (Bool × M → G) :=
  Equiv.piCongrRight fun p => if p.1 = c p.2 then f.toEquiv else f.toEquiv.trans (Equiv.mulLeft y)

omit [Fintype G] [DecidableEq G] [Fintype M] in
lemma kwH_apply (f : G ≃* G) (c : M → Bool) (y : G) (s : Bool × M → G) (p : Bool × M) :
    kwH f c y s p = if p.1 = c p.2 then f (s p) else y * f (s p) := by
  by_cases h : p.1 = c p.2 <;> simp [kwH, h]

omit [Fintype G] [Fintype M] in
lemma kwSimO_eq (f : G ≃* G) (y : G) (c : M → Bool) (s : Bool × M → G) :
    kwSimO f y c s = kwO f (kwH f c y s) c := by
  funext L qq
  rcases qq with p | m
  · simp [kwSimO, kwO, kwH_apply]
  · simp [kwSimO, kwO, kwH_apply]

theorem kw_bit' (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G)) :
    advKW f A ≤ 2 * advOW f (kwRed f A) := by
  classical
  let e : (A.Ω × (M → Bool) × (Bool × M → G)) × G ≃ (A.Ω × (Bool × M → G) × (M → Bool)) × G :=
    { toFun := fun w => ((w.1.1, kwH f w.1.2.1 (f w.2) w.1.2.2, w.1.2.1), w.2)
      invFun := fun w => ((w.1.1, w.1.2.2, (kwH f w.1.2.2 (f w.2)).symm w.1.2.1), w.2)
      left_inv := by intro w; simp
      right_inv := by intro w; simp }
  have hE : advKW f A / 2 ≤ advOW f (kwRed f A) := by
    rw [← kw_half f A, ← prob_fst (B := G), ← prob_equiv e]
    unfold advOW
    apply prob_mono
    rintro ⟨⟨ω, c, s⟩, x⟩ ⟨hw, hne⟩
    simp only [e, Equiv.coe_fn_mk] at hw hne
    rw [kwWins_iff] at hw
    show (A.comp ω).run (kwSimO f (f x) c s) [] |>.1.2.2 *
      (s (((A.comp ω).run (kwSimO f (f x) c s) []).1.2.1,
        ((A.comp ω).run (kwSimO f (f x) c s) []).1.1))⁻¹ = x
    rw [kwSimO_eq]
    change (kwOut f A (ω, kwH f c (f x) s, c)).1.2.2 * (s ((kwOut f A (ω, kwH f c (f x) s, c)).1.2.1,
        (kwOut f A (ω, kwH f c (f x) s, c)).1.1))⁻¹ = x
    have h1 := hw.1
    simp only at h1 hne
    rw [kwH_apply, if_neg hne] at h1
    apply f.injective
    rw [map_mul, map_inv, h1]
    group
  linarith

end KW

end CityPSS.Sol

open CityPSS CityPSS.Sol in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type} [Fintype M]
    [DecidableEq M] (f : G ≃* G) (A : OAdv (KWQ M) (KWR G) (M × Bool × G)) :
    advKW f A ≤ 2 * advOW f (kwRed f A) :=
  kw_bit' f A
