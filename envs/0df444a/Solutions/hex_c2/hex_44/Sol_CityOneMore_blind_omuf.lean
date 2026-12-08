-- Prove2me | solution 1 for CityOneMore.blind_omuf
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:45:10.551006+00:00
-- url     : https://prove2.me/submissions/55404679-8ca9-4064-bf71-7ec4909ae457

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

/-! ### from Lazy -/
namespace CityOneMore.Sol

/-! Generic lazy-sampling layer: computations looking up a random (dependent) function. -/

inductive RC (P : Type) (V : P → Type) (α : Type) : Type
  | ret : α → RC P V α
  | look : (p : P) → (V p → RC P V α) → RC P V α

variable {P : Type} {V : P → Type}

def RC.bind {α β : Type} : RC P V α → (α → RC P V β) → RC P V β
  | .ret a, f => f a
  | .look p k, f => .look p (fun v => (k v).bind f)

def RC.eval {α : Type} (F : ∀ p, V p) : RC P V α → α
  | .ret a => a
  | .look p k => (k (F p)).eval F

abbrev Tab (P : Type) (V : P → Type) := ∀ p, Option (V p)

section
variable [DecidableEq P] [∀ p, Fintype (V p)]

noncomputable def RC.lz {α : Type} (φ : α → Tab P V → ℝ) : RC P V α → Tab P V → ℝ
  | .ret a, T => φ a T
  | .look p k, T =>
    match T p with
    | some v => (k v).lz φ T
    | none => (∑ v, (k v).lz φ (Function.update T p (some v))) / Fintype.card (V p)

omit [DecidableEq P] [∀ p, Fintype (V p)] in
@[simp] lemma eval_ret {α : Type} (F : ∀ p, V p) (a : α) : (RC.ret a : RC P V α).eval F = a := rfl

omit [DecidableEq P] [∀ p, Fintype (V p)] in
@[simp] lemma eval_look {α : Type} (F : ∀ p, V p) (p : P) (k : V p → RC P V α) :
    (RC.look p k).eval F = (k (F p)).eval F := rfl

omit [DecidableEq P] [∀ p, Fintype (V p)] in
lemma eval_bind {α β : Type} (F : ∀ p, V p) (c : RC P V α) (f : α → RC P V β) :
    (c.bind f).eval F = (f (c.eval F)).eval F := by
  induction c with
  | ret a => rfl
  | look p k ih => exact ih (F p)

@[simp] lemma lz_ret {α : Type} (φ : α → Tab P V → ℝ) (a : α) (T : Tab P V) :
    (RC.ret a : RC P V α).lz φ T = φ a T := rfl

lemma lz_some {α : Type} (φ : α → Tab P V → ℝ) (p : P) (k : V p → RC P V α) (T : Tab P V)
    (v : V p) (h : T p = some v) : (RC.look p k).lz φ T = (k v).lz φ T := by
  simp only [RC.lz, h]

lemma lz_none {α : Type} (φ : α → Tab P V → ℝ) (p : P) (k : V p → RC P V α) (T : Tab P V)
    (h : T p = none) : (RC.look p k).lz φ T =
      (∑ v, (k v).lz φ (Function.update T p (some v))) / Fintype.card (V p) := by
  simp only [RC.lz, h]

lemma lz_bind {α β : Type} (c : RC P V α) (f : α → RC P V β) (φ : β → Tab P V → ℝ) :
    ∀ T, (c.bind f).lz φ T = c.lz (fun a T' => (f a).lz φ T') T := by
  induction c with
  | ret a => intro T; rfl
  | look p k ih =>
    intro T
    cases h : T p with
    | some v => rw [lz_some _ _ _ _ v h]; exact (lz_some _ _ _ _ v h).trans (ih v T)
    | none =>
      rw [lz_none _ _ _ _ h]
      exact (lz_none _ _ _ _ h).trans (by simp only [ih])

lemma avg_mem01 {ι : Type} [Fintype ι] (X : ι → ℝ) (h : ∀ i, 0 ≤ X i ∧ X i ≤ 1) :
    0 ≤ (∑ i, X i) / Fintype.card ι ∧ (∑ i, X i) / Fintype.card ι ≤ 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) (Nat.cast_nonneg _)
  · rcases (Fintype.card ι).eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [div_le_one (by exact_mod_cast h0)]
      calc (∑ i, X i) ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h i).2
        _ = Fintype.card ι := by simp

lemma lz_mem01 {α : Type} (φ : α → Tab P V → ℝ) (hφ : ∀ a T, 0 ≤ φ a T ∧ φ a T ≤ 1)
    (c : RC P V α) : ∀ T, 0 ≤ c.lz φ T ∧ c.lz φ T ≤ 1 := by
  induction c with
  | ret a => intro T; exact hφ a T
  | look p k ih =>
    intro T
    cases h : T p with
    | some v => rw [lz_some _ _ _ _ v h]; exact ih v T
    | none => rw [lz_none _ _ _ _ h]; exact avg_mem01 _ (fun v => ih v _)

/-- Coins consistent with a table. -/
def consS [∀ p, DecidableEq (V p)] (T : Tab P V) (p : P) : Finset (V p) :=
  match T p with
  | some v => {v}
  | none => Finset.univ

variable [Fintype P]

lemma eager_lazy_aux [∀ p, DecidableEq (V p)] {α : Type} (φ : α → ℝ) (c : RC P V α) :
    ∀ T : Tab P V, ∑ F ∈ Fintype.piFinset (consS T), φ (c.eval F) =
      ((Fintype.piFinset (consS T)).card : ℝ) * c.lz (fun a _ => φ a) T := by
  classical
  induction c with
  | ret a => intro T; simp [Finset.sum_const, nsmul_eq_mul]
  | look p k ih =>
    intro T
    cases h : T p with
    | some v =>
      rw [lz_some _ _ _ _ v h, ← ih v T]
      apply Finset.sum_congr rfl
      intro F hF
      rw [Fintype.mem_piFinset] at hF
      have := hF p
      simp only [consS, h, Finset.mem_singleton] at this
      simp [this]
    | none =>
      rw [lz_none _ _ _ _ h]
      simp only [eval_look]
      rw [← Finset.sum_fiberwise (Fintype.piFinset (consS T)) (fun F => F p)]
      have key : ∀ v : V p, (Fintype.piFinset (consS T)).filter (fun F => F p = v) =
          Fintype.piFinset (consS (Function.update T p (some v))) := by
        intro v
        ext F
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨_, hv⟩ q
          by_cases hq : q = p
          · subst hq; simp [consS, hv]
          · simp only [consS, Function.update_of_ne hq]
            have := ‹∀ a, F a ∈ consS T a› q
            simpa [consS] using this
        · intro hF
          refine ⟨fun q => ?_, ?_⟩
          · by_cases hq : q = p
            · subst hq; simp [consS, h]
            · have := hF q
              simpa [consS, Function.update_of_ne hq] using this
          · have := hF p
            simpa [consS] using this
      have hcard : ∀ v : V p, ((Fintype.piFinset (consS T)).card : ℝ) =
          Fintype.card (V p) * (Fintype.piFinset (consS (Function.update T p (some v)))).card := by
        intro v
        simp only [Fintype.card_piFinset]
        push_cast
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.mul_prod_erase Finset.univ (fun q => ((consS (Function.update T p (some v)) q).card : ℝ))
            (Finset.mem_univ p)]
        have h1 : (consS T p).card = Fintype.card (V p) := by simp [consS, h]
        have h2 : (consS (Function.update T p (some v)) p).card = 1 := by simp [consS]
        rw [h1, h2, Nat.cast_one, one_mul]
        congr 1
        apply Finset.prod_congr rfl
        intro q hq
        have hq' : q ≠ p := Finset.ne_of_mem_erase hq
        simp [consS, Function.update_of_ne hq']
      have hsum : ∀ v : V p, ∑ F ∈ (Fintype.piFinset (consS T)).filter (fun F => F p = v),
          φ ((k (F p)).eval F) = ∑ F ∈ Fintype.piFinset (consS (Function.update T p (some v))),
          φ ((k v).eval F) := by
        intro v
        rw [key v]
        apply Finset.sum_congr rfl
        intro F hF
        rw [Fintype.mem_piFinset] at hF
        have := hF p
        simp [consS] at this
        rw [this]
      simp only [hsum, ih]
      rcases (Fintype.card (V p)).eq_zero_or_pos with h0 | h0
      · have : IsEmpty (V p) := Fintype.card_eq_zero_iff.mp h0
        simp
      · have h0' : (Fintype.card (V p) : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [hcard v]
        field_simp

/-- Eager sampling of a uniform function equals lazy sampling. -/
lemma eager_lazy {α : Type} (φ : α → ℝ) (c : RC P V α) :
    ∑ F : (∀ p, V p), φ (c.eval F) =
      (Fintype.card (∀ p, V p) : ℝ) * c.lz (fun a _ => φ a) (fun _ => none) := by
  classical
  have h := eager_lazy_aux (P := P) (V := V) φ c (fun _ => none)
  have hS : Fintype.piFinset (consS (fun _ => none : Tab P V)) = Finset.univ := by
    ext F; simp [consS]
  rw [hS, Finset.card_univ] at h
  exact h

end

/-! Running an oracle computation against an oracle implemented by lookups. -/

def runRC {Q R S α : Type} (O : S → Q → RC P V (R × S)) : OComp Q R α → S → RC P V (α × S)
  | .ret a, s => .ret (a, s)
  | .query q k, s => (O s q).bind (fun rs => runRC O (k rs.1) rs.2)

lemma eval_runRC {Q R S α : Type} (O : S → Q → RC P V (R × S)) (F : ∀ p, V p)
    (c : OComp Q R α) : ∀ s, (runRC O c s).eval F = c.run (fun s q => (O s q).eval F) s := by
  induction c with
  | ret a => intro s; rfl
  | query q k ih =>
    intro s
    simp only [runRC, eval_bind, OComp.run]
    exact ih _ _

lemma lz_runRC_query [DecidableEq P] [∀ p, Fintype (V p)] {Q R S α : Type}
    (O : S → Q → RC P V (R × S)) (φ : α × S → Tab P V → ℝ) (q : Q) (k : R → OComp Q R α)
    (s : S) (T : Tab P V) :
    (runRC O (.query q k) s).lz φ T =
      (O s q).lz (fun rs T' => (runRC O (k rs.1) rs.2).lz φ T') T := by
  simp only [runRC]
  exact lz_bind _ _ _ T

end CityOneMore.Sol

/-! ### from Rename -/
namespace CityOneMore.Sol

/-! ## `ins` -/

section ins
variable {K : Type} [DecidableEq K]

lemma ins_of_mem {T : List K} {x : K} (h : x ∈ T) : ins T x = T := by simp [ins, h]
lemma ins_of_notMem {T : List K} {x : K} (h : x ∉ T) : ins T x = T ++ [x] := by simp [ins, h]

lemma mem_ins_self (T : List K) (x : K) : x ∈ ins T x := by
  by_cases h : x ∈ T <;> simp [ins, h]

lemma mem_ins_of_mem {T : List K} {y : K} (x : K) (h : y ∈ T) : y ∈ ins T x := by
  by_cases hx : x ∈ T <;> simp [ins, hx, h]

lemma length_ins_le (T : List K) (x : K) : (ins T x).length ≤ T.length + 1 := by
  by_cases h : x ∈ T <;> simp [ins, h]

lemma idxOf_ins {T : List K} {y : K} (x : K) (h : y ∈ T) : (ins T x).idxOf y = T.idxOf y := by
  by_cases hx : x ∈ T
  · rw [ins_of_mem hx]
  · rw [ins_of_notMem hx, List.idxOf_append_of_mem h]

lemma mem_foldl_ins_of_mem {y : K} (l : List K) : ∀ {T : List K}, y ∈ T → y ∈ l.foldl ins T := by
  induction l with
  | nil => intro T h; exact h
  | cons a l ih => intro T h; exact ih (mem_ins_of_mem a h)

lemma mem_foldl_ins (l : List K) : ∀ (T : List K) {y : K}, y ∈ l → y ∈ l.foldl ins T := by
  induction l with
  | nil => intro T y h; simp at h
  | cons a l ih =>
    intro T y h
    rcases List.mem_cons.1 h with rfl | h
    · exact mem_foldl_ins_of_mem l (mem_ins_self T y)
    · exact ih _ h

lemma idxOf_foldl_ins {y : K} (l : List K) :
    ∀ {T : List K}, y ∈ T → (l.foldl ins T).idxOf y = T.idxOf y := by
  induction l with
  | nil => intro T h; rfl
  | cons a l ih => intro T h; rw [List.foldl_cons, ih (mem_ins_of_mem a h), idxOf_ins a h]

lemma length_foldl_ins (l : List K) : ∀ T : List K, (l.foldl ins T).length ≤ T.length + l.length := by
  induction l with
  | nil => intro T; simp
  | cons a l ih =>
    intro T
    have := ih (ins T a)
    have := length_ins_le T a
    simp only [List.foldl_cons, List.length_cons]
    omega

end ins

/-! ## Renaming the points of a lazily sampled function by order of first lookup -/

section rename
variable {M V : Type}

/-- `c` makes at most `d` lookups on every path. -/
def RC.le {α : Type} : RC M (fun _ => V) α → ℕ → Prop
  | .ret _, _ => True
  | .look _ _, 0 => False
  | .look _ k, d + 1 => ∀ v, (k v).le d

lemma RC.le_mono {α : Type} (c : RC M (fun _ => V) α) : ∀ {d d' : ℕ}, c.le d → d ≤ d' → c.le d' := by
  induction c with
  | ret a => intro d d' _ _; trivial
  | look p k ih =>
    intro d d' h hd
    cases d with
    | zero => exact absurd h (by simp [RC.le])
    | succ d =>
      cases d' with
      | zero => omega
      | succ d' => exact fun v => ih v (h v) (by omega)

lemma RC.le_bind {α β : Type} (c : RC M (fun _ => V) α) (f : α → RC M (fun _ => V) β) (d2 : ℕ)
    (hf : ∀ a, (f a).le d2) : ∀ {d1 : ℕ}, c.le d1 → (c.bind f).le (d1 + d2) := by
  induction c with
  | ret a => intro d1 _; exact RC.le_mono (f a) (hf a) (by omega)
  | look p k ih =>
    intro d1 h
    cases d1 with
    | zero => exact absurd h (by simp [RC.le])
    | succ d =>
      have : d + 1 + d2 = (d + d2) + 1 := by omega
      rw [this]
      exact fun v => ih v (h v)

variable [DecidableEq M]

/-- Evaluate `c` answering the `j`-th distinct looked-up point with `y j`. -/
def evalR {α : Type} (y : ℕ → V) : RC M (fun _ => V) α → List M → α × List M
  | .ret a, T => (a, T)
  | .look x k, T => evalR y (k (y ((ins T x).idxOf x))) (ins T x)

lemma evalR_bind {α β : Type} (y : ℕ → V) (c : RC M (fun _ => V) α)
    (f : α → RC M (fun _ => V) β) :
    ∀ T, evalR y (c.bind f) T = evalR y (f (evalR y c T).1) (evalR y c T).2 := by
  induction c with
  | ret a => intro T; rfl
  | look x k ih => intro T; exact ih _ _

lemma evalR_length {α : Type} (y : ℕ → V) (c : RC M (fun _ => V) α) :
    ∀ {d : ℕ} (T : List M), c.le d → (evalR y c T).2.length ≤ T.length + d := by
  induction c with
  | ret a => intro d T _; simp [evalR]
  | look x k ih =>
    intro d T h
    cases d with
    | zero => exact absurd h (by simp [RC.le])
    | succ d =>
      have h1 := ih (y ((ins T x).idxOf x)) (ins T x) (h _)
      have h2 := length_ins_le T x
      simp only [evalR]
      omega

/-- The renamed computation, looking up a function on `Fin n`. -/
def ren {α : Type} (n : ℕ) (d : V) :
    RC M (fun _ => V) α → List M → RC (Fin n) (fun _ => V) (α × List M)
  | .ret a, T => .ret (a, T)
  | .look x k, T =>
    if h : (ins T x).idxOf x < n then .look ⟨(ins T x).idxOf x, h⟩ (fun v => ren n d (k v) (ins T x))
    else ren n d (k d) (ins T x)

lemma ren_look_pos {α : Type} (n : ℕ) (d : V) (x : M) (k : V → RC M (fun _ => V) α) (T : List M)
    (h : (ins T x).idxOf x < n) :
    ren n d (.look x k) T = .look ⟨(ins T x).idxOf x, h⟩ (fun v => ren n d (k v) (ins T x)) := by
  simp only [ren, dif_pos h]

lemma eval_ren {α : Type} (n : ℕ) (d : V) (y : Fin n → V) (c : RC M (fun _ => V) α) :
    ∀ T, (ren n d c T).eval y = evalR (fun j => if h : j < n then y ⟨j, h⟩ else d) c T := by
  induction c with
  | ret a => intro T; rfl
  | look x k ih =>
    intro T
    by_cases h : (ins T x).idxOf x < n
    · rw [ren_look_pos n d x k T h]
      simp only [eval_look, evalR, dif_pos h]
      exact ih _ _
    · simp only [ren, dif_neg h, evalR]
      exact ih _ _

variable [Fintype V]

lemma ren_lz {α : Type} (n : ℕ) (d : V) (φ : α → ℝ) (c : RC M (fun _ => V) α) :
    ∀ (d' : ℕ) (T : List M) (tM : Tab M (fun _ => V)) (tN : Tab (Fin n) (fun _ => V)),
      c.le d' → T.length + d' ≤ n → T.Nodup → (∀ x, x ∈ T ↔ tM x ≠ none) →
      (∀ j : Fin n, tN j = (T[j.val]?).bind tM) →
      c.lz (fun a _ => φ a) tM = (ren n d c T).lz (fun a _ => φ a.1) tN := by
  induction c with
  | ret a => intro d' T tM tN _ _ _ _ _; rfl
  | look x k ih =>
    intro d' T tM tN hle hlen hnd hmem htN
    cases d' with
    | zero => exact absurd hle (by simp [RC.le])
    | succ d' =>
      have hk : ∀ v, (k v).le d' := hle
      by_cases hx : x ∈ T
      · have hins : ins T x = T := ins_of_mem hx
        have hj : T.idxOf x < T.length := List.idxOf_lt_length_of_mem hx
        have hjn : (ins T x).idxOf x < n := by rw [hins]; omega
        obtain ⟨v, hv⟩ : ∃ v, tM x = some v := Option.ne_none_iff_exists'.1 ((hmem x).1 hx)
        have htv : tN ⟨(ins T x).idxOf x, hjn⟩ = some v := by
          rw [htN]
          simp only [hins, List.getElem?_idxOf hx, Option.bind_some, hv]
        rw [lz_some _ _ _ _ v hv, ren_look_pos n d x k T hjn, lz_some _ _ _ _ v htv, hins]
        exact ih v d' T tM tN (hk v) (by omega) hnd hmem htN
      · have hins : ins T x = T ++ [x] := ins_of_notMem hx
        have hidx : (ins T x).idxOf x = T.length := by
          rw [hins, List.idxOf_append_of_notMem hx]; simp
        have hjn : (ins T x).idxOf x < n := by rw [hidx]; omega
        have hv : tM x = none := by
          by_contra hc; exact hx ((hmem x).2 hc)
        have htv : tN ⟨(ins T x).idxOf x, hjn⟩ = none := by
          rw [htN]; simp [hidx]
        rw [lz_none _ _ _ _ hv, ren_look_pos n d x k T hjn, lz_none _ _ _ _ htv]
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        apply ih v d' (ins T x) _ _ (hk v)
        · rw [hins]; simp; omega
        · rw [hins]; exact List.Nodup.append hnd (List.nodup_singleton x) (by simpa using hx)
        · intro z
          by_cases hz : z = x
          · subst hz; simp [mem_ins_self]
          · rw [Function.update_of_ne hz, ← hmem z, hins]; simp [hz]
        · intro i
          by_cases hi : i = ⟨(ins T x).idxOf x, hjn⟩
          · subst hi
            simp [hins]
          · rw [Function.update_of_ne hi, htN]
            have hival : i.val ≠ T.length := by
              intro hc; apply hi; apply Fin.ext; simp [hidx, hc]
            rcases Nat.lt_or_gt_of_ne hival with hlt | hgt
            · have hmemT : T[i.val] ∈ T := List.getElem_mem hlt
              have hne : T[i.val] ≠ x := fun hc => hx (hc ▸ hmemT)
              simp [hins, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
                Function.update_of_ne hne]
            · have h1 : T[i.val]? = none := List.getElem?_eq_none (by omega)
              have h2 : (ins T x)[i.val]? = none := by
                rw [hins]; exact List.getElem?_eq_none (by simp; omega)
              rw [h1, h2]; rfl

variable [Fintype M] [Nonempty V]

/-- **Renaming lemma.** A computation making at most `n` lookups in a uniform function
`M → V` has the same output distribution as the computation in which the `j`-th distinct
looked-up point is answered with the `j`-th coordinate of a uniform vector in `V ^ n`. -/
theorem rename_prob {α : Type} (n : ℕ) (d : V) (c : RC M (fun _ => V) α) (hc : c.le n)
    (E : α → Prop) :
    prob (fun H : M → V => E (c.eval H)) =
      prob (fun y : Fin n → V =>
        E (evalR (fun j => if h : j < n then y ⟨j, h⟩ else d) c []).1) := by
  classical
  have h1 := eager_lazy (P := M) (V := fun _ => V) (fun a => if E a then (1 : ℝ) else 0) c
  have h2 := eager_lazy (P := Fin n) (V := fun _ => V)
    (fun a : α × List M => if E a.1 then (1 : ℝ) else 0) (ren n d c [])
  have h3 := ren_lz n d (fun a => if E a then (1 : ℝ) else 0) c n [] (fun _ => none)
    (fun _ => none) hc (by simp) List.nodup_nil (by simp) (by simp)
  rw [prob_eq_sum, prob_eq_sum, h1]
  simp only [← eval_ren n d]
  rw [h2, h3]
  have c1 : (Fintype.card (M → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have c2 : (Fintype.card (Fin n → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_cancel_left₀ _ c1, mul_div_cancel_left₀ _ c2]

end rename

lemma prob_prod_avg {A C : Type} [Fintype A] [Fintype C] (F : A × C → Prop) :
    prob F = (∑ a, prob (fun b => F (a, b))) / Fintype.card A := by
  classical
  have : ∀ a, prob (fun b => F (a, b)) =
      (∑ b, if F (a, b) then (1 : ℝ) else 0) / Fintype.card C := fun a => prob_eq_sum _
  simp only [this]
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div,
    div_div, mul_comm]

/-- Fibrewise equality of probabilities on a product. -/
lemma prob_prod_fiber {A B B' : Type} [Fintype A] [Fintype B] [Fintype B']
    (E : A × B → Prop) (E' : A × B' → Prop)
    (h : ∀ a, prob (fun b => E (a, b)) = prob (fun b => E' (a, b))) : prob E = prob E' := by
  rw [prob_prod_avg E, prob_prod_avg E']
  simp only [h]

end CityOneMore.Sol

/-! ### from Sim -/
namespace CityOneMore.Sol

lemma run_sim {Q R Q' R' α S S' : Type} (h : S → Q → OComp Q' R' (R × S))
    (O : S' → Q' → R' × S') (c : OComp Q R α) :
    ∀ s t, (c.sim h s).run O t = (fun r : α × (S × S') => ((r.1, r.2.1), r.2.2))
      (c.run (fun (st : S × S') q => (((h st.1 q).run O st.2).1.1,
        (((h st.1 q).run O st.2).1.2, ((h st.1 q).run O st.2).2))) (s, t)) := by
  induction c with
  | ret a => intro s t; rfl
  | query q k ih =>
    intro s t
    simp only [OComp.sim, run_bind, OComp.run]
    exact ih _ _ _

lemma run_state_map {Q R α S1 S2 : Type} (f : S1 → S2) (O1 : S1 → Q → R × S1)
    (O2 : S2 → Q → R × S2) (hO : ∀ s q, O2 (f s) q = ((O1 s q).1, f (O1 s q).2))
    (c : OComp Q R α) :
    ∀ s, c.run O2 (f s) = ((c.run O1 s).1, f (c.run O1 s).2) := by
  induction c with
  | ret a => intro s; rfl
  | query q k ih =>
    intro s
    simp only [OComp.run, hO]
    exact ih _ _

section
variable {M V : Type} [DecidableEq M]

lemma evalR_runRC {Q R S α : Type} (y : ℕ → V) (O : S → Q → RC M (fun _ => V) (R × S))
    (c : OComp Q R α) :
    ∀ s T, evalR y (runRC O c s) T = (fun r : α × (S × List M) => ((r.1, r.2.1), r.2.2))
      (c.run (fun (st : S × List M) q => ((evalR y (O st.1 q) st.2).1.1,
        ((evalR y (O st.1 q) st.2).1.2, (evalR y (O st.1 q) st.2).2))) (s, T)) := by
  induction c with
  | ret a => intro s T; rfl
  | query q k ih =>
    intro s T
    simp only [runRC, evalR_bind, OComp.run]
    exact ih _ _ _

/-- Look up a list of points, in order. -/
def lookL : List M → RC M (fun _ => V) (List V)
  | [] => .ret []
  | x :: xs => .look x (fun v => (lookL xs).bind (fun vs => .ret (v :: vs)))

omit [DecidableEq M] in
lemma lookL_eval (H : M → V) (l : List M) : (lookL l).eval H = l.map H := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [lookL, eval_look, eval_bind, ih, eval_ret, List.map_cons]

omit [DecidableEq M] in
lemma lookL_le (l : List M) : (lookL (V := V) l).le l.length := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    intro v
    have := RC.le_bind (lookL (V := V) xs) (fun vs => RC.ret (v :: vs)) 0 (fun _ => trivial) ih
    simpa using this

lemma lookL_evalR (y : ℕ → V) (l : List M) :
    ∀ T, evalR y (lookL l) T = (l.map (fun x => y ((l.foldl ins T).idxOf x)), l.foldl ins T) := by
  induction l with
  | nil => intro T; rfl
  | cons x xs ih =>
    intro T
    simp only [lookL, evalR, evalR_bind, ih, List.foldl_cons, List.map_cons]
    rw [idxOf_foldl_ins xs (mem_ins_self T x)]

end

end CityOneMore.Sol

/-! ### from Omuf -/
namespace CityOneMore.Sol

section omuf
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type} [Fintype M]
  [DecidableEq M]

/-- The forgery oracle, with the random oracle accessed by lookups. -/
def omufOL (gap : Bool) (φ : G ≃* G) (qH m : ℕ) :
    ℕ × ℕ → BSQ M G → RC M (fun _ => G) (OMR G × (ℕ × ℕ))
  | (a, c), .inl x =>
    if a < qH then .look x (fun v => .ret (.inl (some v), (a + 1, c))) else .ret (.inl none, (a, c))
  | (a, c), .inr q => .ret ((omO gap φ m c q).1, (a, (omO gap φ m c q).2))

omit [Fintype G] [Fintype M] [DecidableEq M] in
lemma omufOL_eval (gap : Bool) (φ : G ≃* G) (qH m : ℕ) (H : M → G) :
    (fun s q => (omufOL gap φ qH m s q).eval H) = bsO gap φ qH m H := by
  funext s q
  rcases s with ⟨a, c⟩
  rcases q with x | q
  · by_cases h : a < qH <;> simp [omufOL, bsO, h]
  · simp [omufOL, bsO]

omit [Fintype G] [Fintype M] [DecidableEq M] in
lemma omufOL_le (gap : Bool) (φ : G ≃* G) (qH m : ℕ) {α : Type}
    (c : OComp (BSQ M G) (OMR G) α) :
    ∀ a cnt, (runRC (omufOL gap φ qH m) c (a, cnt)).le (qH - a) := by
  induction c with
  | ret a => intro _ _; trivial
  | query q k ih =>
    intro a cnt
    rcases q with x | q
    · by_cases h : a < qH
      · have e : qH - a = (qH - (a + 1)) + 1 := by omega
        rw [e]
        simp only [runRC, omufOL, h, if_true, RC.bind]
        intro v
        exact ih _ _ _
      · simp only [runRC, omufOL, h, if_false, RC.bind]
        exact ih _ _ _
    · simp only [runRC, omufOL, RC.bind]
      exact ih _ _ _

/-- The forgery game as a lookup computation: run the forger, then hash its messages. -/
def omufC (gap : Bool) (φ : G ≃* G) (qH m : ℕ)
    (c : OComp (BSQ M G) (OMR G) (Fin (m + 1) → M × G)) :
    RC M (fun _ => G) ((Fin (m + 1) → M × G) × List G) :=
  (runRC (omufOL gap φ qH m) c (0, 0)).bind fun r =>
    (lookL (List.ofFn fun i => (r.1 i).1)).bind fun vs => .ret (r.1, vs)

omit [Fintype G] [Fintype M] [DecidableEq M] in
lemma omufC_le (gap : Bool) (φ : G ≃* G) (qH m : ℕ)
    (c : OComp (BSQ M G) (OMR G) (Fin (m + 1) → M × G)) :
    (omufC gap φ qH m c).le (qH + m + 1) := by
  have h1 := omufOL_le gap φ qH m c 0 0
  have h2 : ∀ r : (Fin (m + 1) → M × G) × (ℕ × ℕ),
      ((lookL (V := G) (List.ofFn fun i => (r.1 i).1)).bind fun vs =>
        (RC.ret (r.1, vs) : RC M (fun _ => G) _)).le (m + 1) := by
    intro r
    have := RC.le_bind (lookL (V := G) (List.ofFn fun i => (r.1 i).1))
      (fun vs => (RC.ret (r.1, vs) : RC M (fun _ => G) _)) 0 (fun _ => trivial) (lookL_le _)
    simpa using this
  have := RC.le_bind _ _ (m + 1) h2 h1
  simpa [omufC, Nat.add_assoc] using this

omit [CommGroup G] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] in
lemma getD_map_ofFn {n : ℕ} {B : Type} (f : Fin n → M) (g : M → B) (i : Fin n) (d : B) :
    ((List.ofFn f).map g).getD i.val d = g (f i) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn]

/-- The winning condition on the data returned by `omufC`. -/
def omufP (φ : G ≃* G) (m : ℕ) (a : (Fin (m + 1) → M × G) × List G) : Prop :=
  Function.Injective (fun i => (a.1 i).1) ∧ ∀ i, (a.1 i).2 = φ (a.2.getD i.val 1)

omit [Fintype G] [Fintype M] [DecidableEq M] in
lemma omuf_left (gap : Bool) (φ : G ≃* G) (qH m : ℕ) (A : OMUFAdv M G m) (ω : A.Ω)
    (H : M → G) :
    omufWins gap φ qH m A (ω, H) ↔ omufP φ m ((omufC gap φ qH m (A.comp ω ())).eval H) := by
  simp only [omufC, eval_bind, eval_runRC, omufOL_eval, lookL_eval, eval_ret, omufP, omufWins,
    getD_map_ofFn]

omit [Fintype G] [Fintype M] in
lemma omuf_right (gap : Bool) (φ : G ≃* G) (qH m : ℕ) (A : OMUFAdv M G m) (ω : A.Ω)
    (y : Fin (qH + m + 1) → G) :
    ctWins gap φ (qH + m + 1) m (omufRed qH m A) (ω, y) ↔
      omufP φ m (evalR (tgt y) (omufC gap φ qH m (A.comp ω ())) []).1 := by
  -- the two step functions agree up to the shape of the state
  let OLe : (ℕ × ℕ) × List M → BSQ M G → OMR G × ((ℕ × ℕ) × List M) := fun st q =>
    ((evalR (tgt y) (omufOL gap φ qH m st.1 q) st.2).1.1,
      ((evalR (tgt y) (omufOL gap φ qH m st.1 q) st.2).1.2,
        (evalR (tgt y) (omufOL gap φ qH m st.1 q) st.2).2))
  let Ored : (List M × ℕ) × ℕ → BSQ M G → OMR G × ((List M × ℕ) × ℕ) := fun st q =>
    (((omufH qH (tgt y) st.1 q).run (omO gap φ m) st.2).1.1,
      (((omufH qH (tgt y) st.1 q).run (omO gap φ m) st.2).1.2,
        ((omufH qH (tgt y) st.1 q).run (omO gap φ m) st.2).2))
  let f : (ℕ × ℕ) × List M → (List M × ℕ) × ℕ := fun s => ((s.2, s.1.1), s.1.2)
  have hO : ∀ s q, Ored (f s) q = ((OLe s q).1, f (OLe s q).2) := by
    rintro ⟨⟨a, cnt⟩, T⟩ (x | q)
    · by_cases h : a < qH <;> simp [Ored, OLe, f, omufH, omufOL, evalR, OComp.run, h]
    · simp [Ored, OLe, f, omufH, omufOL, evalR, OComp.run]
  have hmap := run_state_map f OLe Ored hO (A.comp ω ()) ((0, 0), [])
  set rL := (A.comp ω ()).run OLe ((0, 0), []) with hrL
  -- the lookup side
  have hC : evalR (tgt y) (omufC gap φ qH m (A.comp ω ())) [] =
      ((rL.1, (List.ofFn fun i => (rL.1 i).1).map (fun x => tgt y
        (((List.ofFn fun i => (rL.1 i).1).foldl ins rL.2.2).idxOf x))),
        (List.ofFn fun i => (rL.1 i).1).foldl ins rL.2.2) := by
    simp only [omufC, evalR_bind, evalR_runRC, lookL_evalR, evalR]
    rfl
  -- the reduction side
  have hR : (((omufRed qH m A).comp ω y).run (omO gap φ m) 0).1 =
      (fun i => ⟨((List.ofFn fun i => (rL.1 i).1).foldl ins rL.2.2).idxOf (rL.1 i).1 %
          (qH + m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, fun i => (rL.1 i).2) := by
    simp only [omufRed, run_bind, run_sim, OComp.run]
    have : (A.comp ω ()).run Ored (([], 0), 0) = (rL.1, f rL.2) := hmap
    simp only [Ored] at this
    simp only [this, f]
  have hlen := evalR_length (tgt y) (omufC gap φ qH m (A.comp ω ())) []
    (omufC_le gap φ qH m (A.comp ω ()))
  rw [hC] at hlen
  simp only [List.length_nil, zero_add] at hlen
  set T' := (List.ofFn fun i => (rL.1 i).1).foldl ins rL.2.2 with hT'
  have hmemT : ∀ i, (rL.1 i).1 ∈ T' := fun i =>
    mem_foldl_ins _ _ (by first | exact List.mem_ofFn.2 ⟨i, rfl⟩ | exact (List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
  have hidx : ∀ i, T'.idxOf (rL.1 i).1 < qH + m + 1 := fun i =>
    lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hmemT i)) hlen
  unfold ctWins
  rw [hR, hC]
  simp only [omufP]
  have hget : ∀ i : Fin (m + 1),
      ((List.ofFn fun i => (rL.1 i).1).map (fun x => tgt y (T'.idxOf x))).getD i.val 1 =
        y ⟨T'.idxOf (rL.1 i).1 % (qH + m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
    intro i
    rw [getD_map_ofFn]
    simp only [tgt, hidx i, dif_pos]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (hidx i)).symm
  constructor
  · rintro ⟨hinj, hval⟩
    refine ⟨fun i j hij => hinj ?_, fun i => by rw [hget]; exact hval i⟩
    simp only at hij
    exact Fin.ext (by simp [hij])
  · rintro ⟨hinj, hval⟩
    refine ⟨fun i j hij => hinj ?_, fun i => by have := hval i; rw [hget] at this; exact this⟩
    have h1 := congrArg Fin.val hij
    simp only [Nat.mod_eq_of_lt (hidx i), Nat.mod_eq_of_lt (hidx j)] at h1
    exact (List.idxOf_inj (hmemT i)).1 h1

theorem blind_omuf' (gap : Bool) (φ : G ≃* G) (qH m : ℕ) (A : OMUFAdv M G m) :
    advOMUF gap φ qH m A ≤ advCT gap φ (qH + m + 1) m (omufRed qH m A) := by
  apply le_of_eq
  show prob (fun w : A.Ω × (M → G) => omufWins gap φ qH m A w) =
    prob (fun w : A.Ω × (Fin (qH + m + 1) → G) =>
      ctWins gap φ (qH + m + 1) m (omufRed qH m A) w)
  refine prob_prod_fiber _ _ (fun ω => ?_)
  exact (prob_congr (fun H => omuf_left gap φ qH m A ω H)).trans
    ((rename_prob (qH + m + 1) (1 : G) (omufC gap φ qH m (A.comp ω ()))
      (omufC_le gap φ qH m (A.comp ω ())) (omufP φ m)).trans
      (prob_congr (fun y => (omuf_right gap φ qH m A ω y).symm)))

end omuf

end CityOneMore.Sol

open CityOneMore CityOneMore.Sol in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type}
    [Fintype M] [DecidableEq M] (gap : Bool) (φ : G ≃* G) (qH m : ℕ)
    (A : OMUFAdv M G m) :
    advOMUF gap φ qH m A ≤ advCT gap φ (qH + m + 1) m (omufRed qH m A) :=
  blind_omuf' gap φ qH m A
