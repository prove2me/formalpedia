-- Prove2me | solution 1 for CityOneMore.oprf_2hashdh
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:45:29.211969+00:00
-- url     : https://prove2.me/submissions/b077847a-2da4-4233-a074-1e292a0ba591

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

/-! ### from OprfA -/
namespace CityOneMore.Sol

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun w => E w ∨ F w) ≤ prob E + prob F := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro w _
  by_cases hE : E w <;> by_cases hF : F w <;> simp [hE, hF]

lemma prob_exists_le {Ω ι : Type} [Fintype Ω] [Fintype ι] (B : ι → Ω → Prop) :
    prob (fun w => ∃ i, B i w) ≤ ∑ i, prob (B i) := by
  classical
  have h : ∀ i, prob (B i) = (∑ w, if B i w then (1 : ℝ) else 0) / Fintype.card Ω :=
    fun i => prob_eq_sum _
  simp only [h]
  rw [prob_eq_sum, ← Finset.sum_div, Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro w _
  have hnn : ∀ i ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ if B i w then (1 : ℝ) else 0 := by
    intro i _; split_ifs <;> norm_num
  by_cases hex : ∃ i, B i w
  · obtain ⟨i0, hi0⟩ := hex
    rw [if_pos ⟨i0, hi0⟩]
    have := Finset.single_le_sum hnn (Finset.mem_univ i0)
    simpa [hi0] using this
  · rw [if_neg hex]; exact Finset.sum_nonneg hnn

lemma prob_fiber_le {A C : Type} [Fintype A] [Fintype C] (F : A × C → Prop) (κ : ℝ)
    (hκ : 0 ≤ κ) (h : ∀ a, prob (fun b => F (a, b)) ≤ κ) : prob F ≤ κ := by
  rw [prob_prod_avg]
  rcases (Fintype.card A).eq_zero_or_pos with h0 | h0
  · simp [h0, hκ]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc ∑ a, prob (fun b => F (a, b)) ≤ ∑ _a : A, κ := Finset.sum_le_sum (fun a _ => h a)
      _ = κ * Fintype.card A := by simp [mul_comm]

/-- Guessing the value of a uniform function at a point on which the data `D F` does not
depend succeeds with probability at most `1/|V|`. -/
lemma prob_resample_le {P V β : Type} [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Nonempty V] (D : (P → V) → β) (pt : β → P) (val : β → V) (ok : β → P → Prop)
    (hinv : ∀ F p w, ok (D F) p → D (Function.update F p w) = D F) :
    prob (fun F : P → V => ok (D F) (pt (D F)) ∧ F (pt (D F)) = val (D F)) ≤
      1 / (Fintype.card V : ℝ) := by
  classical
  rw [prob_eq_card_div]
  set S := Finset.univ.filter
    (fun F : P → V => ok (D F) (pt (D F)) ∧ F (pt (D F)) = val (D F)) with hS
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hPV : (0 : ℝ) < Fintype.card (P → V) := by exact_mod_cast Fintype.card_pos
  have hcard : S.card * Fintype.card V ≤ Fintype.card (P → V) := by
    rw [← Finset.card_univ (α := V), ← Finset.card_product, ← Finset.card_univ (α := P → V)]
    apply Finset.card_le_card_of_injOn
      (fun x : (P → V) × V => Function.update x.1 (pt (D x.1)) x.2)
    · intro x _; exact Finset.mem_coe.2 (Finset.mem_univ _)
    · rintro ⟨F, w⟩ hx ⟨F', w'⟩ hx' heq
      have hx1 : ok (D F) (pt (D F)) ∧ F (pt (D F)) = val (D F) := by
        have := (Finset.mem_product.1 (Finset.mem_coe.1 hx)).1
        simpa [hS] using this
      have hx2 : ok (D F') (pt (D F')) ∧ F' (pt (D F')) = val (D F') := by
        have := (Finset.mem_product.1 (Finset.mem_coe.1 hx')).1
        simpa [hS] using this
      have heq' : Function.update F (pt (D F)) w = Function.update F' (pt (D F')) w' := heq
      have h1 := hinv F (pt (D F)) w hx1.1
      have h2 := hinv F' (pt (D F')) w' hx2.1
      have hD : D F = D F' := by rw [← h1, ← h2, heq']
      have hp : pt (D F') = pt (D F) := by rw [hD]
      rw [hp] at heq' hx2
      have hw : w = w' := by
        have := congrFun heq' (pt (D F))
        simpa using this
      have hF : F = F' := by
        funext z
        by_cases hz : z = pt (D F)
        · rw [hz, hx1.2, hx2.2, hD]
        · have := congrFun heq' z
          rwa [Function.update_of_ne hz, Function.update_of_ne hz] at this
      rw [hF, hw]
  rw [div_le_div_iff₀ hPV hV, one_mul]
  exact_mod_cast hcard

lemma mapL_run_const {Q R A B S : Type} (f : A → OComp Q R B) (g : A → B) (O : S → Q → R × S)
    (hf : ∀ a s, (f a).run O s = (g a, s)) (l : List A) (s : S) :
    (OComp.mapL f l).run O s = (l.map g, s) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [OComp.mapL, run_bind, hf, ih, OComp.run, List.map_cons]

lemma getD_map_finRange' {ℓ : ℕ} {R : Type} (f : Fin ℓ → R) (j : Fin ℓ) (d : R) :
    ((List.finRange ℓ).map f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD]

lemma getD_map_ofFn' {n : ℕ} {A B : Type} (f : Fin n → A) (g : A → B) (i : Fin n) (d : B) :
    ((List.ofFn f).map g).getD i.val d = g (f i) := by
  simp [List.getD_eq_getElem?_getD]

lemma find_getD_of_mem {G : Type} [DecidableEq G] (l : List G) (v d : G) (h : v ∈ l) :
    (l.find? (fun u => decide (v = u))).getD d = v := by
  cases hf : l.find? (fun u => decide (v = u)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf v h)
  | some u =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    simp [this]

section oprf
variable {G : Type} [CommGroup G] [DecidableEq G] {X Y : Type} [DecidableEq X]

lemma fc_run (φ : G ≃* G) (m : ℕ) (t : G) (us : List G) (c : ℕ) :
    (findChecked t us).run (omO true φ m) c =
      ((us.find? (fun u => decide (φ t = u))).getD 1, c) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    by_cases h : φ t = u
    · simp [findChecked, OComp.run, omO, h]
    · simp [findChecked, OComp.run, omO, h, ih]

/-- The reduction's simulation of the 2HashDH oracle, as an explicit stateful oracle.
State = ((table, number of `H₁` queries, recorded `H₂` queries), evaluations). -/
def oprfOe (φ : G ≃* G) (q1 m : ℕ) (h2 : X × G → Y) (y : ℕ → G) :
    (List X × ℕ × List (X × G)) × ℕ → OPQ X G →
      OPR G Y × ((List X × ℕ × List (X × G)) × ℕ)
  | ((T, a, L), c), .inl x =>
    if a < q1 then (.inl (some (y ((ins T x).idxOf x))), ((ins T x, a + 1, L), c))
    else (.inl none, ((T, a, L), c))
  | ((T, a, L), c), .inr (.inl p) => (.inr (h2 p), ((T, a, L ++ [p]), c))
  | ((T, a, L), c), .inr (.inr u) =>
    if c < m then (.inl (some (φ u)), ((T, a, L), c + 1)) else (.inl none, ((T, a, L), c))

lemma oprfOe_sim (φ : G ≃* G) (q1 m : ℕ) (h2 : X × G → Y) (y : ℕ → G) :
    (fun (st : (List X × ℕ × List (X × G)) × ℕ) q =>
      (((oprfH q1 y h2 st.1 q).run (omO true φ m) st.2).1.1,
        (((oprfH q1 y h2 st.1 q).run (omO true φ m) st.2).1.2,
          ((oprfH q1 y h2 st.1 q).run (omO true φ m) st.2).2))) = oprfOe φ q1 m h2 y := by
  funext st q
  rcases st with ⟨⟨T, a, L⟩, c⟩
  rcases q with x | p | u
  · by_cases h : a < q1 <;> simp [oprfH, oprfOe, OComp.run, h]
  · simp [oprfH, oprfOe, OComp.run]
  · by_cases h : c < m <;> simp [oprfH, oprfOe, OComp.run, omO, h]

lemma oprf_L_mono (φ : G ≃* G) (q1 m : ℕ) (h2 : X × G → Y) (y : ℕ → G) {α : Type}
    (c : OComp (OPQ X G) (OPR G Y) α) :
    ∀ s, s.1.2.2 ⊆ (c.run (oprfOe φ q1 m h2 y) s).2.1.2.2 := by
  induction c with
  | ret a => intro s; exact List.Subset.refl _
  | query q k ih =>
    intro s
    simp only [OComp.run]
    refine List.Subset.trans ?_ (ih _ _)
    rcases s with ⟨⟨T, a, L⟩, c⟩
    rcases q with x | p | u
    · by_cases h : a < q1 <;> simp [oprfOe, h]
    · simp [oprfOe]
    · by_cases h : c < m <;> simp [oprfOe, h]

/-- The run does not depend on `h₂` at a point that was not queried. -/
lemma oprf_inv (φ : G ≃* G) (q1 m : ℕ) (h2 : X × G → Y) (y : ℕ → G) (p : X × G) (w : Y)
    {α : Type} (c : OComp (OPQ X G) (OPR G Y) α) :
    ∀ s, p ∉ (c.run (oprfOe φ q1 m h2 y) s).2.1.2.2 →
      c.run (oprfOe φ q1 m (Function.update h2 p w) y) s = c.run (oprfOe φ q1 m h2 y) s := by
  induction c with
  | ret a => intro s _; rfl
  | query q k ih =>
    intro s hp
    simp only [OComp.run] at hp ⊢
    have hstep : oprfOe φ q1 m (Function.update h2 p w) y s q = oprfOe φ q1 m h2 y s q := by
      rcases s with ⟨⟨T, a, L⟩, c⟩
      rcases q with x | p0 | u
      · rfl
      · have hne : p0 ≠ p := by
          intro hc
          apply hp
          apply oprf_L_mono
          simp [oprfOe, hc]
        simp [oprfOe, Function.update_of_ne hne]
      · rfl
    rw [hstep]
    exact ih _ _ hp

/-- The 2HashDH oracle with `H₁` accessed by lookups and `H₂ = h2` fixed. -/
def oprfOL (φ : G ≃* G) (q1 m : ℕ) (h2 : X × G → Y) :
    ℕ × ℕ → OPQ X G → RC X (fun _ => G) (OPR G Y × (ℕ × ℕ))
  | (a, c), .inl x =>
    if a < q1 then .look x (fun v => .ret (.inl (some v), (a + 1, c))) else .ret (.inl none, (a, c))
  | (a, c), .inr (.inl p) => .ret (.inr (h2 p), (a, c))
  | (a, c), .inr (.inr u) =>
    if c < m then .ret (.inl (some (φ u)), (a, c + 1)) else .ret (.inl none, (a, c))

omit [DecidableEq X] in
lemma oprfOL_eval (φ : G ≃* G) (q1 m : ℕ) (h2 : X × G → Y) (H1 : X → G) :
    (fun s q => (oprfOL φ q1 m h2 s q).eval H1) = oprfO φ q1 m H1 h2 := by
  funext s q
  rcases s with ⟨a, c⟩
  rcases q with x | p | u
  · by_cases h : a < q1 <;> simp [oprfOL, oprfO, h]
  · simp [oprfOL, oprfO]
  · by_cases h : c < m <;> simp [oprfOL, oprfO, h]

omit [DecidableEq X] in
lemma oprfOL_le (φ : G ≃* G) (q1 m : ℕ) (h2 : X × G → Y) {α : Type}
    (c : OComp (OPQ X G) (OPR G Y) α) :
    ∀ a cnt, (runRC (oprfOL φ q1 m h2) c (a, cnt)).le (q1 - a) := by
  induction c with
  | ret a => intro _ _; trivial
  | query q k ih =>
    intro a cnt
    rcases q with x | p | u
    · by_cases h : a < q1
      · have e : q1 - a = (q1 - (a + 1)) + 1 := by omega
        rw [e]
        simp only [runRC, oprfOL, h, if_true, RC.bind]
        intro v
        exact ih _ _ _
      · simp only [runRC, oprfOL, h, if_false, RC.bind]
        exact ih _ _ _
    · simp only [runRC, oprfOL, RC.bind]
      exact ih _ _ _
    · by_cases h : cnt < m
      · simp only [runRC, oprfOL, h, if_true, RC.bind]
        exact ih _ _ _
      · simp only [runRC, oprfOL, h, if_false, RC.bind]
        exact ih _ _ _

/-- The 2HashDH game as a lookup computation in `H₁`. -/
def oprfC (φ : G ≃* G) (q1 m : ℕ) (h2 : X × G → Y)
    (c : OComp (OPQ X G) (OPR G Y) (Fin (m + 1) → X × Y)) :
    RC X (fun _ => G) ((Fin (m + 1) → X × Y) × List G) :=
  (runRC (oprfOL φ q1 m h2) c (0, 0)).bind fun r =>
    (lookL (List.ofFn fun i => (r.1 i).1)).bind fun vs => .ret (r.1, vs)

omit [DecidableEq X] in
lemma oprfC_le (φ : G ≃* G) (q1 m : ℕ) (h2 : X × G → Y)
    (c : OComp (OPQ X G) (OPR G Y) (Fin (m + 1) → X × Y)) :
    (oprfC φ q1 m h2 c).le (q1 + m + 1) := by
  have h1 := oprfOL_le φ q1 m h2 c 0 0
  have hh : ∀ r : (Fin (m + 1) → X × Y) × (ℕ × ℕ),
      ((lookL (V := G) (List.ofFn fun i => (r.1 i).1)).bind fun vs =>
        (RC.ret (r.1, vs) : RC X (fun _ => G) _)).le (m + 1) := by
    intro r
    have := RC.le_bind (lookL (V := G) (List.ofFn fun i => (r.1 i).1))
      (fun vs => (RC.ret (r.1, vs) : RC X (fun _ => G) _)) 0 (fun _ => trivial) (lookL_le _)
    simpa using this
  have := RC.le_bind _ _ (m + 1) hh h1
  simpa [oprfC, Nat.add_assoc] using this

/-- The winning condition on the data returned by `oprfC`. -/
def oprfP (φ : G ≃* G) (m : ℕ) (h2 : X × G → Y) (a : (Fin (m + 1) → X × Y) × List G) : Prop :=
  Function.Injective (fun i => (a.1 i).1) ∧
    ∀ i, (a.1 i).2 = h2 ((a.1 i).1, φ (a.2.getD i.val 1))

omit [DecidableEq X] in
lemma oprf_left (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m) (ω : A.Ω) (H1 : X → G)
    (h2 : X × G → Y) :
    oprfWins φ q1 m A (ω, H1, h2) ↔
      oprfP φ m h2 ((oprfC φ q1 m h2 (A.comp ω ())).eval H1) := by
  simp only [oprfC, eval_bind, eval_runRC, oprfOL_eval, lookL_eval, eval_ret, oprfP, oprfWins,
    getD_map_ofFn']

end oprf

end CityOneMore.Sol

/-! ### from Oprf -/
namespace CityOneMore.Sol

section oprf
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {X Y : Type} [Fintype X]
  [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- State of the reduction-world oracle. -/
abbrev OSt (X G : Type) := (List X × ℕ × List (X × G)) × ℕ

/-- The run of the client in the reduction's world. -/
def oprfRun (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m) (ω : A.Ω) (h2 : X × G → Y)
    (y : ℕ → G) : (Fin (m + 1) → X × Y) × OSt X G :=
  (A.comp ω ()).run (oprfOe φ q1 m h2 y) (([], 0, []), 0)

/-- The final table. -/
def oprfT {m : ℕ} (r : (Fin (m + 1) → X × Y) × OSt X G) : List X :=
  (List.ofFn fun i => (r.1 i).1).foldl ins r.2.1.1

/-- The `H₂` point of the `i`-th output. -/
def oprfPt (φ : G ≃* G) {m : ℕ} (y : ℕ → G) (r : (Fin (m + 1) → X × Y) × OSt X G)
    (i : Fin (m + 1)) : X × G :=
  ((r.1 i).1, φ (y ((oprfT r).idxOf (r.1 i).1)))

omit [Fintype G] [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma oprf_evalR (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m) (ω : A.Ω) (h2 : X × G → Y)
    (y : ℕ → G) :
    evalR y (oprfC φ q1 m h2 (A.comp ω ())) [] =
      (((oprfRun φ q1 m A ω h2 y).1,
        (List.ofFn fun i => ((oprfRun φ q1 m A ω h2 y).1 i).1).map
          (fun x => y ((oprfT (oprfRun φ q1 m A ω h2 y)).idxOf x))),
        oprfT (oprfRun φ q1 m A ω h2 y)) := by
  let OLe : (ℕ × ℕ) × List X → OPQ X G → OPR G Y × ((ℕ × ℕ) × List X) := fun st q =>
    ((evalR y (oprfOL φ q1 m h2 st.1 q) st.2).1.1,
      ((evalR y (oprfOL φ q1 m h2 st.1 q) st.2).1.2,
        (evalR y (oprfOL φ q1 m h2 st.1 q) st.2).2))
  let f : OSt X G → (ℕ × ℕ) × List X := fun s => ((s.1.2.1, s.2), s.1.1)
  have hO : ∀ s q, OLe (f s) q =
      ((oprfOe φ q1 m h2 y s q).1, f (oprfOe φ q1 m h2 y s q).2) := by
    rintro ⟨⟨T, a, L⟩, c⟩ (x | p | u)
    · by_cases h : a < q1 <;> simp [OLe, f, oprfOe, oprfOL, evalR, h]
    · simp [OLe, f, oprfOe, oprfOL, evalR]
    · by_cases h : c < m <;> simp [OLe, f, oprfOe, oprfOL, evalR, h]
  have hmap : (A.comp ω ()).run OLe ((0, 0), []) =
      ((oprfRun φ q1 m A ω h2 y).1, f (oprfRun φ q1 m A ω h2 y).2) :=
    run_state_map f (oprfOe φ q1 m h2 y) OLe hO (A.comp ω ()) (([], 0, []), 0)
  simp only [OLe] at hmap
  simp only [oprfC, evalR_bind, evalR_runRC, lookL_evalR, evalR, hmap, f]
  rfl

omit [Fintype G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
lemma fc_mapL_run {A : Type} (φ : G ≃* G) (m : ℕ) (t : A → G) (us : A → List G) (l : List A)
    (c : ℕ) :
    (OComp.mapL (fun i => findChecked (t i) (us i)) l).run (omO true φ m) c =
      (l.map (fun i => ((us i).find? (fun u => decide (φ (t i) = u))).getD 1), c) :=
  mapL_run_const _ _ _ (fun i s => fc_run φ m _ _ s) l c

lemma oprf_red_out [Nonempty Y] (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m) (ω : A.Ω)
    (h2 : X × G → Y) (y : Fin (q1 + m + 1) → G) :
    (((oprfRed q1 m A).comp (ω, h2) y).run (omO true φ m) 0).1 =
      (fun i => ⟨(oprfT (oprfRun φ q1 m A ω h2 (tgt y))).idxOf
          ((oprfRun φ q1 m A ω h2 (tgt y)).1 i).1 % (q1 + m + 1),
          Nat.mod_lt _ (Nat.succ_pos _)⟩,
        fun i => ((((oprfRun φ q1 m A ω h2 (tgt y)).2.1.2.2.filter
            fun p => decide (p.1 = ((oprfRun φ q1 m A ω h2 (tgt y)).1 i).1)).map Prod.snd).find?
          (fun u => decide (φ (tgt y ((oprfT (oprfRun φ q1 m A ω h2 (tgt y))).idxOf
            ((oprfRun φ q1 m A ω h2 (tgt y)).1 i).1)) = u))).getD 1) := by
  simp only [oprfRed, run_bind, run_sim, oprfOe_sim, OComp.run, fc_mapL_run,
    getD_map_finRange']
  rfl

lemma oprf_point [Nonempty Y] (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m) (ω : A.Ω)
    (h2 : X × G → Y) (y : Fin (q1 + m + 1) → G)
    (hP : oprfP φ m h2 (evalR (tgt y) (oprfC φ q1 m h2 (A.comp ω ())) []).1) :
    ctWins true φ (q1 + m + 1) m (oprfRed q1 m A) ((ω, h2), y) ∨
      ∃ i, oprfPt φ (tgt y) (oprfRun φ q1 m A ω h2 (tgt y)) i ∉
          (oprfRun φ q1 m A ω h2 (tgt y)).2.1.2.2 ∧
        h2 (oprfPt φ (tgt y) (oprfRun φ q1 m A ω h2 (tgt y)) i) =
          ((oprfRun φ q1 m A ω h2 (tgt y)).1 i).2 := by
  have hlen := evalR_length (tgt y) (oprfC φ q1 m h2 (A.comp ω ())) []
    (oprfC_le φ q1 m h2 (A.comp ω ()))
  rw [oprf_evalR] at hlen hP
  simp only [List.length_nil, zero_add] at hlen
  simp only [oprfP, getD_map_ofFn'] at hP
  obtain ⟨hinj, hval⟩ := hP
  set r := oprfRun φ q1 m A ω h2 (tgt y) with hr
  by_cases hq : ∀ i, oprfPt φ (tgt y) r i ∈ r.2.1.2.2
  · left
    have hmemT : ∀ i, (r.1 i).1 ∈ oprfT r := fun i =>
      mem_foldl_ins _ _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    have hidx : ∀ i, (oprfT r).idxOf (r.1 i).1 < q1 + m + 1 := fun i =>
      lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hmemT i)) hlen
    show Function.Injective (((oprfRed q1 m A).comp (ω, h2) y).run (omO true φ m) 0).1.1 ∧
      ∀ i, (((oprfRed q1 m A).comp (ω, h2) y).run (omO true φ m) 0).1.2 i =
        φ (y ((((oprfRed q1 m A).comp (ω, h2) y).run (omO true φ m) 0).1.1 i))
    rw [oprf_red_out]
    refine ⟨fun i j hij => hinj ?_, fun i => ?_⟩
    · have h1 := congrArg Fin.val hij
      simp only [← hr, Nat.mod_eq_of_lt (hidx i), Nat.mod_eq_of_lt (hidx j)] at h1
      exact (List.idxOf_inj (hmemT i)).1 h1
    · have hcand : φ (tgt y ((oprfT r).idxOf (r.1 i).1)) ∈
          (r.2.1.2.2.filter fun p => decide (p.1 = (r.1 i).1)).map Prod.snd :=
        List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq i, by simp [oprfPt]⟩, rfl⟩
      simp only [← hr]
      rw [find_getD_of_mem _ _ _ hcand]
      simp only [tgt, hidx i, dif_pos]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt (hidx i)).symm
  · right
    obtain ⟨i, hi⟩ := not_forall.1 hq
    exact ⟨i, hi, (hval i).symm⟩

theorem oprf_2hashdh' [Nonempty Y] (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m) :
    advOPRF φ q1 m A ≤
      advCT true φ (q1 + m + 1) m (oprfRed q1 m A) + (m + 1) / (Fintype.card Y : ℝ) := by
  classical
  let P1 : (A.Ω × (X × G → Y)) × (Fin (q1 + m + 1) → G) → Prop := fun v =>
    oprfP φ m v.1.2 (evalR (tgt v.2) (oprfC φ q1 m v.1.2 (A.comp v.1.1 ())) []).1
  have h1 : advOPRF φ q1 m A = prob P1 := by
    let e : A.Ω × (X → G) × (X × G → Y) ≃ (A.Ω × (X × G → Y)) × (X → G) :=
      { toFun := fun w => ((w.1, w.2.2), w.2.1)
        invFun := fun v => (v.1.1, v.2, v.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h0 : prob (oprfWins φ q1 m A) = prob (fun v : (A.Ω × (X × G → Y)) × (X → G) =>
        oprfWins φ q1 m A (v.1.1, v.2, v.1.2)) :=
      prob_equiv e (fun v : (A.Ω × (X × G → Y)) × (X → G) =>
        oprfWins φ q1 m A (v.1.1, v.2, v.1.2))
    show prob (oprfWins φ q1 m A) = _
    rw [h0]
    refine prob_prod_fiber _ _ (fun a => ?_)
    exact (prob_congr (fun H1 => oprf_left φ q1 m A a.1 H1 a.2)).trans
      (rename_prob (q1 + m + 1) (1 : G) (oprfC φ q1 m a.2 (A.comp a.1 ()))
        (oprfC_le φ q1 m a.2 (A.comp a.1 ())) (oprfP φ m a.2))
  let bad : Fin (m + 1) → (A.Ω × (X × G → Y)) × (Fin (q1 + m + 1) → G) → Prop := fun i v =>
    oprfPt φ (tgt v.2) (oprfRun φ q1 m A v.1.1 v.1.2 (tgt v.2)) i ∉
        (oprfRun φ q1 m A v.1.1 v.1.2 (tgt v.2)).2.1.2.2 ∧
      v.1.2 (oprfPt φ (tgt v.2) (oprfRun φ q1 m A v.1.1 v.1.2 (tgt v.2)) i) =
        ((oprfRun φ q1 m A v.1.1 v.1.2 (tgt v.2)).1 i).2
  have h2 : prob P1 ≤ prob (fun v : (A.Ω × (X × G → Y)) × (Fin (q1 + m + 1) → G) =>
      ctWins true φ (q1 + m + 1) m (oprfRed q1 m A) v ∨ ∃ i, bad i v) :=
    prob_mono (fun v hv => oprf_point φ q1 m A v.1.1 v.1.2 v.2 hv)
  have h3 : ∀ i, prob (bad i) ≤ 1 / (Fintype.card Y : ℝ) := by
    intro i
    let e2 : (A.Ω × (X × G → Y)) × (Fin (q1 + m + 1) → G) ≃
        (A.Ω × (Fin (q1 + m + 1) → G)) × (X × G → Y) :=
      { toFun := fun v => ((v.1.1, v.2), v.1.2)
        invFun := fun u => ((u.1.1, u.2), u.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h0 : prob (bad i) = prob (fun u : (A.Ω × (Fin (q1 + m + 1) → G)) × (X × G → Y) =>
        bad i ((u.1.1, u.2), u.1.2)) :=
      prob_equiv e2 (fun u : (A.Ω × (Fin (q1 + m + 1) → G)) × (X × G → Y) =>
        bad i ((u.1.1, u.2), u.1.2))
    rw [h0]
    apply prob_fiber_le _ _ (by positivity)
    rintro ⟨ω, y⟩
    exact prob_resample_le (D := fun h2 => oprfRun φ q1 m A ω h2 (tgt y))
      (pt := fun r => oprfPt φ (tgt y) r i) (val := fun r => (r.1 i).2)
      (ok := fun r p => p ∉ r.2.1.2.2)
      (fun F p w hok => oprf_inv φ q1 m F (tgt y) p w (A.comp ω ()) _ hok)
  have h4 : ∑ i : Fin (m + 1), prob (bad i) ≤ (m + 1) / (Fintype.card Y : ℝ) := by
    calc ∑ i : Fin (m + 1), prob (bad i) ≤ ∑ _i : Fin (m + 1), 1 / (Fintype.card Y : ℝ) :=
          Finset.sum_le_sum (fun i _ => h3 i)
      _ = (m + 1) / (Fintype.card Y : ℝ) := by simp; ring
  calc advOPRF φ q1 m A = prob P1 := h1
    _ ≤ prob (fun v : (A.Ω × (X × G → Y)) × (Fin (q1 + m + 1) → G) =>
          ctWins true φ (q1 + m + 1) m (oprfRed q1 m A) v) +
        prob (fun v : (A.Ω × (X × G → Y)) × (Fin (q1 + m + 1) → G) => ∃ i, bad i v) :=
      h2.trans (prob_or_le _ _)
    _ ≤ advCT true φ (q1 + m + 1) m (oprfRed q1 m A) + ∑ i, prob (bad i) :=
      add_le_add le_rfl (prob_exists_le bad)
    _ ≤ _ := add_le_add le_rfl h4

end oprf

end CityOneMore.Sol

open CityOneMore CityOneMore.Sol in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m) :
    advOPRF φ q1 m A ≤
      advCT true φ (q1 + m + 1) m (oprfRed q1 m A) + (m + 1) / (Fintype.card Y : ℝ) :=
  oprf_2hashdh' φ q1 m A
