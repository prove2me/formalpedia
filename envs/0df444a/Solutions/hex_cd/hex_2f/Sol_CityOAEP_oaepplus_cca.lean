-- Prove2me | solution 1 for CityOAEP.oaepplus_cca
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:46.518416+00:00
-- url     : https://prove2.me/submissions/dde8dc56-d289-4efc-913a-b9516c74931c

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP
namespace Sol

/-! ## Averages -/

noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem prob_eq_avg {X : Type*} [Fintype X] (E : X → Prop) [DecidablePred E] :
    prob E = avg (fun x => if E x then (1:ℝ) else 0) := by
  classical
  unfold prob avg
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext; simp

theorem avg_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul, div_div,
    mul_comm (Fintype.card Y : ℝ)]

theorem avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

theorem avg_congr {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := by
  unfold avg; simp [h]

theorem avg_mono {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem avg_nonneg {X : Type*} [Fintype X] {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold avg; exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem avg_add {X : Type*} [Fintype X] (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

theorem avg_sub {X : Type*} [Fintype X] (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

theorem avg_mul_const {X : Type*} [Fintype X] (f : X → ℝ) (c : ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem avg_const_le {X : Type*} [Fintype X] (c : ℝ) (hc : 0 ≤ c) : avg (fun _ : X => c) ≤ c := by
  rcases isEmpty_or_nonempty X with h | h
  · unfold avg; simp [hc]
  · rw [avg_const]

theorem abs_avg_sub_le {X : Type*} [Fintype X] (f g : X → ℝ) :
    |avg f - avg g| ≤ avg (fun x => |f x - g x|) := by
  rw [← avg_sub]
  unfold avg
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card X)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem avg_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

/-- Swapping the value of a function at one point with an extra uniform coin. -/
theorem avg_update_swap {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] (x0 : X)
    (Ψ : (X → Y) → Y → ℝ) :
    avg (fun G : X → Y => avg (fun g : Y => Ψ (Function.update G x0 g) (G x0))) =
      avg (fun G : X → Y => avg (fun g : Y => Ψ G g)) := by
  rw [← avg_prod (fun p : (X → Y) × Y => Ψ (Function.update p.1 x0 p.2) (p.1 x0)),
    ← avg_prod (fun p : (X → Y) × Y => Ψ p.1 p.2)]
  have hinv : Function.Involutive (fun p : (X → Y) × Y => (Function.update p.1 x0 p.2, p.1 x0)) := by
    intro p; ext x
    · by_cases hx : x = x0
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    · simp
  exact avg_equiv hinv.toPerm (fun p => Ψ p.1 p.2)

theorem avg_update {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty Y] (x0 : X)
    (f : (X → Y) → ℝ) :
    avg (fun G : X → Y => avg (fun g : Y => f (Function.update G x0 g))) = avg f := by
  rw [avg_update_swap x0 (fun G _ => f G)]
  exact avg_congr fun G => avg_const _

/-! ## Oracle runs -/

theorem run_query {Q A α S : Type} (O : S → Q → A × S) (q : Q) (k : A → OComp Q A α) (s : S) :
    OComp.run O (.query q k) s = OComp.run O (k (O s q).1) (O s q).2 := rfl

theorem run_ret {Q A α S : Type} (O : S → Q → A × S) (a : α) (s : S) :
    OComp.run O (.ret a) s = (a, s) := rfl

theorem run_inv {Q A α S : Type} (O : S → Q → A × S) (I : S → Prop)
    (hI : ∀ s q, I s → I (O s q).2) (c : OComp Q A α) (s : S) (hs : I s) :
    I (OComp.run O c s).2 := by
  induction c generalizing s with
  | ret a => exact hs
  | query q k ih => rw [run_query]; exact ih _ _ (hI s q hs)

theorem run_rel {Q A α S S' : Type} (O : S → Q → A × S) (O' : S' → Q → A × S')
    (Rel : S → S' → Prop)
    (hR : ∀ s s' q, Rel s s' → (O s q).1 = (O' s' q).1 ∧ Rel (O s q).2 (O' s' q).2)
    (c : OComp Q A α) (s : S) (s' : S') (hs : Rel s s') :
    (OComp.run O c s).1 = (OComp.run O' c s').1 ∧ Rel (OComp.run O c s).2 (OComp.run O' c s').2 := by
  induction c generalizing s s' with
  | ret a => exact ⟨rfl, hs⟩
  | query q k ih =>
    rw [run_query, run_query, (hR s s' q hs).1]
    exact ih _ _ _ (hR s s' q hs).2

theorem run_until_bad {Q A α S : Type} (O O' : S → Q → A × S) (B : S → Prop)
    (hm : ∀ s q, B s → B (O s q).2) (hm' : ∀ s q, B s → B (O' s q).2)
    (hag : ∀ s q, ¬ B s → O s q = O' s q ∨ (B (O s q).2 ∧ B (O' s q).2))
    (c : OComp Q A α) (s : S) :
    (B (OComp.run O c s).2 ↔ B (OComp.run O' c s).2) ∧
      (¬ B (OComp.run O c s).2 → OComp.run O c s = OComp.run O' c s) := by
  induction c generalizing s with
  | ret a => exact ⟨Iff.rfl, fun _ => rfl⟩
  | query q k ih =>
    rw [run_query, run_query]
    by_cases hB : B s
    · have h1 := run_inv O B hm (k (O s q).1) _ (hm s q hB)
      have h2 := run_inv O' B hm' (k (O' s q).1) _ (hm' s q hB)
      exact ⟨iff_of_true h1 h2, fun h => absurd h1 h⟩
    · rcases hag s q hB with h | ⟨h1, h2⟩
      · rw [h]; exact ih _ _
      · have h1' := run_inv O B hm (k (O s q).1) _ h1
        have h2' := run_inv O' B hm' (k (O' s q).1) _ h2
        exact ⟨iff_of_true h1' h2', fun h => absurd h1' h⟩

end Sol
end CityOAEP

namespace CityOAEP
namespace Sol
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

structure HSt (M Z R : Type) where
  ch : Option (Dom M Z R)
  ng : ℕ
  nh : ℕ
  nd : ℕ
  gl : List R
  hl : List (M × Z)

def HSt.init : HSt M Z R := ⟨none, 0, 0, 0, [], []⟩

/-- Hybrid OAEP oracle: challenge answered by `chf`, decryption by `decf`, logs kept. -/
def hybO (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) :
    HSt M Z R → Qry M Z R → Ans M Z R × HSt M Z R
  | st, .chal m₀ m₁ =>
    match st.ch with
    | none => (.ct (some (chf m₀ m₁)), { st with ch := some (chf m₀ m₁) })
    | some _ => (.ct none, st)
  | st, .g r =>
    if st.ng < qG then (.gv (G r), { st with ng := st.ng + 1, gl := st.gl ++ [r] })
    else (.gv 0, st)
  | st, .h s =>
    if st.nh < qH then (.hv (H s), { st with nh := st.nh + 1, hl := st.hl ++ [s] })
    else (.hv 0, st)
  | st, .dec y =>
    if st.nd < qD then (.pt (decf st y), { st with nd := st.nd + 1 }) else (.pt none, st)

theorem hybO_qD0 (G : R → M × Z) (H : M × Z → R) (qG qH : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) :
    hybO G H qG qH 0 chf decf = hybO G H qG qH 0 chf (fun _ _ => none) := by
  funext st q; cases q <;> simp [hybO]

theorem hybO_gl_mono (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) (r : R) (st : HSt M Z R) (q : Qry M Z R)
    (h : r ∈ st.gl) : r ∈ (hybO G H qG qH qD chf decf st q).2.gl := by
  cases q with
  | chal m₀ m₁ => cases hc : st.ch <;> simp [hybO, hc, h]
  | g r' => simp only [hybO]; split_ifs <;> simp [h]
  | h s => simp only [hybO]; split_ifs <;> simp [h]
  | dec y => simp only [hybO]; split_ifs <;> simp [h]

theorem hybO_hl_mono (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) (s : M × Z) (st : HSt M Z R) (q : Qry M Z R)
    (h : s ∈ st.hl) : s ∈ (hybO G H qG qH qD chf decf st q).2.hl := by
  cases q with
  | chal m₀ m₁ => cases hc : st.ch <;> simp [hybO, hc, h]
  | g r' => simp only [hybO]; split_ifs <;> simp [h]
  | h s' => simp only [hybO]; split_ifs <;> simp [h]
  | dec y => simp only [hybO]; split_ifs <;> simp [h]

theorem hyb_len (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) {α : Type} (c : OComp (Qry M Z R) (Ans M Z R) α) :
    (OComp.run (hybO G H qG qH qD chf decf) c HSt.init).2.gl.length ≤ qG ∧
    (OComp.run (hybO G H qG qH qD chf decf) c HSt.init).2.hl.length ≤ qH := by
  have := run_inv (hybO G H qG qH qD chf decf)
    (fun st => st.gl.length = st.ng ∧ st.ng ≤ qG ∧ st.hl.length = st.nh ∧ st.nh ≤ qH)
    (by
      rintro st q ⟨h1, h2, h3, h4⟩
      cases q with
      | chal m₀ m₁ => cases hc : st.ch <;> simp [hybO, hc, h1, h2, h3, h4]
      | g r' => simp only [hybO]; split_ifs <;> simp [h1, h2, h3, h4] <;> omega
      | h s' => simp only [hybO]; split_ifs <;> simp [h1, h2, h3, h4] <;> omega
      | dec y => simp only [hybO]; split_ifs <;> simp [h1, h2, h3, h4])
    c HSt.init (by simp [HSt.init])
  exact ⟨this.1 ▸ this.2.1, this.2.2.1 ▸ this.2.2.2⟩

/-- The real OAEP game is the hybrid with the real challenge and decryption. -/
theorem real_eq_hyb (F : TDP (Dom M Z R)) (qG qH qD : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) (b : Bool)
    (w : A.Ω × F.KC × R × (R → M × Z) × (M × Z → R)) :
    oaepOut F qG qH qD A b w =
      (OComp.run (hybO w.2.2.2.1 w.2.2.2.2 qG qH qD
        (fun m₀ m₁ => oaepEnc F w.2.2.2.1 w.2.2.2.2 (F.keygen w.2.1).1 (if b then m₁ else m₀) w.2.2.1)
        (fun st y => if st.ch = some y then none else oaepDec F w.2.2.2.1 w.2.2.2.2 (F.keygen w.2.1).2 y))
        (A.comp w.1 (F.keygen w.2.1).1) HSt.init).1 := by
  unfold oaepOut
  refine (run_rel _ _ (fun (gs : GSt (Dom M Z R)) (hs : HSt M Z R) =>
    gs.ch = hs.ch ∧ gs.ng = hs.ng ∧ gs.nh = hs.nh ∧ gs.nd = hs.nd) ?_ _ _ _ ?_).1
  · rintro gs hs q ⟨h1, h2, h3, h4⟩
    cases q with
    | chal m₀ m₁ =>
      cases hc : gs.ch with
      | none => rw [h1] at hc; simp [oaepO, hybO, hc, ← h1, h2, h3, h4]; simp [h1, hc]
      | some v => rw [h1] at hc; simp [oaepO, hybO, hc, ← h1, h2, h3, h4]; simp [h1, hc, h2, h3, h4]
    | g r => simp only [oaepO, hybO, h2]; split_ifs <;> simp [h1, h2, h3, h4]
    | h s => simp only [oaepO, hybO, h3]; split_ifs <;> simp [h1, h2, h3, h4]
    | dec y => simp only [oaepO, hybO, h4, h1]; split_ifs <;> simp [h1, h2, h3, h4]
  · simp [HSt.init]

/-- The OAEP simulator is the hybrid with challenge `y` and the extractor as decryption. -/
theorem sim_eq_hyb (F : TDP (Dom M Z R)) (qG qH qD : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) (ω : A.Ω) (G : R → M × Z) (H : M × Z → R)
    (pk : F.PK) (y : Dom M Z R) :
    (oaepSimRun F qG qH qD A ω G H pk y).gl =
      (OComp.run (hybO G H qG qH qD (fun _ _ => y)
        (fun st y' => if st.ch = some y' then none else oaepExt F pk G H st.gl st.hl y'))
        (A.comp ω pk) HSt.init).2.gl ∧
    (oaepSimRun F qG qH qD A ω G H pk y).hl =
      (OComp.run (hybO G H qG qH qD (fun _ _ => y)
        (fun st y' => if st.ch = some y' then none else oaepExt F pk G H st.gl st.hl y'))
        (A.comp ω pk) HSt.init).2.hl := by
  have := (run_rel (oaepSimO F pk G H qG qH qD y) (hybO G H qG qH qD (fun _ _ => y)
        (fun st y' => if st.ch = some y' then none else oaepExt F pk G H st.gl st.hl y'))
    (fun (ss : SSt M Z R) (hs : HSt M Z R) =>
      ss.issued = hs.ch.isSome ∧ (hs.ch = none ∨ hs.ch = some y) ∧ ss.ng = hs.ng ∧
        ss.nh = hs.nh ∧ ss.nd = hs.nd ∧ ss.gl = hs.gl ∧ ss.hl = hs.hl) ?_
    (A.comp ω pk) {} HSt.init ?_).2
  · exact ⟨this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
  · rintro ss hs q ⟨h1, h2, h3, h4, h5, h6, h7⟩
    cases q with
    | chal m₀ m₁ =>
      rcases h2 with h2 | h2
      · have hi : ss.issued = false := by rw [h1, h2]; rfl
        simp [oaepSimO, hybO, hi, h2, h3, h4, h5, h6, h7]
      · have hi : ss.issued = true := by rw [h1, h2]; rfl
        simp [oaepSimO, hybO, hi, h2, h3, h4, h5, h6, h7]
    | g r => simp only [oaepSimO, hybO, h3]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6, h7]
    | h s => simp only [oaepSimO, hybO, h4]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6, h7]
    | dec y' =>
      simp only [oaepSimO, hybO, h5]
      have hiff : (ss.issued = true ∧ y' = y) ↔ hs.ch = some y' := by
        rcases h2 with h2 | h2
        · rw [h1, h2]; simp
        · rw [h1, h2]; simp [eq_comm]
      split_ifs <;> simp_all
  · simp [HSt.init]

theorem hyb_issued (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf chf' : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) {α : Type} (c : OComp (Qry M Z R) (Ans M Z R) α)
    (st : HSt M Z R) (hst : st.ch ≠ none) :
    OComp.run (hybO G H qG qH qD chf decf) c st = OComp.run (hybO G H qG qH qD chf' decf) c st := by
  induction c generalizing st with
  | ret a => rfl
  | query q k ih =>
    rw [run_query, run_query]
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hst
    have hq : hybO G H qG qH qD chf decf st q = hybO G H qG qH qD chf' decf st q := by
      cases q <;> simp [hybO, hv]
    rw [hq]
    apply ih
    cases q with
    | chal m₀ m₁ => simp [hybO, hv]
    | g r => simp only [hybO]; split_ifs <;> simp [hv]
    | h s => simp only [hybO]; split_ifs <;> simp [hv]
    | dec y => simp only [hybO]; split_ifs <;> simp [hv]

/-- The single challenge answer can be re-parametrized by a bijection depending on `(m₀, m₁)`. -/
theorem hyb_single {X X' : Type} [Fintype X] [Fintype X'] (G : R → M × Z) (H : M × Z → R)
    (qG qH qD : ℕ) (decf : HSt M Z R → Dom M Z R → Option M)
    (chf : X → M → M → Dom M Z R) (chf' : X' → M → M → Dom M Z R) (e : M → M → X ≃ X')
    (he : ∀ m₀ m₁ x, chf x m₀ m₁ = chf' (e m₀ m₁ x) m₀ m₁) {α : Type}
    (Φ : α × HSt M Z R → ℝ) (c : OComp (Qry M Z R) (Ans M Z R) α) (st : HSt M Z R)
    (hst : st.ch = none) :
    avg (fun x => Φ (OComp.run (hybO G H qG qH qD (chf x) decf) c st)) =
      avg (fun x' => Φ (OComp.run (hybO G H qG qH qD (chf' x') decf) c st)) := by
  induction c generalizing st with
  | ret a =>
    simp only [run_ret]
    unfold avg
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_congr (e 0 0)]
  | query q k ih =>
    simp only [run_query]
    cases q with
    | chal m₀ m₁ =>
      simp only [hybO, hst]
      let Ψ : Dom M Z R → ℝ := fun v => Φ (OComp.run (hybO G H qG qH qD (fun _ _ => v) decf)
        (k (.ct (some v))) { st with ch := some v })
      have h1 : ∀ x, Φ (OComp.run (hybO G H qG qH qD (chf x) decf) (k (.ct (some (chf x m₀ m₁))))
          { st with ch := some (chf x m₀ m₁) }) = Ψ (chf x m₀ m₁) := by
        intro x; simp only [Ψ]; rw [hyb_issued]; simp
      have h2 : ∀ x', Φ (OComp.run (hybO G H qG qH qD (chf' x') decf) (k (.ct (some (chf' x' m₀ m₁))))
          { st with ch := some (chf' x' m₀ m₁) }) = Ψ (chf' x' m₀ m₁) := by
        intro x; simp only [Ψ]; rw [hyb_issued]; simp
      rw [avg_congr h1, avg_congr h2]
      simp only [he]
      exact avg_equiv (e m₀ m₁) (fun x' => Ψ (chf' x' m₀ m₁))
    | g r => simp only [hybO]; split_ifs <;> exact ih _ _ (by simpa using hst)
    | h s => simp only [hybO]; split_ifs <;> exact ih _ _ (by simpa using hst)
    | dec y => simp only [hybO]; split_ifs <;> exact ih _ _ (by simpa using hst)

theorem hyb_gswap_agree (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ)
    (chf : M → M → Dom M Z R) (decf : HSt M Z R → Dom M Z R → Option M) (rs : R) (g : M × Z)
    (st : HSt M Z R) (q : Qry M Z R) (hB : rs ∉ st.gl) :
    hybO (Function.update G rs g) H qG qH qD chf decf st q = hybO G H qG qH qD chf decf st q ∨
      (rs ∈ (hybO (Function.update G rs g) H qG qH qD chf decf st q).2.gl ∧
        rs ∈ (hybO G H qG qH qD chf decf st q).2.gl) := by
  cases q with
  | g r =>
    simp only [hybO]
    split_ifs with h
    · by_cases hr : r = rs
      · subst hr; right; simp
      · left; simp [Function.update_of_ne hr]
    · left; rfl
  | chal m₀ m₁ => left; rfl
  | h s => left; rfl
  | dec y => left; rfl

theorem hyb_hswap_agree (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ)
    (chf : M → M → Dom M Z R) (decf : HSt M Z R → Dom M Z R → Option M) (s0 : M × Z) (h0 : R)
    (st : HSt M Z R) (q : Qry M Z R) (hB : s0 ∉ st.hl) :
    hybO G (Function.update H s0 h0) qG qH qD chf decf st q = hybO G H qG qH qD chf decf st q ∨
      (s0 ∈ (hybO G (Function.update H s0 h0) qG qH qD chf decf st q).2.hl ∧
        s0 ∈ (hybO G H qG qH qD chf decf st q).2.hl) := by
  cases q with
  | h s =>
    simp only [hybO]
    split_ifs with h
    · by_cases hr : s = s0
      · subst hr; right; simp
      · left; simp [Function.update_of_ne hr]
    · left; rfl
  | chal m₀ m₁ => left; rfl
  | g r => left; rfl
  | dec y => left; rfl

end
end Sol
end CityOAEP

namespace CityOAEP
namespace Sol
set_option linter.unusedSectionVars false

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

def nodec : HSt M Z R → Dom M Z R → Option M := fun _ _ => none

noncomputable def bi (b : Bool) : ℝ := if b = true then 1 else 0

noncomputable def indP (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem indP_nonneg (p : Prop) : 0 ≤ indP p := by unfold indP; split_ifs <;> norm_num
theorem indP_le_one (p : Prop) : indP p ≤ 1 := by unfold indP; split_ifs <;> norm_num
theorem bi_nonneg (b : Bool) : 0 ≤ bi b := by unfold bi; split_ifs <;> norm_num
theorem indP_mono {p q : Prop} (h : p → q) : indP p ≤ indP q := by
  unfold indP; split_ifs <;> simp_all
theorem indP_or_le (p q : Prop) : indP (p ∨ q) ≤ indP p + indP q := by
  unfold indP; split_ifs <;> simp_all
theorem indP_le_split (p q : Prop) : indP p ≤ indP (p ∧ q) + indP (p ∧ ¬ q) := by
  unfold indP; split_ifs <;> simp_all

theorem avg_mem_le (L : List R) (q : ℕ) (hL : L.length ≤ q) :
    avg (fun r : R => indP (r ∈ L)) ≤ q / Fintype.card R := by
  classical
  have h2 : ∀ x : R, indP (x ∈ L) = if x ∈ L.toFinset then (1:ℝ) else 0 := by
    intro x; unfold indP; split_ifs <;> simp_all
  have h1 : (∑ x : R, if x ∈ L.toFinset then (1:ℝ) else 0) = ∑ x ∈ L.toFinset, (1:ℝ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext; simp
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_congr rfl (fun x _ => h2 x), h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (List.toFinset_card_le L).trans hL

variable (F : TDP (Dom M Z R)) (qG qH : ℕ)

/-- The hybrid run with no decryption queries. -/
def runH (G : R → M × Z) (H : M × Z → R) (chf : M → M → Dom M Z R)
    (c : OComp (Qry M Z R) (Ans M Z R) Bool) : Bool × HSt M Z R :=
  OComp.run (hybO G H qG qH 0 chf nodec) c HSt.init

/-- Challenge of game 2: `f(pk, (s, rs + H s))`, independent of the messages. -/
def ch2 (pk : F.PK) (H : M × Z → R) (rs : R) (s : M × Z) : M → M → Dom M Z R :=
  fun _ _ => F.eval pk (s, rs + H s)

def mb (b : Bool) (m₀ m₁ : M) : M := if b then m₁ else m₀

theorem stepG (pk : F.PK) (c : OComp (Qry M Z R) (Ans M Z R) Bool) (rs : R) (H : M × Z → R)
    (b : Bool) :
    |avg (fun G => bi (runH qG qH G H (fun m₀ m₁ => oaepEnc F G H pk (mb b m₀ m₁) rs) c).1) -
      avg (fun G => avg (fun s => bi (runH qG qH G H (ch2 F pk H rs s) c).1))| ≤
    avg (fun G => avg (fun s => indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl))) := by
  let ch1 : M × Z → M → M → Dom M Z R := fun g m₀ m₁ =>
    F.eval pk (((mb b m₀ m₁, 0) + g), rs + H ((mb b m₀ m₁, 0) + g))
  have hupd : ∀ G g, (fun m₀ m₁ => oaepEnc F (Function.update G rs g) H pk (mb b m₀ m₁) rs) =
      ch1 g := by
    intro G g; funext m₀ m₁; simp [oaepEnc, oaepPad, ch1]
  have he : ∀ m₀ m₁ g, ch1 g m₀ m₁ = ch2 F pk H rs ((Equiv.addLeft ((mb b m₀ m₁, (0 : Z)))) g) m₀ m₁ := by
    intro m₀ m₁ g; simp [ch1, ch2]
  -- single-use reparametrization
  have hs1 : ∀ G, avg (fun g => bi (runH qG qH G H (ch1 g) c).1) =
      avg (fun s => bi (runH qG qH G H (ch2 F pk H rs s) c).1) := fun G =>
    hyb_single G H qG qH 0 nodec ch1 (ch2 F pk H rs) (fun m₀ m₁ => Equiv.addLeft ((mb b m₀ m₁, 0)))
      he (fun p => bi p.1) c HSt.init rfl
  have hs2 : ∀ G, avg (fun g => indP (rs ∈ (runH qG qH G H (ch1 g) c).2.gl)) =
      avg (fun s => indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl)) := fun G =>
    hyb_single G H qG qH 0 nodec ch1 (ch2 F pk H rs) (fun m₀ m₁ => Equiv.addLeft ((mb b m₀ m₁, 0)))
      he (fun p => indP (rs ∈ p.2.gl)) c HSt.init rfl
  -- until bad
  have hub : ∀ G g, |bi (runH qG qH (Function.update G rs g) H (ch1 g) c).1 -
      bi (runH qG qH G H (ch1 g) c).1| ≤ indP (rs ∈ (runH qG qH G H (ch1 g) c).2.gl) := by
    intro G g
    have := run_until_bad (hybO (Function.update G rs g) H qG qH 0 (ch1 g) nodec)
      (hybO G H qG qH 0 (ch1 g) nodec) (fun st => rs ∈ st.gl)
      (fun st q h => hybO_gl_mono _ _ _ _ _ _ _ _ st q h)
      (fun st q h => hybO_gl_mono _ _ _ _ _ _ _ _ st q h)
      (fun st q h => hyb_gswap_agree G H qG qH 0 (ch1 g) nodec rs g st q h) c HSt.init
    unfold runH
    by_cases hB : rs ∈ (OComp.run (hybO G H qG qH 0 (ch1 g) nodec) c HSt.init).2.gl
    · have : indP (rs ∈ (OComp.run (hybO G H qG qH 0 (ch1 g) nodec) c HSt.init).2.gl) = 1 := by
        unfold indP; simp [hB]
      rw [this]
      unfold bi; split_ifs <;> norm_num
    · have hB' : rs ∉ (OComp.run (hybO (Function.update G rs g) H qG qH 0 (ch1 g) nodec) c
          HSt.init).2.gl := fun h => hB (this.1.mp h)
      rw [this.2 hB']; simp [indP_nonneg]
  calc |avg (fun G => bi (runH qG qH G H (fun m₀ m₁ => oaepEnc F G H pk (mb b m₀ m₁) rs) c).1) -
        avg (fun G => avg (fun s => bi (runH qG qH G H (ch2 F pk H rs s) c).1))|
      = |avg (fun G => avg (fun g => bi (runH qG qH (Function.update G rs g) H (ch1 g) c).1)) -
          avg (fun G => avg (fun g => bi (runH qG qH G H (ch1 g) c).1))| := by
        rw [← avg_update rs (fun G => bi (runH qG qH G H
          (fun m₀ m₁ => oaepEnc F G H pk (mb b m₀ m₁) rs) c).1)]
        simp only [hupd, hs1]
    _ ≤ avg (fun G => |avg (fun g => bi (runH qG qH (Function.update G rs g) H (ch1 g) c).1) -
          avg (fun g => bi (runH qG qH G H (ch1 g) c).1)|) := abs_avg_sub_le _ _
    _ ≤ avg (fun G => avg (fun g => indP (rs ∈ (runH qG qH G H (ch1 g) c).2.gl))) :=
        avg_mono fun G => (abs_avg_sub_le _ _).trans (avg_mono fun g => hub G g)
    _ = _ := by simp only [hs2]

def ch3 (pk : F.PK) (s : M × Z) (t : R) : M → M → Dom M Z R := fun _ _ => F.eval pk (s, t)

theorem avg_le_const {X : Type*} [Fintype X] {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x ≤ c) :
    avg f ≤ c := (avg_mono h).trans (avg_const_le c hc)

theorem avg4_swap {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d)))) =
      avg (fun c => avg (fun d => avg (fun a => avg (fun b => f a b c d)))) := by
  calc _ = avg (fun a => avg (fun c => avg (fun b => avg (fun d => f a b c d)))) :=
        avg_congr fun a => avg_comm _
    _ = avg (fun a => avg (fun c => avg (fun d => avg (fun b => f a b c d)))) :=
        avg_congr fun a => avg_congr fun c => avg_comm _
    _ = avg (fun c => avg (fun a => avg (fun d => avg (fun b => f a b c d)))) := avg_comm _
    _ = _ := avg_congr fun c => avg_comm _

theorem avg4_rot {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d)))) =
      avg (fun b => avg (fun c => avg (fun d => avg (fun a => f a b c d)))) := by
  calc _ = avg (fun b => avg (fun a => avg (fun c => avg (fun d => f a b c d)))) := avg_comm _
    _ = avg (fun b => avg (fun c => avg (fun a => avg (fun d => f a b c d)))) :=
        avg_congr fun b => avg_comm _
    _ = _ := avg_congr fun b => avg_congr fun c => avg_comm _

theorem stepH (pk : F.PK) (c : OComp (Qry M Z R) (Ans M Z R) Bool) :
    avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
        s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))))) ≤ qG / Fintype.card R := by
  have hq : (0:ℝ) ≤ qG / Fintype.card R := by positivity
  rw [avg4_swap]
  refine avg_le_const hq fun G => avg_le_const hq fun s => ?_
  -- now: avg_rs avg_H f ≤ qG/|R|
  have h1 : ∀ rs : R, avg (fun H : M × Z → R =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
        s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl)) ≤
      avg (fun H : M × Z → R => avg (fun h : R =>
        indP (rs ∈ (runH qG qH G H (ch3 F pk s (rs + h)) c).2.gl))) := by
    intro rs
    rw [← avg_update s (fun H : M × Z → R =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
        s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))]
    refine avg_mono fun H => avg_mono fun h => ?_
    have hch : ch2 F pk (Function.update H s h) rs s = ch3 F pk s (rs + h) := by
      funext m₀ m₁; simp [ch2, ch3]
    rw [hch]
    have := run_until_bad (hybO G (Function.update H s h) qG qH 0 (ch3 F pk s (rs + h)) nodec)
      (hybO G H qG qH 0 (ch3 F pk s (rs + h)) nodec) (fun st => s ∈ st.hl)
      (fun st q hh => hybO_hl_mono _ _ _ _ _ _ _ _ st q hh)
      (fun st q hh => hybO_hl_mono _ _ _ _ _ _ _ _ st q hh)
      (fun st q hh => hyb_hswap_agree G H qG qH 0 _ nodec s h st q hh) c HSt.init
    unfold runH
    apply indP_mono
    rintro ⟨hr, hs⟩
    rw [this.2 hs] at hr
    exact hr
  calc avg (fun rs : R => avg (fun H : M × Z → R =>
        indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl)))
      ≤ avg (fun rs : R => avg (fun H : M × Z → R => avg (fun h : R =>
          indP (rs ∈ (runH qG qH G H (ch3 F pk s (rs + h)) c).2.gl)))) := avg_mono h1
    _ = avg (fun H : M × Z → R => avg (fun rs : R => avg (fun h : R =>
          indP (rs ∈ (runH qG qH G H (ch3 F pk s (rs + h)) c).2.gl)))) := avg_comm _
    _ = avg (fun H : M × Z → R => avg (fun rs : R => avg (fun t : R =>
          indP (rs ∈ (runH qG qH G H (ch3 F pk s t) c).2.gl)))) :=
        avg_congr fun H => avg_congr fun rs =>
          avg_equiv (Equiv.addLeft rs) (fun t => indP (rs ∈ (runH qG qH G H (ch3 F pk s t) c).2.gl))
    _ = avg (fun H : M × Z → R => avg (fun t : R => avg (fun rs : R =>
          indP (rs ∈ (runH qG qH G H (ch3 F pk s t) c).2.gl)))) :=
        avg_congr fun H => avg_comm _
    _ ≤ qG / Fintype.card R := avg_le_const hq fun H => avg_le_const hq fun t =>
          avg_mem_le _ qG (hyb_len G H qG qH 0 _ nodec c).1

end

theorem ite_eq_indP {p : Prop} [Decidable p] : (if p then (1:ℝ) else 0) = indP p := by
  unfold indP; by_cases h : p <;> simp [h]

theorem avg_prod3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A × B × C → ℝ) :
    avg f = avg (fun a => avg (fun b => avg (fun c => f (a, b, c)))) := by
  rw [avg_prod]; exact avg_congr fun a => by rw [avg_prod]

theorem avg_prod5 {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A × B × C × D × E → ℝ) :
    avg f = avg (fun a => avg (fun b => avg (fun c => avg (fun d => avg (fun e =>
      f (a, b, c, d, e)))))) := by
  rw [avg_prod]; refine avg_congr fun a => ?_
  rw [avg_prod]; refine avg_congr fun b => ?_
  rw [avg_prod]; refine avg_congr fun c => ?_
  rw [avg_prod]

theorem avg3_rev {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => f a b c))) =
      avg (fun c => avg (fun b => avg (fun a => f a b c))) := by
  calc _ = avg (fun a => avg (fun c => avg (fun b => f a b c))) := avg_congr fun a => avg_comm _
    _ = avg (fun c => avg (fun a => avg (fun b => f a b c))) := avg_comm _
    _ = _ := avg_congr fun c => avg_comm _

theorem abs_avg4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f g : A → B → C → D → ℝ) :
    |avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d)))) -
      avg (fun a => avg (fun b => avg (fun c => avg (fun d => g a b c d))))| ≤
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => |f a b c d - g a b c d|)))) :=
  (abs_avg_sub_le _ _).trans (avg_mono fun a => (abs_avg_sub_le _ _).trans (avg_mono fun b =>
    (abs_avg_sub_le _ _).trans (avg_mono fun c => abs_avg_sub_le _ _)))

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

/-- The CPA game probability as a nested average, with the game-2 bad event bounded. -/
theorem cpa_core (F : TDP (Dom M Z R)) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH 0 A ≤ 2 * avg (fun ω : A.Ω => avg (fun kc : F.KC =>
      avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
        indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl))))))) := by
  have hP : ∀ b, prob (fun w => oaepOut F qG qH 0 A b w = true) =
      avg (fun ω : A.Ω => avg (fun kc : F.KC => avg (fun rs : R => avg (fun H : M × Z → R =>
        avg (fun G : R → M × Z => bi (runH qG qH G H
          (fun m₀ m₁ => oaepEnc F G H (F.keygen kc).1 (mb b m₀ m₁) rs)
          (A.comp ω (F.keygen kc).1)).1))))) := by
    intro b
    rw [prob_eq_avg, avg_prod5]
    refine avg_congr fun ω => avg_congr fun kc => avg_congr fun rs => ?_
    rw [avg_comm]
    refine avg_congr fun H => avg_congr fun G => ?_
    rw [real_eq_hyb, hybO_qD0]
    rfl
  unfold advOAEP
  rw [hP, hP]
  refine (abs_avg4 _ _).trans ?_
  rw [← avg_mul_const]
  refine avg_mono fun ω => ?_
  rw [← avg_mul_const]
  refine avg_mono fun kc => ?_
  rw [← avg_mul_const]
  refine avg_mono fun rs => ?_
  rw [← avg_mul_const]
  refine avg_mono fun H => ?_
  have h0 := stepG F qG qH (F.keygen kc).1 (A.comp ω (F.keygen kc).1) rs H false
  have h1 := stepG F qG qH (F.keygen kc).1 (A.comp ω (F.keygen kc).1) rs H true
  rw [abs_sub_comm] at h1
  calc _ ≤ _ := abs_sub_le _ (avg (fun G => avg (fun s =>
          bi (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).1))) _
    _ ≤ _ := add_le_add h0 h1
    _ = _ := by ring

end

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

theorem avg4_add {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f g : A → B → C → D → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d + g a b c d)))) =
      avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d)))) +
      avg (fun a => avg (fun b => avg (fun c => avg (fun d => g a b c d)))) := by
  rw [← avg_add]; refine avg_congr fun a => ?_
  rw [← avg_add]; refine avg_congr fun b => ?_
  rw [← avg_add]; refine avg_congr fun c => ?_
  rw [← avg_add]

theorem spdow_eq (F : TDP (Dom M Z R)) (qG qH : ℕ) (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advSPDOW F qH (pdRed F qG qH 0 A) = avg (fun ω : A.Ω => avg (fun kc : F.KC =>
      avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
        indP (s ∈ (runH qG qH G H (ch3 F (F.keygen kc).1 s t) (A.comp ω (F.keygen kc).1)).2.hl))))))) := by
  unfold advSPDOW
  rw [prob_eq_avg, avg_prod3]
  erw [avg_prod3]
  refine avg_congr fun ω => ?_
  rw [avg3_rev]
  refine avg_congr fun kc => avg_congr fun H => avg_congr fun G => ?_
  rw [avg_prod]
  refine avg_congr fun s => avg_congr fun t => ?_
  rw [ite_eq_indP]
  congr 1
  show (s ∈ List.take qH (oaepSimRun F qG qH 0 A ω G H _ _).hl) = _
  rw [(sim_eq_hyb F qG qH 0 A ω G H _ _).2, hybO_qD0]
  have hl := (hyb_len G H qG qH 0 (ch3 F (F.keygen kc).1 s t) nodec (A.comp ω (F.keygen kc).1)).2
  show (s ∈ List.take qH (OComp.run (hybO G H qG qH 0 (ch3 F (F.keygen kc).1 s t) nodec)
    (A.comp ω (F.keygen kc).1) HSt.init).2.hl) = _
  rw [List.take_of_length_le hl]
  rfl

theorem avg_add_const_le {X : Type*} [Fintype X] (f : X → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    avg (fun x => f x + c) ≤ avg f + c := by
  rw [avg_add]; linarith [avg_const_le (X := X) c hc]

theorem key_pd (F : TDP (Dom M Z R)) (qG qH : ℕ) (pk : F.PK) (c : OComp (Qry M Z R) (Ans M Z R) Bool) :
    avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl))))) ≤
    avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
      indP (s ∈ (runH qG qH G H (ch3 F pk s t) c).2.hl))))) + qG / Fintype.card R := by
  have hsplit : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl))))) ≤
      avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
        indP (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl) +
        indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))))) := by
    refine avg_mono fun rs => avg_mono fun H => avg_mono fun G => avg_mono fun s => ?_
    have e1 := indP_le_split (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl)
      (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl)
    have e2 := indP_mono (p := rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
      s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl)
      (q := s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl) And.right
    linarith
  rw [avg4_add (fun rs H G s => indP (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))
    (fun rs H G s => indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))] at hsplit
  have h2 := stepH F qG qH pk c
  have h1 : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))))) =
      avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
        indP (s ∈ (runH qG qH G H (ch3 F pk s t) c).2.hl))))) := by
    rw [avg4_rot (fun rs H G s => indP (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))]
    refine avg_congr fun H => avg_congr fun G => avg_congr fun s => ?_
    exact avg_equiv (Equiv.addRight (H s))
      (fun t => indP (s ∈ (runH qG qH G H (ch3 F pk s t) c).2.hl))
  linarith

theorem sol_oaep_cpa_pd (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH 0 A ≤
      2 * advSPDOW F qH (pdRed F qG qH 0 A) + 2 * (qG : ℝ) / Fintype.card R := by
  refine (cpa_core F qG qH A).trans ?_
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [spdow_eq]
  have hq : (0:ℝ) ≤ qG / Fintype.card R := by positivity
  refine (avg_mono fun ω => avg_mono fun kc =>
    key_pd F qG qH (F.keygen kc).1 (A.comp ω (F.keygen kc).1)).trans ?_
  exact (avg_mono fun ω => avg_add_const_le _ _ hq).trans (avg_add_const_le _ _ hq)
theorem ow_eq (F : TDP (Dom M Z R)) (qG qH : ℕ) (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOW F (owRed F qG qH 0 A) = avg (fun ω : A.Ω => avg (fun kc : F.KC =>
      avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
        indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, t)) =
          (s, t)))))))) := by
  unfold advOW
  rw [prob_eq_avg, avg_prod3]
  erw [avg_prod3]
  refine avg_congr fun ω => ?_
  rw [avg3_rev]
  refine avg_congr fun kc => avg_congr fun H => avg_congr fun G => ?_
  rw [avg_prod]
  refine avg_congr fun s => avg_congr fun t => ?_
  rw [ite_eq_indP]

theorem owRed_succ (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) (ω : A.Ω) (kc : F.KC) (G : R → M × Z)
    (H : M × Z → R) (rs : R) (s : M × Z)
    (h : rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl ∧
      s ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.hl) :
    (owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
      (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s) := by
  have hinj : ∀ a b, F.eval (F.keygen kc).1 a = F.eval (F.keygen kc).1 b → a = b := by
    intro a b hab
    rw [← hF kc a, ← hF kc b, hab]
  have hsim := sim_eq_hyb F qG qH 0 A ω G H (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, rs + H s))
  rw [hybO_qD0] at hsim
  show ((((pairs (oaepSimRun F qG qH 0 A ω G H _ _).gl (oaepSimRun F qG qH 0 A ω G H _ _).hl).find?
      _).map _).getD _) = _
  rw [hsim.1, hsim.2]
  have hmem : (rs, s) ∈ pairs (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.gl (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.hl := by
    simp only [pairs, List.mem_flatMap, List.mem_map]
    exact ⟨rs, h.1, s, h.2, rfl⟩
  set L := pairs (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.gl (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.hl with hL
  show ((L.find? (fun p => decide (F.eval (F.keygen kc).1 (p.2, p.1 + H p.2) =
      F.eval (F.keygen kc).1 (s, rs + H s)))).map (fun p => (p.2, p.1 + H p.2))).getD _ = _
  cases hf : L.find? (fun p => decide (F.eval (F.keygen kc).1 (p.2, p.1 + H p.2) =
      F.eval (F.keygen kc).1 (s, rs + H s))) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (hf _ hmem) (by simp)
  | some p =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    simp only [Option.map_some, Option.getD_some]
    exact hinj _ _ this

theorem key_ow (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) (ω : A.Ω) (kc : F.KC) :
    avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl))))) ≤
    avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
      indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, t)) =
          (s, t)))))) + qG / Fintype.card R := by
  have hsplit : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl))))) ≤
      avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
        indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
          (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s)) +
        indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.hl))))) := by
    refine avg_mono fun rs => avg_mono fun H => avg_mono fun G => avg_mono fun s => ?_
    have e1 := indP_le_split (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.gl)
      (s ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.hl)
    have e2 := indP_mono (owRed_succ F hF qG qH A ω kc G H rs s)
    linarith
  rw [avg4_add (fun rs H G s => indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
          (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s)))
    (fun rs H G s => indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.hl))] at hsplit
  have h2 := stepH F qG qH (F.keygen kc).1 (A.comp ω (F.keygen kc).1)
  have h1 : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
          (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s)))))) =
      avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
        indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, t)) =
          (s, t)))))) := by
    rw [avg4_rot (fun rs H G s => indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
          (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s)))]
    refine avg_congr fun H => avg_congr fun G => avg_congr fun s => ?_
    exact avg_equiv (Equiv.addRight (H s)) (fun t => indP ((owRed F qG qH 0 A).run (ω, G, H)
      (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, t)) = (s, t)))
  linarith

theorem sol_oaep_cpa (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH 0 A ≤
      2 * advOW F (owRed F qG qH 0 A) + 2 * (qG : ℝ) / Fintype.card R := by
  refine (cpa_core F qG qH A).trans ?_
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [ow_eq]
  have hq : (0:ℝ) ≤ qG / Fintype.card R := by positivity
  refine (avg_mono fun ω => avg_mono fun kc => key_ow F hF qG qH A ω kc).trans ?_
  exact (avg_mono fun ω => avg_add_const_le _ _ hq).trans (avg_add_const_le _ _ hq)

end
end Sol
end CityOAEP

namespace CityOAEP

theorem sol_oaep_correct {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (kc : F.KC) (m : M) (r : R) :
    (∀ (G : R → M × Z) (H : M × Z → R),
      oaepDec F G H (F.keygen kc).2 (oaepEnc F G H (F.keygen kc).1 m r) = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R),
      plusDec F G H' H (F.keygen kc).2 (plusEnc F G H' H (F.keygen kc).1 m r) = some m) := by
  refine ⟨fun G H => ?_, fun G H' H => ?_⟩
  · simp [oaepDec, oaepEnc, hF kc, oaepUnpad, oaepPad]
  · simp [plusDec, plusEnc, hF kc, plusUnpad, plusPad]

theorem sol_ext_sound {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (kc : F.KC) :
    (∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (y : Dom M Z R)
        (m : M),
      oaepExt F (F.keygen kc).1 G H gl hl y = some m →
        oaepDec F G H (F.keygen kc).2 y = some m) ∧
    (∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (m : M) (r : R),
      r ∈ gl → (oaepPad G H m r).1 ∈ hl →
        oaepExt F (F.keygen kc).1 G H gl hl (oaepEnc F G H (F.keygen kc).1 m r) = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (y : Dom M Z R)
        (m : M),
      plusExt F (F.keygen kc).1 G H' H hl' y = some m →
        plusDec F G H' H (F.keygen kc).2 y = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (m : M) (r : R),
      (r, m) ∈ hl' →
        plusExt F (F.keygen kc).1 G H' H hl' (plusEnc F G H' H (F.keygen kc).1 m r) = some m) := by
  have cO : ∀ (G : R → M × Z) (H : M × Z → R) (m : M) (r : R),
      oaepDec F G H (F.keygen kc).2 (oaepEnc F G H (F.keygen kc).1 m r) = some m := by
    intro G H m r; simp [oaepDec, oaepEnc, hF kc, oaepUnpad, oaepPad]
  have cP : ∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (m : M) (r : R),
      plusDec F G H' H (F.keygen kc).2 (plusEnc F G H' H (F.keygen kc).1 m r) = some m := by
    intro G H' H m r; simp [plusDec, plusEnc, hF kc, plusUnpad, plusPad]
  have s1 : ∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (y : Dom M Z R)
      (m : M), oaepExt F (F.keygen kc).1 G H gl hl y = some m →
        oaepDec F G H (F.keygen kc).2 y = some m := by
    intro G H gl hl y m h
    unfold oaepExt at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have := List.find?_some hp
    simp only [decide_eq_true_eq] at this
    rw [← this.2]; exact cO G H _ _
  have s3 : ∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (y : Dom M Z R)
      (m : M), plusExt F (F.keygen kc).1 G H' H hl' y = some m →
        plusDec F G H' H (F.keygen kc).2 y = some m := by
    intro G H' H hl' y m h
    unfold plusExt at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have := List.find?_some hp
    simp only [decide_eq_true_eq] at this
    rw [← this]; exact cP G H' H _ _
  refine ⟨s1, ?_, s3, ?_⟩
  · intro G H gl hl m r hr hs
    have hmem : (r, (oaepPad G H m r).1) ∈ pairs gl hl := by
      simp only [pairs, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, _, hs, rfl⟩
    have hpred : (fun p : R × (M × Z) => decide ((p.2 - G p.1).2 = 0 ∧
        oaepEnc F G H (F.keygen kc).1 (p.2 - G p.1).1 p.1 = oaepEnc F G H (F.keygen kc).1 m r))
        (r, (oaepPad G H m r).1) = true := by
      simp [oaepPad, oaepEnc]
    cases hf : (pairs gl hl).find? (fun p => decide ((p.2 - G p.1).2 = 0 ∧
        oaepEnc F G H (F.keygen kc).1 (p.2 - G p.1).1 p.1 =
          oaepEnc F G H (F.keygen kc).1 m r)) with
    | none =>
      exact absurd hpred (by rw [List.find?_eq_none] at hf; exact hf _ hmem)
    | some p =>
      have h1 : oaepExt F (F.keygen kc).1 G H gl hl (oaepEnc F G H (F.keygen kc).1 m r) =
          some (p.2 - G p.1).1 := by unfold oaepExt; rw [hf]; rfl
      rw [h1]
      have := s1 G H gl hl _ _ h1
      rw [cO] at this
      exact this.symm
  · intro G H' H hl' m r hmem
    cases hf : hl'.find? (fun p => decide (plusEnc F G H' H (F.keygen kc).1 p.2 p.1 =
        plusEnc F G H' H (F.keygen kc).1 m r)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (hf _ hmem) (by simp)
    | some p =>
      have h1 : plusExt F (F.keygen kc).1 G H' H hl' (plusEnc F G H' H (F.keygen kc).1 m r) =
          some p.2 := by unfold plusExt; rw [hf]; rfl
      rw [h1]
      have := s3 G H' H hl' _ _ h1
      rw [cP] at this
      exact this.symm

end CityOAEP

namespace CityOAEP
namespace Sol
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

structure PSt (M Z R : Type) where
  ch : Option (Dom M Z R)
  ng : ℕ
  nh' : ℕ
  nh : ℕ
  nd : ℕ
  gl : List R
  hl' : List (R × M)
  hl : List (M × Z)
  rev : List (R × M)
  flag : Bool

def PSt.init : PSt M Z R := ⟨none, 0, 0, 0, 0, [], [], [], [], false⟩

/-- Hybrid OAEP+ oracle: challenge `chf` (revealing the `H'`-points `chrev`), decryption
answered by `decA`; the flag records disagreement with `decB`. -/
def plusHyb (G : R → M) (H' : R × M → Z) (H : M × Z → R) (qG qH' qH qD : ℕ)
    (chf : M → M → Dom M Z R) (chrev : M → M → List (R × M))
    (decA decB : PSt M Z R → Dom M Z R → Option M) :
    PSt M Z R → QryP M Z R → AnsP M Z R × PSt M Z R
  | st, .chal m₀ m₁ =>
    match st.ch with
    | none => (.ct (some (chf m₀ m₁)),
        { st with ch := some (chf m₀ m₁), rev := st.rev ++ chrev m₀ m₁ })
    | some _ => (.ct none, st)
  | st, .g r =>
    if st.ng < qG then (.gv (G r), { st with ng := st.ng + 1, gl := st.gl ++ [r] })
    else (.gv 0, st)
  | st, .h' p =>
    if st.nh' < qH' then (.h'v (H' p),
      { st with nh' := st.nh' + 1, hl' := st.hl' ++ [p], rev := st.rev ++ [p] })
    else (.h'v 0, st)
  | st, .h s =>
    if st.nh < qH then (.hv (H s), { st with nh := st.nh + 1, hl := st.hl ++ [s] })
    else (.hv 0, st)
  | st, .dec y =>
    if st.nd < qD then
      (if st.ch = some y then (.pt none, { st with nd := st.nd + 1 })
       else (.pt (decA st y),
          { st with nd := st.nd + 1, flag := st.flag || decide (decA st y ≠ decB st y) }))
    else (.pt none, st)

variable (F : TDP (Dom M Z R))

def pext (pk : F.PK) (G : R → M) (H' : R × M → Z) (H : M × Z → R) :
    PSt M Z R → Dom M Z R → Option M := fun st y => plusExt F pk G H' H st.hl' y

def preal (sk : F.SK) (G : R → M) (H' : R × M → Z) (H : M × Z → R) :
    PSt M Z R → Dom M Z R → Option M := fun _ y => plusDec F G H' H sk y

/-- Relation "equal up to `rev` and `flag`". -/
def PRel (s₁ s₂ : PSt M Z R) : Prop :=
  s₁.ch = s₂.ch ∧ s₁.ng = s₂.ng ∧ s₁.nh' = s₂.nh' ∧ s₁.nh = s₂.nh ∧ s₁.nd = s₂.nd ∧
    s₁.gl = s₂.gl ∧ s₁.hl' = s₂.hl' ∧ s₁.hl = s₂.hl

theorem plus_irrel (G : R → M) (H' : R × M → Z) (H : M × Z → R) (qG qH' qH qD : ℕ)
    (chf : M → M → Dom M Z R) (chrev₁ chrev₂ : M → M → List (R × M))
    (decA decB₁ decB₂ : PSt M Z R → Dom M Z R → Option M)
    (hA : ∀ s₁ s₂ y, PRel s₁ s₂ → decA s₁ y = decA s₂ y) {α : Type}
    (c : OComp (QryP M Z R) (AnsP M Z R) α) (s₁ s₂ : PSt M Z R) (hs : PRel s₁ s₂) :
    (OComp.run (plusHyb G H' H qG qH' qH qD chf chrev₁ decA decB₁) c s₁).1 =
      (OComp.run (plusHyb G H' H qG qH' qH qD chf chrev₂ decA decB₂) c s₂).1 ∧
    PRel (OComp.run (plusHyb G H' H qG qH' qH qD chf chrev₁ decA decB₁) c s₁).2
      (OComp.run (plusHyb G H' H qG qH' qH qD chf chrev₂ decA decB₂) c s₂).2 := by
  refine run_rel _ _ PRel ?_ c s₁ s₂ hs
  rintro t₁ t₂ q ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases q with
  | chal m₀ m₁ =>
    cases hc : t₁.ch with
    | none => rw [h1] at hc; simp [plusHyb, hc, ← h1, PRel, h2, h3, h4, h5, h6, h7, h8]; simp [h1, hc]
    | some v => rw [h1] at hc; simp [plusHyb, hc, ← h1, PRel, h2, h3, h4, h5, h6, h7, h8]
                simp [h1, hc, h2, h3, h4, h5, h6, h7, h8]
  | g r => simp only [plusHyb, h2]; split_ifs <;> simp [PRel, h1, h2, h3, h4, h5, h6, h7, h8]
  | h' p => simp only [plusHyb, h3]; split_ifs <;> simp [PRel, h1, h2, h3, h4, h5, h6, h7, h8]
  | h s => simp only [plusHyb, h4]; split_ifs <;> simp [PRel, h1, h2, h3, h4, h5, h6, h7, h8]
  | dec y =>
    have hA' := hA t₁ t₂ y ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only [plusHyb, h5, h1]; split_ifs <;> simp [PRel, hA', h1, h2, h3, h4, h5, h6, h7, h8]

theorem plus_len (G : R → M) (H' : R × M → Z) (H : M × Z → R) (qG qH' qH qD : ℕ)
    (chf : M → M → Dom M Z R) (chrev : M → M → List (R × M))
    (decA decB : PSt M Z R → Dom M Z R → Option M) {α : Type}
    (c : OComp (QryP M Z R) (AnsP M Z R) α) :
    (OComp.run (plusHyb G H' H qG qH' qH qD chf chrev decA decB) c PSt.init).2.gl.length ≤ qG ∧
    (OComp.run (plusHyb G H' H qG qH' qH qD chf chrev decA decB) c PSt.init).2.hl'.length ≤ qH' ∧
    (OComp.run (plusHyb G H' H qG qH' qH qD chf chrev decA decB) c PSt.init).2.hl.length ≤ qH := by
  have := run_inv (plusHyb G H' H qG qH' qH qD chf chrev decA decB)
    (fun st => st.gl.length = st.ng ∧ st.ng ≤ qG ∧ st.hl'.length = st.nh' ∧ st.nh' ≤ qH' ∧
      st.hl.length = st.nh ∧ st.nh ≤ qH)
    (by
      rintro st q ⟨h1, h2, h3, h4, h5, h6⟩
      cases q with
      | chal m₀ m₁ => cases hc : st.ch <;> simp [plusHyb, hc, h1, h2, h3, h4, h5, h6]
      | g r' => simp only [plusHyb]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6] <;> omega
      | h' p => simp only [plusHyb]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6] <;> omega
      | h s' => simp only [plusHyb]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6] <;> omega
      | dec y => simp only [plusHyb]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6])
    c PSt.init (by simp [PSt.init])
  exact ⟨this.1 ▸ this.2.1, this.2.2.1 ▸ this.2.2.2.1, this.2.2.2.2.1 ▸ this.2.2.2.2.2⟩

/-- Generic monotonicity: a predicate on states preserved by every step. -/
theorem plus_mono (G : R → M) (H' : R × M → Z) (H : M × Z → R) (qG qH' qH qD : ℕ)
    (chf : M → M → Dom M Z R) (chrev : M → M → List (R × M))
    (decA decB : PSt M Z R → Dom M Z R → Option M) (P : PSt M Z R → Prop)
    (hP : ∀ st : PSt M Z R, ∀ gl' hl'' hl₂, st.gl <+: gl' → st.hl' <+: hl'' → st.hl <+: hl₂ →
      P st → ∀ ch ng nh' nh nd rev flag, P ⟨ch, ng, nh', nh, nd, gl', hl'', hl₂, rev, flag⟩)
    (st : PSt M Z R) (q : QryP M Z R) (h : P st) :
    P (plusHyb G H' H qG qH' qH qD chf chrev decA decB st q).2 := by
  have key : ∀ st' : PSt M Z R, st.gl <+: st'.gl → st.hl' <+: st'.hl' → st.hl <+: st'.hl → P st' :=
    fun st' a b c' => by
      have := hP st st'.gl st'.hl' st'.hl a b c' h st'.ch st'.ng st'.nh' st'.nh st'.nd st'.rev st'.flag
      exact this
  apply key
  all_goals cases q with
    | chal m₀ m₁ => cases hc : st.ch <;> simp [plusHyb, hc]
    | g r' => simp only [plusHyb]; split_ifs <;> simp
    | h' p => simp only [plusHyb]; split_ifs <;> simp
    | h s' => simp only [plusHyb]; split_ifs <;> simp
    | dec y => simp only [plusHyb]; split_ifs <;> simp

/-- Sim state vs hybrid state: same logs. -/
def PRel'' (ss : SStP M Z R) (hs : PSt M Z R) : Prop :=
  ss.gl = hs.gl ∧ ss.hl' = hs.hl' ∧ ss.hl = hs.hl

def mb' (b : Bool) (m₀ m₁ : M) : M := if b then m₁ else m₀

theorem plus_real_eq (qG qH' qH qD : ℕ) (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) (b : Bool)
    (w : A.Ω × F.KC × R × (R → M) × (R × M → Z) × (M × Z → R))
    (chrev : M → M → List (R × M)) (decB : PSt M Z R → Dom M Z R → Option M) :
    plusOut F qG qH' qH qD A b w =
      (OComp.run (plusHyb w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 qG qH' qH qD
        (fun m₀ m₁ => plusEnc F w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 (F.keygen w.2.1).1
          (mb' b m₀ m₁) w.2.2.1) chrev
        (preal F (F.keygen w.2.1).2 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2) decB)
        (A.comp w.1 (F.keygen w.2.1).1) PSt.init).1 := by
  unfold plusOut
  refine (run_rel _ _ (fun (gs : GStP (Dom M Z R)) (hs : PSt M Z R) =>
    gs.ch = hs.ch ∧ gs.ng = hs.ng ∧ gs.nh' = hs.nh' ∧ gs.nh = hs.nh ∧ gs.nd = hs.nd) ?_ _ _ _ ?_).1
  · rintro gs hs q ⟨h1, h2, h3, h4, h5⟩
    cases q with
    | chal m₀ m₁ =>
      cases hc : gs.ch with
      | none => rw [h1] at hc; simp [plusO, plusHyb, hc, ← h1, h2, h3, h4, h5, mb']; simp [h1, hc]
      | some v => rw [h1] at hc; simp [plusO, plusHyb, hc, ← h1, h2, h3, h4, h5]
                  simp [h1, hc, h2, h3, h4, h5]
    | g r => simp only [plusO, plusHyb, h2]; split_ifs <;> simp [h1, h2, h3, h4, h5]
    | h' p => simp only [plusO, plusHyb, h3]; split_ifs <;> simp [h1, h2, h3, h4, h5]
    | h s => simp only [plusO, plusHyb, h4]; split_ifs <;> simp [h1, h2, h3, h4, h5]
    | dec y => simp only [plusO, plusHyb, h5, h1]; split_ifs <;> simp [h1, h2, h3, h4, h5, preal]
  · simp [PSt.init]

theorem plus_sim_eq (qG qH' qH qD : ℕ) (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) (ω : A.Ω)
    (G : R → M) (H' : R × M → Z) (H : M × Z → R) (pk : F.PK) (y : Dom M Z R)
    (chrev : M → M → List (R × M)) (decB : PSt M Z R → Dom M Z R → Option M) :
    PRel'' (plusSimRun F qG qH' qH qD A ω G H' H pk y)
      (OComp.run (plusHyb G H' H qG qH' qH qD (fun _ _ => y) chrev (pext F pk G H' H) decB)
        (A.comp ω pk) PSt.init).2 := by
  have := (run_rel (plusSimO F pk G H' H qG qH' qH qD y)
    (plusHyb G H' H qG qH' qH qD (fun _ _ => y) chrev (pext F pk G H' H) decB)
    (fun (ss : SStP M Z R) (hs : PSt M Z R) =>
      ss.issued = hs.ch.isSome ∧ (hs.ch = none ∨ hs.ch = some y) ∧ ss.ng = hs.ng ∧
        ss.nh' = hs.nh' ∧ ss.nh = hs.nh ∧ ss.nd = hs.nd ∧ ss.gl = hs.gl ∧ ss.hl' = hs.hl' ∧
        ss.hl = hs.hl) ?_
    (A.comp ω pk) {} PSt.init ?_).2
  · exact ⟨this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2⟩
  · rintro ss hs q ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    cases q with
    | chal m₀ m₁ =>
      rcases h2 with h2 | h2
      · have hi : ss.issued = false := by rw [h1, h2]; rfl
        simp [plusSimO, plusHyb, hi, h2, h3, h4, h5, h6, h7, h8, h9]
      · have hi : ss.issued = true := by rw [h1, h2]; rfl
        simp [plusSimO, plusHyb, hi, h2, h3, h4, h5, h6, h7, h8, h9]
    | g r => simp only [plusSimO, plusHyb, h3]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    | h' p => simp only [plusSimO, plusHyb, h4]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    | h s => simp only [plusSimO, plusHyb, h5]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    | dec y' =>
      simp only [plusSimO, plusHyb, h6]
      have hiff : (ss.issued = true ∧ y' = y) ↔ hs.ch = some y' := by
        rcases h2 with h2 | h2
        · rw [h1, h2]; simp
        · rw [h1, h2]; simp [eq_comm]
      split_ifs <;> simp_all [pext]
  · simp [PSt.init]

/-- Real decryption vs extractor decryption: identical until the flag is raised. -/
theorem plus_flag_bad (G : R → M) (H' : R × M → Z) (H : M × Z → R) (qG qH' qH qD : ℕ)
    (chf : M → M → Dom M Z R) (chrev : M → M → List (R × M))
    (d₁ d₂ : PSt M Z R → Dom M Z R → Option M) {α : Type}
    (c : OComp (QryP M Z R) (AnsP M Z R) α) :
    let r₁ := OComp.run (plusHyb G H' H qG qH' qH qD chf chrev d₁ d₂) c PSt.init
    let r₂ := OComp.run (plusHyb G H' H qG qH' qH qD chf chrev d₂ d₁) c PSt.init
    (r₁.2.flag = true ↔ r₂.2.flag = true) ∧ (r₁.2.flag ≠ true → r₁ = r₂) := by
  intro r₁ r₂
  have hm : ∀ (dA dB : PSt M Z R → Dom M Z R → Option M) st q, st.flag = true →
      (plusHyb G H' H qG qH' qH qD chf chrev dA dB st q).2.flag = true := by
    intro dA dB st q h
    cases q with
    | chal m₀ m₁ => cases hc : st.ch <;> simp [plusHyb, hc, h]
    | g r => simp only [plusHyb]; split_ifs <;> simp [h]
    | h' p => simp only [plusHyb]; split_ifs <;> simp [h]
    | h s => simp only [plusHyb]; split_ifs <;> simp [h]
    | dec y => simp only [plusHyb]; split_ifs <;> simp [h]
  exact run_until_bad _ _ (fun st => st.flag = true) (hm d₁ d₂) (hm d₂ d₁)
    (by
      intro st q hB
      cases q with
      | dec y =>
        simp only [plusHyb]
        split_ifs with h1 h2
        · left; rfl
        · by_cases he : d₁ st y = d₂ st y
          · left; simp [he]
          · right; simp [he, Ne.symm he]
        · left; rfl
      | chal m₀ m₁ => left; rfl
      | g r => left; rfl
      | h' p => left; rfl
      | h s => left; rfl) c PSt.init

theorem plus_issued (G : R → M) (H' : R × M → Z) (H : M × Z → R) (qG qH' qH qD : ℕ)
    (chf chf' : M → M → Dom M Z R) (chrev chrev' : M → M → List (R × M))
    (decA decB : PSt M Z R → Dom M Z R → Option M) {α : Type}
    (c : OComp (QryP M Z R) (AnsP M Z R) α) (st : PSt M Z R) (hst : st.ch ≠ none) :
    OComp.run (plusHyb G H' H qG qH' qH qD chf chrev decA decB) c st =
      OComp.run (plusHyb G H' H qG qH' qH qD chf' chrev' decA decB) c st := by
  induction c generalizing st with
  | ret a => rfl
  | query q k ih =>
    rw [run_query, run_query]
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hst
    have hq : plusHyb G H' H qG qH' qH qD chf chrev decA decB st q =
        plusHyb G H' H qG qH' qH qD chf' chrev' decA decB st q := by
      cases q <;> simp [plusHyb, hv]
    rw [hq]
    apply ih
    cases q with
    | chal m₀ m₁ => simp [plusHyb, hv]
    | g r => simp only [plusHyb]; split_ifs <;> simp [hv]
    | h' p => simp only [plusHyb]; split_ifs <;> simp [hv]
    | h s => simp only [plusHyb]; split_ifs <;> simp [hv]
    | dec y => simp only [plusHyb]; split_ifs <;> simp [hv]

/-- Single challenge answer: only its distribution (for each message pair) matters. -/
theorem plus_single {X X' : Type} [Fintype X] [Fintype X'] (G : R → M) (H' : R × M → Z)
    (H : M × Z → R) (qG qH' qH qD : ℕ) (chrev : M → M → List (R × M))
    (decA decB : PSt M Z R → Dom M Z R → Option M)
    (chf : X → M → M → Dom M Z R) (chf' : X' → M → M → Dom M Z R)
    (hd : ∀ m₀ m₁ (Ψ : Dom M Z R → ℝ),
      avg (fun x => Ψ (chf x m₀ m₁)) = avg (fun x' => Ψ (chf' x' m₀ m₁))) {α : Type}
    (Φ : α × PSt M Z R → ℝ) (c : OComp (QryP M Z R) (AnsP M Z R) α) (st : PSt M Z R)
    (hst : st.ch = none) :
    avg (fun x => Φ (OComp.run (plusHyb G H' H qG qH' qH qD (chf x) chrev decA decB) c st)) =
      avg (fun x' => Φ (OComp.run (plusHyb G H' H qG qH' qH qD (chf' x') chrev decA decB) c st)) := by
  induction c generalizing st with
  | ret a =>
    simp only [run_ret]
    exact hd 0 0 (fun _ => Φ (a, st))
  | query q k ih =>
    simp only [run_query]
    cases q with
    | chal m₀ m₁ =>
      simp only [plusHyb, hst]
      let Ψ : Dom M Z R → ℝ := fun v => Φ (OComp.run
        (plusHyb G H' H qG qH' qH qD (fun _ _ => v) chrev decA decB)
        (k (.ct (some v))) { st with ch := some v, rev := st.rev ++ chrev m₀ m₁ })
      have h1 : ∀ x, Φ (OComp.run (plusHyb G H' H qG qH' qH qD (chf x) chrev decA decB)
          (k (.ct (some (chf x m₀ m₁)))) { st with ch := some (chf x m₀ m₁), rev := st.rev ++ chrev m₀ m₁ }) = Ψ (chf x m₀ m₁) := by
        intro x; simp only [Ψ]; rw [plus_issued]; simp
      have h2 : ∀ x', Φ (OComp.run (plusHyb G H' H qG qH' qH qD (chf' x') chrev decA decB)
          (k (.ct (some (chf' x' m₀ m₁)))) { st with ch := some (chf' x' m₀ m₁), rev := st.rev ++ chrev m₀ m₁ }) = Ψ (chf' x' m₀ m₁) := by
        intro x; simp only [Ψ]; rw [plus_issued]; simp
      rw [avg_congr h1, avg_congr h2]
      exact hd m₀ m₁ Ψ
    | g r => simp only [plusHyb]; split_ifs <;> exact ih _ _ (by simpa using hst)
    | h' p => simp only [plusHyb]; split_ifs <;> exact ih _ _ (by simpa using hst)
    | h s => simp only [plusHyb]; split_ifs <;> exact ih _ _ (by simpa using hst)
    | dec y =>
      simp only [plusHyb]
      split_ifs
      · exact ih _ _ (by simpa using hst)
      · exact ih _ _ (by simpa using hst)
      · exact ih _ _ (by simpa using hst)

theorem find?_congr' {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.find?_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem plusExt_congr (pk : F.PK) (G₁ G₂ : R → M) (K₁ K₂ : R × M → Z) (H₁ H₂ : M × Z → R)
    (hl' : List (R × M)) (y : Dom M Z R)
    (h : ∀ p ∈ hl', plusEnc F G₁ K₁ H₁ pk p.2 p.1 = plusEnc F G₂ K₂ H₂ pk p.2 p.1) :
    plusExt F pk G₁ K₁ H₁ hl' y = plusExt F pk G₂ K₂ H₂ hl' y := by
  unfold plusExt
  rw [find?_congr' hl' _ _ (fun p hp => by rw [h p hp])]

def updS (K : R × M → Z) (rs : R) (k : M → Z) : R × M → Z :=
  fun p => if p.1 = rs then k p.2 else K p

def candR (st : PSt M Z R) : List R := st.gl ++ st.hl'.map Prod.fst

def candS (G : R → M) (H' : R × M → Z) (st : PSt M Z R) : List (M × Z) :=
  st.hl ++ st.hl'.map (fun p => (p.2 + G p.1, H' p))

theorem candR_mono (G : R → M) (H' : R × M → Z) (H : M × Z → R) (qG qH' qH qD : ℕ)
    (chf : M → M → Dom M Z R) (chrev : M → M → List (R × M))
    (decA decB : PSt M Z R → Dom M Z R → Option M) (r : R) (st : PSt M Z R) (q : QryP M Z R)
    (h : r ∈ candR st) : r ∈ candR (plusHyb G H' H qG qH' qH qD chf chrev decA decB st q).2 := by
  apply plus_mono G H' H qG qH' qH qD chf chrev decA decB (fun st => r ∈ candR st) _ st q h
  intro st gl' hl'' hl₂ h1 h2 h3 hm ch ng nh' nh nd rev flag
  simp only [candR, List.mem_append] at hm ⊢
  rcases hm with hm | hm
  · exact Or.inl (h1.subset hm)
  · exact Or.inr ((h2.map Prod.fst).subset hm)

theorem candS_mono (G : R → M) (H' : R × M → Z) (H : M × Z → R) (qG qH' qH qD : ℕ)
    (chf : M → M → Dom M Z R) (chrev : M → M → List (R × M))
    (decA decB : PSt M Z R → Dom M Z R → Option M) (G₀ : R → M) (K₀ : R × M → Z) (x : M × Z)
    (st : PSt M Z R) (q : QryP M Z R) (h : x ∈ candS G₀ K₀ st) :
    x ∈ candS G₀ K₀ (plusHyb G H' H qG qH' qH qD chf chrev decA decB st q).2 := by
  apply plus_mono G H' H qG qH' qH qD chf chrev decA decB (fun st => x ∈ candS G₀ K₀ st) _ st q h
  intro st gl' hl'' hl₂ h1 h2 h3 hm ch ng nh' nh nd rev flag
  simp only [candS, List.mem_append] at hm ⊢
  rcases hm with hm | hm
  · exact Or.inl (h3.subset hm)
  · exact Or.inr ((h2.map _).subset hm)

theorem plus_gswap_agree (pk : F.PK) (G : R → M) (H' : R × M → Z) (H : M × Z → R)
    (qG qH' qH qD : ℕ) (chf : M → M → Dom M Z R) (chrev : M → M → List (R × M))
    (rs : R) (g : M) (k : M → Z) (st : PSt M Z R) (q : QryP M Z R) (hB : rs ∉ candR st) :
    plusHyb (Function.update G rs g) (updS H' rs k) H qG qH' qH qD chf chrev
        (pext F pk (Function.update G rs g) (updS H' rs k) H)
        (pext F pk (Function.update G rs g) (updS H' rs k) H) st q =
      plusHyb G H' H qG qH' qH qD chf chrev (pext F pk G H' H) (pext F pk G H' H) st q ∨
    (rs ∈ candR (plusHyb (Function.update G rs g) (updS H' rs k) H qG qH' qH qD chf chrev
        (pext F pk (Function.update G rs g) (updS H' rs k) H)
        (pext F pk (Function.update G rs g) (updS H' rs k) H) st q).2 ∧
     rs ∈ candR (plusHyb G H' H qG qH' qH qD chf chrev (pext F pk G H' H)
        (pext F pk G H' H) st q).2) := by
  simp only [candR, List.mem_append, List.mem_map, not_or, not_exists, not_and] at hB
  cases q with
  | g r =>
    simp only [plusHyb]
    split_ifs with h
    · by_cases hr : r = rs
      · subst hr; right; simp [candR]
      · left; simp [Function.update_of_ne hr]
    · left; rfl
  | h' p =>
    simp only [plusHyb]
    split_ifs with h
    · by_cases hr : p.1 = rs
      · right
        constructor <;> simp only [candR, List.mem_append, List.mem_map] <;> right <;>
          exact ⟨p, by simp, hr⟩
      · left; simp [updS, hr]
    · left; rfl
  | chal m₀ m₁ => left; rfl
  | h s => left; rfl
  | dec y =>
    have he : pext F pk (Function.update G rs g) (updS H' rs k) H st y = pext F pk G H' H st y := by
      unfold pext
      apply plusExt_congr
      intro p hp
      have hp1 : p.1 ≠ rs := fun e => hB.2 p hp e
      simp [plusEnc, plusPad, updS, hp1, Function.update_of_ne hp1]
    left
    simp only [plusHyb, he]

theorem plus_hswap_agree (pk : F.PK) (G : R → M) (H' : R × M → Z) (H : M × Z → R)
    (qG qH' qH qD : ℕ) (chf : M → M → Dom M Z R) (chrev : M → M → List (R × M))
    (s0 : M × Z) (h0 : R) (st : PSt M Z R) (q : QryP M Z R) (hB : s0 ∉ candS G H' st) :
    plusHyb G H' (Function.update H s0 h0) qG qH' qH qD chf chrev
        (pext F pk G H' (Function.update H s0 h0)) (pext F pk G H' (Function.update H s0 h0)) st q =
      plusHyb G H' H qG qH' qH qD chf chrev (pext F pk G H' H) (pext F pk G H' H) st q ∨
    (s0 ∈ candS G H' (plusHyb G H' (Function.update H s0 h0) qG qH' qH qD chf chrev
        (pext F pk G H' (Function.update H s0 h0))
        (pext F pk G H' (Function.update H s0 h0)) st q).2 ∧
     s0 ∈ candS G H' (plusHyb G H' H qG qH' qH qD chf chrev (pext F pk G H' H)
        (pext F pk G H' H) st q).2) := by
  have hB' := hB
  simp only [candS, List.mem_append, List.mem_map, not_or, not_exists, not_and] at hB'
  cases q with
  | h s =>
    simp only [plusHyb]
    split_ifs with h
    · by_cases hr : s = s0
      · subst hr; right; simp [candS]
      · left; simp [Function.update_of_ne hr]
    · left; rfl
  | h' p => left; rfl
  | chal m₀ m₁ => left; rfl
  | g r => left; rfl
  | dec y =>
    have he : pext F pk G H' (Function.update H s0 h0) st y = pext F pk G H' H st y := by
      unfold pext
      apply plusExt_congr
      intro p hp
      have hp1 : (p.2 + G p.1, H' p) ≠ s0 := fun e => hB'.2 p hp e
      simp [plusEnc, plusPad, Function.update_of_ne hp1]
    left
    simp only [plusHyb, he]

end
end Sol
end CityOAEP

namespace CityOAEP
namespace Sol
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

def ov (K : R × M → Z) (P : List (R × M)) (K₀ : R × M → Z) : R × M → Z :=
  fun p => if p ∈ P then K₀ p else K p

theorem ov_mem {K K₀ : R × M → Z} {P : List (R × M)} {p : R × M} (h : p ∈ P) :
    ov K P K₀ p = K₀ p := by simp [ov, h]

theorem ov_nmem {K K₀ : R × M → Z} {P : List (R × M)} {p : R × M} (h : p ∉ P) :
    ov K P K₀ p = K p := by simp [ov, h]

theorem ov_append_mem {K K₀ : R × M → Z} {P : List (R × M)} {p : R × M} (h : p ∈ P) :
    ov K (P ++ [p]) K₀ = ov K P K₀ := by
  funext x; by_cases hx : x = p
  · subst hx; simp [ov, h]
  · simp [ov, hx]

theorem ov_update {K K₀ : R × M → Z} {P : List (R × M)} {p : R × M} (h : p ∉ P) (v : Z) :
    ov (Function.update K p v) P K₀ = ov K (P ++ [p]) (Function.update K₀ p v) := by
  funext x; by_cases hx : x = p
  · subst hx; simp [ov, h]
  · by_cases hxP : x ∈ P <;> simp [ov, hx, hxP, Function.update_of_ne hx]

theorem ov_nil (K K₀ : R × M → Z) : ov K [] K₀ = K := by funext x; simp [ov]

theorem plusEnc_congrK (F : TDP (Dom M Z R)) (pk : F.PK) (G : R → M) (K K' : R × M → Z)
    (H : M × Z → R) (m : M) (r : R) (h : K (r, m) = K' (r, m)) :
    plusEnc F G K H pk m r = plusEnc F G K' H pk m r := by
  simp [plusEnc, plusPad, h]

theorem eval_inv (F : TDP (Dom M Z R)) (hF : F.Correct) (kc : F.KC) (y : Dom M Z R) :
    F.eval (F.keygen kc).1 (F.inv (F.keygen kc).2 y) = y := by
  have hinj : Function.Injective (F.eval (F.keygen kc).1) := by
    intro a b hab; rw [← hF kc a, ← hF kc b, hab]
  obtain ⟨x, rfl⟩ := (Finite.injective_iff_surjective.mp hinj) y
  rw [hF kc x]

theorem avg_eval {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty Y] (x : X)
    (f : Y → ℝ) : avg (fun K : X → Y => f (K x)) = avg f := by
  rw [← avg_update x (fun K : X → Y => f (K x))]
  simp only [Function.update_self]
  exact (avg_congr fun K => rfl).trans (by
    rw [avg_comm]
    haveI : Nonempty (X → Y) := inferInstance
    exact avg_congr fun y => avg_const _ |>.trans rfl)

theorem avg_indP_eq {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y) :
    avg (fun y : Y => indP (y = z)) = 1 / Fintype.card Y := by
  classical
  unfold avg
  congr 1
  rw [Finset.sum_eq_single z]
  · unfold indP; simp
  · intro b _ hb; unfold indP; simp [hb]
  · simp

theorem plus_flag_or (G : R → M) (H' : R × M → Z) (H : M × Z → R) (qG qH' qH qD : ℕ)
    (chf : M → M → Dom M Z R) (chrev : M → M → List (R × M))
    (decA decB : PSt M Z R → Dom M Z R → Option M)
    (hA : ∀ st y f, decA { st with flag := f } y = decA st y)
    (hB : ∀ st y f, decB { st with flag := f } y = decB st y) {α : Type}
    (c : OComp (QryP M Z R) (AnsP M Z R) α) (st : PSt M Z R) :
    (OComp.run (plusHyb G H' H qG qH' qH qD chf chrev decA decB) c st).2.flag =
      (st.flag || (OComp.run (plusHyb G H' H qG qH' qH qD chf chrev decA decB) c
        { st with flag := false }).2.flag) := by
  have := (run_rel (plusHyb G H' H qG qH' qH qD chf chrev decA decB)
    (plusHyb G H' H qG qH' qH qD chf chrev decA decB)
    (fun s₁ s₂ => s₁ = { s₂ with flag := st.flag || s₂.flag }) ?_ c st { st with flag := false }
    (by cases st; simp)).2
  · rw [this]
  · rintro s₁ s₂ q rfl
    cases q with
    | chal m₀ m₁ => cases hc : s₂.ch <;> simp [plusHyb, hc]
    | g r => simp only [plusHyb]; split_ifs <;> simp
    | h' p => simp only [plusHyb]; split_ifs <;> simp
    | h s => simp only [plusHyb]; split_ifs <;> simp
    | dec y =>
      simp only [plusHyb]
      split_ifs <;> simp [hA, hB, Bool.or_assoc]

variable (F : TDP (Dom M Z R))

/-- The game-A oracle (real challenge, extractor answers, flag = disagreement with real
decryption) as a function of the `H'`-function. -/
def OKf (pk : F.PK) (sk : F.SK) (G : R → M) (H : M × Z → R) (rs : R) (b : Bool)
    (qG qH' qH qD : ℕ) (Fk : R × M → Z) :=
  plusHyb G Fk H qG qH' qH qD (fun m₀ m₁ => plusEnc F G Fk H pk (mb' b m₀ m₁) rs)
    (fun m₀ m₁ => [(rs, mb' b m₀ m₁)]) (pext F pk G Fk H) (preal F sk G Fk H)

def PInv (pk : F.PK) (G : R → M) (H : M × Z → R) (st : PSt M Z R) (K₀ : R × M → Z) : Prop :=
  (∀ q ∈ st.hl', q ∈ st.rev) ∧
    (∀ q ∈ st.rev, q ∈ st.hl' ∨ st.ch = some (plusEnc F G K₀ H pk q.2 q.1))

theorem pext_ov (pk : F.PK) (G : R → M) (H : M × Z → R) (K K₀ : R × M → Z) (st : PSt M Z R)
    (h : ∀ q ∈ st.hl', q ∈ st.rev) (y : Dom M Z R) :
    pext F pk G (ov K st.rev K₀) H st y = pext F pk G K₀ H st y := by
  unfold pext
  apply plusExt_congr
  intro p hp
  exact plusEnc_congrK F pk G _ _ H p.2 p.1 (ov_mem (h p hp))

/-- A disagreement between extractor and real decryption pins an unrevealed `H'`-value. -/
theorem flag_new (hF : F.Correct) (kc : F.KC) (G : R → M) (H : M × Z → R) (K K₀ : R × M → Z)
    (st : PSt M Z R) (hI : PInv F (F.keygen kc).1 G H st K₀) (y : Dom M Z R)
    (hy : st.ch ≠ some y)
    (hne : pext F (F.keygen kc).1 G (ov K st.rev K₀) H st y ≠
      preal F (F.keygen kc).2 G (ov K st.rev K₀) H st y) :
    let x := F.inv (F.keygen kc).2 y
    K (x.2 - H x.1, x.1.1 - G (x.2 - H x.1)) = x.1.2 := by
  intro x
  set Fk := ov K st.rev K₀
  set r' := x.2 - H x.1
  set m' := x.1.1 - G r'
  have hs := sol_ext_sound F hF kc
  -- extractor output is none
  have hext : pext F (F.keygen kc).1 G Fk H st y = none := by
    cases he : pext F (F.keygen kc).1 G Fk H st y with
    | none => rfl
    | some m =>
      exfalso; apply hne; rw [he]; unfold preal; exact ((hs.2.2.1 G Fk H st.hl' y m he)).symm
  have hreal : preal F (F.keygen kc).2 G Fk H st y = some m' ∧ x.1.2 = Fk (r', m') := by
    unfold preal plusDec plusUnpad
    rw [hext] at hne
    unfold preal plusDec plusUnpad at hne
    split_ifs at hne ⊢ with hc
    · exact ⟨rfl, hc⟩
    · exact absurd rfl hne
  have henc : plusEnc F G Fk H (F.keygen kc).1 m' r' = y := by
    have := eval_inv F hF kc y
    unfold plusEnc plusPad
    rw [← this]
    congr 1
    have hx : x = ((x.1.1, x.1.2), x.2) := rfl
    simp only [m', r', sub_add_cancel, ← hreal.2]
    rfl
  have hnot : (r', m') ∉ st.rev := by
    intro hm
    rcases hI.2 _ hm with hm' | hm'
    · have := hs.2.2.2 G Fk H st.hl' m' r' hm'
      rw [henc] at this
      unfold pext at hext; rw [hext] at this; exact absurd this (by simp)
    · apply hy; rw [hm']
      simp only
      rw [plusEnc_congrK F _ G K₀ Fk H m' r' (ov_mem hm).symm, henc]
  rw [hreal.2]
  exact (ov_nmem hnot).symm

theorem indP_or_bool (a b : Bool) : indP ((a || b) = true) ≤ indP (a = true) + indP (b = true) := by
  unfold indP; cases a <;> cases b <;> simp

theorem plus_DB (hF : F.Correct) (kc : F.KC) (G : R → M) (H : M × Z → R) (rs : R) (b : Bool)
    (qG qH' qH qD : ℕ) {α : Type} (c : OComp (QryP M Z R) (AnsP M Z R) α) :
    ∀ (st : PSt M Z R) (K₀ : R × M → Z), st.flag = false →
      PInv F (F.keygen kc).1 G H st K₀ →
      avg (fun K : R × M → Z => indP ((OComp.run (OKf F (F.keygen kc).1 (F.keygen kc).2 G H rs b
        qG qH' qH qD (ov K st.rev K₀)) c st).2.flag = true)) ≤
        ((qD - st.nd : ℕ) : ℝ) / Fintype.card Z := by
  set pk := (F.keygen kc).1
  set sk := (F.keygen kc).2
  induction c with
  | ret a =>
    intro st K₀ hf _
    simp only [run_ret, hf]
    unfold indP
    simp only [Bool.false_eq_true, if_false]
    exact avg_le_const (by positivity) fun _ => by positivity
  | query q k ih =>
    intro st K₀ hf hI
    simp only [run_query]
    have hbd : (0:ℝ) ≤ ((qD - st.nd : ℕ) : ℝ) / Fintype.card Z := by positivity
    have indep : ∀ (a : AnsP M Z R) (st' : PSt M Z R),
        (∀ K, OKf F pk sk G H rs b qG qH' qH qD (ov K st.rev K₀) st q = (a, st')) →
        (∀ K, ov K st'.rev K₀ = ov K st.rev K₀) → st'.flag = false →
        PInv F pk G H st' K₀ → st.nd ≤ st'.nd →
        avg (fun K : R × M → Z => indP ((OComp.run (OKf F pk sk G H rs b qG qH' qH qD
          (ov K st.rev K₀)) (k (OKf F pk sk G H rs b qG qH' qH qD (ov K st.rev K₀) st q).1)
          (OKf F pk sk G H rs b qG qH' qH qD (ov K st.rev K₀) st q).2).2.flag = true)) ≤
        ((qD - st.nd : ℕ) : ℝ) / Fintype.card Z := by
      intro a st' hO hrev hf' hI' hnd
      simp only [hO]
      simp only [← hrev]
      refine (ih a st' K₀ hf' hI').trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.sub_le_sub_left hnd qD
    have reveal : ∀ (p : R × M) (Θ : Z → AnsP M Z R × PSt M Z R), p ∉ st.rev →
        (∀ K, OKf F pk sk G H rs b qG qH' qH qD (ov K st.rev K₀) st q = Θ (K p)) →
        (∀ v, (Θ v).2.rev = st.rev ++ [p] ∧ (Θ v).2.flag = false ∧
          PInv F pk G H (Θ v).2 (Function.update K₀ p v) ∧ (Θ v).2.nd = st.nd) →
        avg (fun K : R × M → Z => indP ((OComp.run (OKf F pk sk G H rs b qG qH' qH qD
          (ov K st.rev K₀)) (k (OKf F pk sk G H rs b qG qH' qH qD (ov K st.rev K₀) st q).1)
          (OKf F pk sk G H rs b qG qH' qH qD (ov K st.rev K₀) st q).2).2.flag = true)) ≤
        ((qD - st.nd : ℕ) : ℝ) / Fintype.card Z := by
      intro p Θ hp hO hΘ
      simp only [hO]
      rw [← avg_update p (fun K : R × M → Z => indP ((OComp.run (OKf F pk sk G H rs b qG qH' qH qD
          (ov K st.rev K₀)) (k (Θ (K p)).1) (Θ (K p)).2).2.flag = true))]
      rw [avg_comm]
      refine avg_le_const hbd fun v => ?_
      simp only [Function.update_self, ov_update hp]
      have := ih (Θ v).1 (Θ v).2 (Function.update K₀ p v) (hΘ v).2.1 (hΘ v).2.2.1
      rw [(hΘ v).2.2.2, (hΘ v).1] at this
      exact this
    have hIc : ∀ st' : PSt M Z R, st'.hl' = st.hl' → st'.rev = st.rev → st'.ch = st.ch →
        PInv F pk G H st' K₀ := by
      intro st' h1 h2 h3; unfold PInv; rw [h1, h2, h3]; exact hI
    cases q with
    | g r =>
      by_cases hg : st.ng < qG
      · exact indep (.gv (G r)) { st with ng := st.ng + 1, gl := st.gl ++ [r] }
          (fun K => by simp [OKf, plusHyb, hg]) (fun K => rfl) hf (hIc _ rfl rfl rfl) le_rfl
      · exact indep (.gv 0) st (fun K => by simp [OKf, plusHyb, hg]) (fun K => rfl) hf hI le_rfl
    | h s0 =>
      by_cases hg : st.nh < qH
      · exact indep (.hv (H s0)) { st with nh := st.nh + 1, hl := st.hl ++ [s0] }
          (fun K => by simp [OKf, plusHyb, hg]) (fun K => rfl) hf (hIc _ rfl rfl rfl) le_rfl
      · exact indep (.hv 0) st (fun K => by simp [OKf, plusHyb, hg]) (fun K => rfl) hf hI le_rfl
    | h' p =>
      by_cases hg : st.nh' < qH'
      · by_cases hp : p ∈ st.rev
        · refine indep (.h'v (K₀ p))
            { st with nh' := st.nh' + 1, hl' := st.hl' ++ [p], rev := st.rev ++ [p] }
            (fun K => by simp [OKf, plusHyb, hg, ov_mem hp]) (fun K => ov_append_mem hp) hf ?_ le_rfl
          refine ⟨fun q hq => ?_, fun q hq => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hq ⊢
            rcases hq with hq | hq
            · exact Or.inl (hI.1 q hq)
            · exact Or.inr hq
          · simp only [List.mem_append, List.mem_singleton] at hq ⊢
            rcases hq with hq | hq
            · rcases hI.2 q hq with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr h
            · exact Or.inl (Or.inr hq)
        · refine reveal p (fun v => (.h'v v,
            { st with nh' := st.nh' + 1, hl' := st.hl' ++ [p], rev := st.rev ++ [p] })) hp
            (fun K => by simp [OKf, plusHyb, hg, ov_nmem hp]) (fun v => ⟨rfl, hf, ?_, rfl⟩)
          refine ⟨fun q hq => ?_, fun q hq => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hq ⊢
            rcases hq with hq | hq
            · exact Or.inl (hI.1 q hq)
            · exact Or.inr hq
          · simp only [List.mem_append, List.mem_singleton] at hq ⊢
            rcases hq with hq | hq
            · rcases hI.2 q hq with h | h
              · exact Or.inl (Or.inl h)
              · right
                rw [h]
                have hqp : (q.1, q.2) ≠ p := fun e => hp (e ▸ hq)
                rw [plusEnc_congrK F pk G _ (Function.update K₀ p v) H q.2 q.1
                  (Function.update_of_ne hqp v K₀).symm]
            · exact Or.inl (Or.inr hq)
      · exact indep (.h'v 0) st (fun K => by simp [OKf, plusHyb, hg]) (fun K => rfl) hf hI le_rfl
    | chal m₀ m₁ =>
      cases hc : st.ch with
      | some w =>
        exact indep (.ct none) st (fun K => by simp [OKf, plusHyb, hc]) (fun K => rfl) hf hI le_rfl
      | none =>
        have hI1 : ∀ q ∈ st.rev, q ∈ st.hl' := by
          intro q hq
          rcases hI.2 q hq with h | h
          · exact h
          · rw [hc] at h; exact absurd h (by simp)
        set p : R × M := (rs, mb' b m₀ m₁)
        by_cases hp : p ∈ st.rev
        · refine indep (.ct (some (plusEnc F G K₀ H pk (mb' b m₀ m₁) rs)))
            { st with ch := some (plusEnc F G K₀ H pk (mb' b m₀ m₁) rs), rev := st.rev ++ [p] }
            (fun K => ?_) (fun K => ov_append_mem hp) hf ?_ le_rfl
          · simp only [OKf, plusHyb, hc]
            rw [plusEnc_congrK F pk G (ov K st.rev K₀) K₀ H _ rs (ov_mem hp)]
          · refine ⟨fun q hq => ?_, fun q hq => ?_⟩
            · exact List.mem_append_left _ (hI.1 q hq)
            · simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with hq | hq
              · exact Or.inl (hI1 q hq)
              · right; subst hq; rfl
        · refine reveal p (fun v => (.ct (some (plusEnc F G (Function.update K₀ p v) H pk
              (mb' b m₀ m₁) rs)),
            { st with ch := some (plusEnc F G (Function.update K₀ p v) H pk (mb' b m₀ m₁) rs), rev := st.rev ++ [p] })) hp (fun K => ?_) (fun v => ⟨rfl, hf, ?_, rfl⟩)
          · simp only [OKf, plusHyb, hc]
            rw [plusEnc_congrK F pk G (ov K st.rev K₀) (Function.update K₀ p (K p)) H _ rs
              (by rw [ov_nmem hp]; exact (Function.update_self p (K p) K₀).symm)]
          · refine ⟨fun q hq => ?_, fun q hq => ?_⟩
            · exact List.mem_append_left _ (hI.1 q hq)
            · simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with hq | hq
              · exact Or.inl (hI1 q hq)
              · right; subst hq; rfl
    | dec y =>
      by_cases hn : st.nd < qD
      · by_cases hy : st.ch = some y
        · exact indep (.pt none) { st with nd := st.nd + 1 } (fun K => by simp [OKf, plusHyb, hn, hy])
            (fun K => rfl) hf (hIc _ rfl rfl rfl) (by simp)
        · set e := pext F pk G K₀ H st y
          set x := F.inv sk y
          set pp : R × M := (x.2 - H x.1, x.1.1 - G (x.2 - H x.1))
          let dd : (R × M → Z) → Bool := fun K =>
            decide (pext F pk G (ov K st.rev K₀) H st y ≠ preal F sk G (ov K st.rev K₀) H st y)
          have hO : ∀ K, OKf F pk sk G H rs b qG qH' qH qD (ov K st.rev K₀) st (.dec y) =
              (.pt e, { st with nd := st.nd + 1, flag := dd K }) := by
            intro K
            simp only [OKf, plusHyb, hn, hy, if_true, if_false, hf, Bool.false_or, dd]
            rw [pext_ov F pk G H K K₀ st hI.1 y]
          simp only [hO]
          have hst0 : ∀ d : Bool, { ({ st with nd := st.nd + 1, flag := d } : PSt M Z R) with flag := false } =
              ({ st with nd := st.nd + 1 } : PSt M Z R) := by
            intro d; cases st; simp_all
          have hfo : ∀ K, indP ((OComp.run (OKf F pk sk G H rs b qG qH' qH qD (ov K st.rev K₀))
              (k (.pt e)) { st with nd := st.nd + 1, flag := dd K }).2.flag = true) ≤
              indP (K pp = x.1.2) + indP ((OComp.run (OKf F pk sk G H rs b qG qH' qH qD (ov K st.rev K₀))
                (k (.pt e)) { st with nd := st.nd + 1 }).2.flag = true) := by
            intro K
            have hfl := plus_flag_or G (ov K st.rev K₀) H qG qH' qH qD
              (fun m₀ m₁ => plusEnc F G (ov K st.rev K₀) H pk (mb' b m₀ m₁) rs)
              (fun m₀ m₁ => [(rs, mb' b m₀ m₁)]) (pext F pk G (ov K st.rev K₀) H)
              (preal F sk G (ov K st.rev K₀) H) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (k (.pt e))
              { st with nd := st.nd + 1, flag := dd K }
            simp only [OKf]
            rw [hfl, hst0]
            refine (indP_or_bool _ _).trans (add_le_add_left ?_ _)
            apply indP_mono
            intro hd
            simp only [dd, decide_eq_true_eq] at hd
            exact flag_new F hF kc G H K K₀ st hI y hy hd
          have h1 : avg (fun K : R × M → Z => indP (K pp = x.1.2)) = 1 / Fintype.card Z := by
            rw [avg_eval pp (fun z => indP (z = x.1.2))]
            exact avg_indP_eq _
          have h2 := ih (.pt e) { st with nd := st.nd + 1 } K₀ hf (hIc _ rfl rfl rfl)
          refine (avg_mono hfo).trans ?_
          rw [avg_add, h1]
          refine (add_le_add (le_refl _) h2).trans (le_of_eq ?_)
          have : (qD - st.nd : ℕ) = (qD - (st.nd + 1) : ℕ) + 1 := by omega
          rw [this]; push_cast; ring
      · exact indep (.pt none) st (fun K => by simp [OKf, plusHyb, hn]) (fun K => rfl) hf hI le_rfl

end
end Sol
end CityOAEP

namespace CityOAEP
namespace Sol
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

theorem avg_updS (rs : R) (f : (R × M → Z) → ℝ) :
    avg (fun K : R × M → Z => avg (fun k : M → Z => f (updS K rs k))) = avg f := by
  let e : (R × M → Z) ≃ (R → M → Z) := Equiv.curry R M Z
  have h1 : avg f = avg (fun Fc : R → M → Z => f (e.symm Fc)) := by
    rw [← avg_equiv e (fun Fc => f (e.symm Fc))]; simp
  have h2 : ∀ (Fc : R → M → Z) (k : M → Z), e.symm (Function.update Fc rs k) = updS (e.symm Fc) rs k := by
    intro Fc k; funext p
    simp only [e, Equiv.curry, Equiv.coe_fn_symm_mk, Function.uncurry, updS]
    by_cases hp : p.1 = rs
    · rw [hp]; simp
    · simp [hp, Function.update_of_ne hp]
  rw [h1, ← avg_update rs (fun Fc => f (e.symm Fc))]
  simp only [h2]
  exact (avg_equiv e.symm (fun K => avg (fun k : M → Z => f (updS K rs k)))).symm

theorem avg3_rot {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => f a b c))) =
      avg (fun c => avg (fun a => avg (fun b => f a b c))) := by
  calc _ = avg (fun a => avg (fun c => avg (fun b => f a b c))) := avg_congr fun a => avg_comm _
    _ = _ := avg_comm _

theorem single_dist (F : TDP (Dom M Z R)) (pk : F.PK) (H : M × Z → R) (rs : R) (m : M)
    (Ψ : Dom M Z R → ℝ) :
    avg (fun x : M × (M → Z) => Ψ (F.eval pk ((m + x.1, x.2 m), rs + H (m + x.1, x.2 m)))) =
      avg (fun s : M × Z => Ψ (F.eval pk (s, rs + H s))) := by
  rw [avg_prod]
  have : ∀ g : M, avg (fun k : M → Z => Ψ (F.eval pk ((m + g, k m), rs + H (m + g, k m)))) =
      avg (fun z : Z => Ψ (F.eval pk ((m + g, z), rs + H (m + g, z)))) := fun g =>
    avg_eval m (fun z => Ψ (F.eval pk ((m + g, z), rs + H (m + g, z))))
  simp only [this]
  rw [← avg_prod (fun x : M × Z => Ψ (F.eval pk ((m + x.1, x.2), rs + H (m + x.1, x.2))))]
  have e := avg_equiv (Equiv.addLeft ((m, (0 : Z)))) (fun s : M × Z => Ψ (F.eval pk (s, rs + H s)))
  simp only [Equiv.coe_addLeft] at e
  rw [← e]
  refine avg_congr fun x => ?_
  have : ((m, (0 : Z)) + x) = (m + x.1, x.2) := by ext <;> simp
  rw [this]

end

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
variable (F : TDP (Dom M Z R)) (qG qH' qH qD : ℕ)

def B2run (pk : F.PK) (G : R → M) (K : R × M → Z) (H : M × Z → R) (rs : R)
    (c : OComp (QryP M Z R) (AnsP M Z R) Bool) (s : M × Z) : Bool × PSt M Z R :=
  OComp.run (plusHyb G K H qG qH' qH qD (fun _ _ => F.eval pk (s, rs + H s)) (fun _ _ => [])
    (pext F pk G K H) (pext F pk G K H)) c PSt.init

def A'run (pk : F.PK) (G : R → M) (K : R × M → Z) (H : M × Z → R) (rs : R) (b : Bool)
    (c : OComp (QryP M Z R) (AnsP M Z R) Bool) : Bool × PSt M Z R :=
  OComp.run (plusHyb G K H qG qH' qH qD (fun m₀ m₁ => plusEnc F G K H pk (mb' b m₀ m₁) rs)
    (fun _ _ => []) (pext F pk G K H) (pext F pk G K H)) c PSt.init

def Realrun (pk : F.PK) (sk : F.SK) (G : R → M) (K : R × M → Z) (H : M × Z → R) (rs : R)
    (b : Bool) (c : OComp (QryP M Z R) (AnsP M Z R) Bool) : Bool × PSt M Z R :=
  OComp.run (plusHyb G K H qG qH' qH qD (fun m₀ m₁ => plusEnc F G K H pk (mb' b m₀ m₁) rs)
    (fun m₀ m₁ => [(rs, mb' b m₀ m₁)]) (preal F sk G K H) (pext F pk G K H)) c PSt.init

theorem stepDB (hF : F.Correct) (kc : F.KC) (G : R → M) (H : M × Z → R) (rs : R) (b : Bool)
    (c : OComp (QryP M Z R) (AnsP M Z R) Bool) :
    avg (fun K : R × M → Z => |bi (Realrun F qG qH' qH qD (F.keygen kc).1 (F.keygen kc).2 G K H rs b c).1 -
      bi (A'run F qG qH' qH qD (F.keygen kc).1 G K H rs b c).1|) ≤ qD / Fintype.card Z := by
  have hDB := plus_DB F hF kc G H rs b qG qH' qH qD c PSt.init (fun _ => 0) rfl
    ⟨by simp [PSt.init], by simp [PSt.init]⟩
  simp only [PSt.init, ov_nil, Nat.sub_zero] at hDB
  refine le_trans (avg_mono fun K => ?_) hDB
  have hirr := (plus_irrel G K H qG qH' qH qD (fun m₀ m₁ => plusEnc F G K H (F.keygen kc).1 (mb' b m₀ m₁) rs)
    (fun m₀ m₁ => [(rs, mb' b m₀ m₁)]) (fun _ _ => []) (pext F (F.keygen kc).1 G K H)
    (preal F (F.keygen kc).2 G K H) (pext F (F.keygen kc).1 G K H)
    (fun s₁ s₂ y h => by unfold pext; rw [h.2.2.2.2.2.2.1]) c PSt.init PSt.init
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).1
  have hfb := plus_flag_bad G K H qG qH' qH qD
    (fun m₀ m₁ => plusEnc F G K H (F.keygen kc).1 (mb' b m₀ m₁) rs)
    (fun m₀ m₁ => [(rs, mb' b m₀ m₁)]) (preal F (F.keygen kc).2 G K H)
    (pext F (F.keygen kc).1 G K H) c
  simp only at hfb
  unfold Realrun A'run
  rw [← hirr]
  show _ ≤ indP ((OComp.run (plusHyb G K H qG qH' qH qD
    (fun m₀ m₁ => plusEnc F G K H (F.keygen kc).1 (mb' b m₀ m₁) rs)
    (fun m₀ m₁ => [(rs, mb' b m₀ m₁)]) (pext F (F.keygen kc).1 G K H)
    (preal F (F.keygen kc).2 G K H)) c PSt.init).2.flag = true)
  by_cases hfl : (OComp.run (plusHyb G K H qG qH' qH qD
    (fun m₀ m₁ => plusEnc F G K H (F.keygen kc).1 (mb' b m₀ m₁) rs)
    (fun m₀ m₁ => [(rs, mb' b m₀ m₁)]) (pext F (F.keygen kc).1 G K H)
    (preal F (F.keygen kc).2 G K H)) c PSt.init).2.flag = true
  · have : indP ((OComp.run (plusHyb G K H qG qH' qH qD
      (fun m₀ m₁ => plusEnc F G K H (F.keygen kc).1 (mb' b m₀ m₁) rs)
      (fun m₀ m₁ => [(rs, mb' b m₀ m₁)]) (pext F (F.keygen kc).1 G K H)
      (preal F (F.keygen kc).2 G K H)) c PSt.init).2.flag = true) = 1 := by
      unfold indP; simp [hfl]
    rw [this]; unfold bi; split_ifs <;> norm_num
  · have h1 : ¬ (OComp.run (plusHyb G K H qG qH' qH qD
        (fun m₀ m₁ => plusEnc F G K H (F.keygen kc).1 (mb' b m₀ m₁) rs)
        (fun m₀ m₁ => [(rs, mb' b m₀ m₁)]) (preal F (F.keygen kc).2 G K H)
        (pext F (F.keygen kc).1 G K H)) c PSt.init).2.flag = true := fun h => hfl (hfb.1.mp h)
    rw [hfb.2 h1]; simp [indP_nonneg]

theorem stepSwap (pk : F.PK) (H : M × Z → R) (rs : R) (b : Bool)
    (c : OComp (QryP M Z R) (AnsP M Z R) Bool) :
    |avg (fun G : R → M => avg (fun K : R × M → Z => bi (A'run F qG qH' qH qD pk G K H rs b c).1)) -
      avg (fun G : R → M => avg (fun K : R × M → Z => avg (fun s : M × Z =>
        bi (B2run F qG qH' qH qD pk G K H rs c s).1)))| ≤
    avg (fun G : R → M => avg (fun K : R × M → Z => avg (fun s : M × Z =>
        indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2)))) := by
  let ch1 : M × (M → Z) → M → M → Dom M Z R := fun x m₀ m₁ =>
    F.eval pk ((mb' b m₀ m₁ + x.1, x.2 (mb' b m₀ m₁)), rs + H (mb' b m₀ m₁ + x.1, x.2 (mb' b m₀ m₁)))
  let B1 : (R → M) → (R × M → Z) → M × (M → Z) → Bool × PSt M Z R := fun G K x =>
    OComp.run (plusHyb G K H qG qH' qH qD (ch1 x) (fun _ _ => [])
      (pext F pk G K H) (pext F pk G K H)) c PSt.init
  have hupd : ∀ G K g k, A'run F qG qH' qH qD pk (Function.update G rs g) (updS K rs k) H rs b c =
      OComp.run (plusHyb (Function.update G rs g) (updS K rs k) H qG qH' qH qD (ch1 (g, k))
        (fun _ _ => []) (pext F pk (Function.update G rs g) (updS K rs k) H)
        (pext F pk (Function.update G rs g) (updS K rs k) H)) c PSt.init := by
    intro G K g k
    unfold A'run
    congr 2
    funext m₀ m₁
    simp [ch1, plusEnc, plusPad, updS]
  -- reparametrization of the extra coins
  have hre : ∀ (Φ : Bool × PSt M Z R → ℝ) (G : R → M),
      avg (fun g : M => avg (fun K : R × M → Z => avg (fun k : M → Z => Φ (B1 G K (g, k))))) =
      avg (fun K : R × M → Z => avg (fun s : M × Z => Φ (B2run F qG qH' qH qD pk G K H rs c s))) := by
    intro Φ G
    rw [avg_comm]
    refine avg_congr fun K => ?_
    rw [← avg_prod (fun x : M × (M → Z) => Φ (B1 G K x))]
    exact plus_single G K H qG qH' qH qD (fun _ _ => []) (pext F pk G K H) (pext F pk G K H) ch1
      (fun s m₀ m₁ => F.eval pk (s, rs + H s))
      (fun m₀ m₁ Ψ => single_dist F pk H rs (mb' b m₀ m₁) Ψ) Φ c PSt.init rfl
  -- until bad
  have hub : ∀ G K g k, |bi (A'run F qG qH' qH qD pk (Function.update G rs g) (updS K rs k) H rs b c).1 -
      bi (B1 G K (g, k)).1| ≤ indP (rs ∈ candR (B1 G K (g, k)).2) := by
    intro G K g k
    rw [hupd]
    have := run_until_bad
      (plusHyb (Function.update G rs g) (updS K rs k) H qG qH' qH qD (ch1 (g, k)) (fun _ _ => [])
        (pext F pk (Function.update G rs g) (updS K rs k) H)
        (pext F pk (Function.update G rs g) (updS K rs k) H))
      (plusHyb G K H qG qH' qH qD (ch1 (g, k)) (fun _ _ => []) (pext F pk G K H) (pext F pk G K H))
      (fun st => rs ∈ candR st)
      (fun st q h => candR_mono _ _ _ _ _ _ _ _ _ _ _ _ st q h)
      (fun st q h => candR_mono _ _ _ _ _ _ _ _ _ _ _ _ st q h)
      (fun st q h => plus_gswap_agree F pk G K H qG qH' qH qD (ch1 (g, k)) (fun _ _ => []) rs g k st q h)
      c PSt.init
    by_cases hB : rs ∈ candR (B1 G K (g, k)).2
    · have : indP (rs ∈ candR (B1 G K (g, k)).2) = 1 := by unfold indP; simp [hB]
      rw [this]; unfold bi; split_ifs <;> norm_num
    · have hB' := fun h => hB (this.1.mp h)
      rw [this.2 hB']; simp only [B1, sub_self, abs_zero]; exact indP_nonneg _
  have hL : avg (fun G : R → M => avg (fun K : R × M → Z => bi (A'run F qG qH' qH qD pk G K H rs b c).1)) =
      avg (fun G : R → M => avg (fun g : M => avg (fun K : R × M → Z => avg (fun k : M → Z =>
        bi (A'run F qG qH' qH qD pk (Function.update G rs g) (updS K rs k) H rs b c).1)))) := by
    rw [← avg_update rs (fun G : R → M => avg (fun K : R × M → Z =>
      bi (A'run F qG qH' qH qD pk G K H rs b c).1))]
    refine avg_congr fun G => avg_congr fun g => ?_
    exact (avg_updS rs (fun K => bi (A'run F qG qH' qH qD pk (Function.update G rs g) K H rs b c).1)).symm
  rw [hL, avg_congr fun G => (hre (fun p => bi p.1) G).symm,
    avg_congr fun G => (hre (fun p => indP (rs ∈ candR p.2)) G).symm]
  refine (abs_avg_sub_le _ _).trans (avg_mono fun G => ?_)
  refine (abs_avg_sub_le _ _).trans (avg_mono fun g => ?_)
  refine (abs_avg_sub_le _ _).trans (avg_mono fun K => ?_)
  refine (abs_avg_sub_le _ _).trans (avg_mono fun k => ?_)
  exact hub G K g k

def B3run (pk : F.PK) (G : R → M) (K : R × M → Z) (H : M × Z → R)
    (c : OComp (QryP M Z R) (AnsP M Z R) Bool) (s : M × Z) (t : R) : Bool × PSt M Z R :=
  OComp.run (plusHyb G K H qG qH' qH qD (fun _ _ => F.eval pk (s, t)) (fun _ _ => [])
    (pext F pk G K H) (pext F pk G K H)) c PSt.init

theorem stepHp (pk : F.PK) (c : OComp (QryP M Z R) (AnsP M Z R) Bool) (G : R → M)
    (K : R × M → Z) (s : M × Z) :
    avg (fun rs : R => avg (fun H : M × Z → R =>
      indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2 ∧
        s ∉ candS G K (B2run F qG qH' qH qD pk G K H rs c s).2))) ≤
      ((qG + qH' : ℕ) : ℝ) / Fintype.card R := by
  have hq : (0:ℝ) ≤ ((qG + qH' : ℕ) : ℝ) / Fintype.card R := by positivity
  have h1 : ∀ rs : R, avg (fun H : M × Z → R =>
      indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2 ∧
        s ∉ candS G K (B2run F qG qH' qH qD pk G K H rs c s).2)) ≤
      avg (fun H : M × Z → R => avg (fun h : R =>
        indP (rs ∈ candR (B3run F qG qH' qH qD pk G K H c s (rs + h)).2))) := by
    intro rs
    rw [← avg_update s (fun H : M × Z → R =>
      indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2 ∧
        s ∉ candS G K (B2run F qG qH' qH qD pk G K H rs c s).2))]
    refine avg_mono fun H => avg_mono fun h => ?_
    have hB2 : B2run F qG qH' qH qD pk G K (Function.update H s h) rs c s =
        OComp.run (plusHyb G K (Function.update H s h) qG qH' qH qD (fun _ _ => F.eval pk (s, rs + h))
          (fun _ _ => []) (pext F pk G K (Function.update H s h))
          (pext F pk G K (Function.update H s h))) c PSt.init := by
      unfold B2run; simp
    rw [hB2]
    have := run_until_bad
      (plusHyb G K (Function.update H s h) qG qH' qH qD (fun _ _ => F.eval pk (s, rs + h))
          (fun _ _ => []) (pext F pk G K (Function.update H s h))
          (pext F pk G K (Function.update H s h)))
      (plusHyb G K H qG qH' qH qD (fun _ _ => F.eval pk (s, rs + h)) (fun _ _ => [])
          (pext F pk G K H) (pext F pk G K H))
      (fun st => s ∈ candS G K st)
      (fun st q hh => candS_mono _ _ _ _ _ _ _ _ _ _ _ G K s st q hh)
      (fun st q hh => candS_mono _ _ _ _ _ _ _ _ _ _ _ G K s st q hh)
      (fun st q hh => plus_hswap_agree F pk G K H qG qH' qH qD _ (fun _ _ => []) s h st q hh)
      c PSt.init
    apply indP_mono
    rintro ⟨hr, hs⟩
    rw [this.2 hs] at hr
    exact hr
  calc _ ≤ avg (fun rs : R => avg (fun H : M × Z → R => avg (fun h : R =>
          indP (rs ∈ candR (B3run F qG qH' qH qD pk G K H c s (rs + h)).2)))) := avg_mono h1
    _ = avg (fun H : M × Z → R => avg (fun rs : R => avg (fun h : R =>
          indP (rs ∈ candR (B3run F qG qH' qH qD pk G K H c s (rs + h)).2)))) := avg_comm _
    _ = avg (fun H : M × Z → R => avg (fun rs : R => avg (fun t : R =>
          indP (rs ∈ candR (B3run F qG qH' qH qD pk G K H c s t).2)))) :=
        avg_congr fun H => avg_congr fun rs =>
          avg_equiv (Equiv.addLeft rs) (fun t => indP (rs ∈ candR (B3run F qG qH' qH qD pk G K H c s t).2))
    _ = avg (fun H : M × Z → R => avg (fun t : R => avg (fun rs : R =>
          indP (rs ∈ candR (B3run F qG qH' qH qD pk G K H c s t).2)))) :=
        avg_congr fun H => avg_comm _
    _ ≤ _ := avg_le_const hq fun H => avg_le_const hq fun t => by
          have hl := plus_len G K H qG qH' qH qD (fun _ _ => F.eval pk (s, t)) (fun _ _ => [])
            (pext F pk G K H) (pext F pk G K H) c
          apply avg_mem_le
          unfold candR B3run
          simp only [List.length_append, List.length_map]
          omega

theorem plusRed_succ (hF : F.Correct) (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) (ω : A.Ω)
    (kc : F.KC) (G : R → M) (K : R × M → Z) (H : M × Z → R) (rs : R) (s : M × Z)
    (h : rs ∈ candR (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs (A.comp ω (F.keygen kc).1) s).2 ∧
      s ∈ candS G K (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs (A.comp ω (F.keygen kc).1) s).2) :
    (plusRed F qG qH' qH qD A).run (ω, G, K, H) (F.keygen kc).1
      (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s) := by
  have hinj : ∀ a b, F.eval (F.keygen kc).1 a = F.eval (F.keygen kc).1 b → a = b := by
    intro a b hab; rw [← hF kc a, ← hF kc b, hab]
  have hsim := plus_sim_eq F qG qH' qH qD A ω G K H (F.keygen kc).1
    (F.eval (F.keygen kc).1 (s, rs + H s)) (fun _ _ => []) (pext F (F.keygen kc).1 G K H)
  obtain ⟨e1, e2, e3⟩ := hsim
  have hR : plusCandR (plusSimRun F qG qH' qH qD A ω G K H (F.keygen kc).1
      (F.eval (F.keygen kc).1 (s, rs + H s))) =
      candR (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs (A.comp ω (F.keygen kc).1) s).2 := by
    unfold plusCandR candR B2run; rw [e1, e2]
  have hS : plusCandS G K (plusSimRun F qG qH' qH qD A ω G K H (F.keygen kc).1
      (F.eval (F.keygen kc).1 (s, rs + H s))) =
      candS G K (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs (A.comp ω (F.keygen kc).1) s).2 := by
    unfold plusCandS candS B2run; rw [e2, e3]
  show ((((pairs (plusCandR _) (plusCandS G K _)).find? _).map _).getD _) = _
  rw [hR, hS]
  have hmem : (rs, s) ∈ pairs (candR (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs
      (A.comp ω (F.keygen kc).1) s).2) (candS G K (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs
      (A.comp ω (F.keygen kc).1) s).2) := by
    simp only [pairs, List.mem_flatMap, List.mem_map]
    exact ⟨rs, h.1, s, h.2, rfl⟩
  set L := pairs (candR (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs
      (A.comp ω (F.keygen kc).1) s).2) (candS G K (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs
      (A.comp ω (F.keygen kc).1) s).2)
  cases hf : L.find? (fun p => decide (F.eval (F.keygen kc).1 (p.2, p.1 + H p.2) =
      F.eval (F.keygen kc).1 (s, rs + H s))) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (hf _ hmem) (by simp)
  | some p =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    simp only [Option.map_some, Option.getD_some]
    exact hinj _ _ this

theorem avg5_rot {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => avg (fun e => f a b c d e))))) =
      avg (fun b => avg (fun c => avg (fun d => avg (fun e => avg (fun a => f a b c d e))))) := by
  rw [avg_comm]
  refine avg_congr fun b => ?_
  rw [avg_comm]
  refine avg_congr fun c => ?_
  rw [avg_comm]
  refine avg_congr fun d => ?_
  rw [avg_comm]

theorem avg5_add {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f g : A → B → C → D → E → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => avg (fun e => f a b c d e + g a b c d e))))) =
      avg (fun a => avg (fun b => avg (fun c => avg (fun d => avg (fun e => f a b c d e))))) +
      avg (fun a => avg (fun b => avg (fun c => avg (fun d => avg (fun e => g a b c d e))))) := by
  rw [← avg_add]; refine avg_congr fun a => ?_
  rw [← avg_add]; refine avg_congr fun b => ?_
  rw [← avg_add]; refine avg_congr fun c => ?_
  rw [← avg_add]; refine avg_congr fun d => ?_
  rw [← avg_add]

theorem plus_bad_total (hF : F.Correct) (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) (ω : A.Ω)
    (kc : F.KC) :
    avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M => avg (fun K : R × M → Z =>
      avg (fun s : M × Z => indP (rs ∈ candR (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs
        (A.comp ω (F.keygen kc).1) s).2)))))) ≤
    avg (fun H : M × Z → R => avg (fun G : R → M => avg (fun K : R × M → Z => avg (fun s : M × Z =>
      avg (fun t : R => indP ((plusRed F qG qH' qH qD A).run (ω, G, K, H) (F.keygen kc).1
        (F.eval (F.keygen kc).1 (s, t)) = (s, t))))))) + ((qG + qH' : ℕ) : ℝ) / Fintype.card R := by
  set pk := (F.keygen kc).1
  set c := A.comp ω pk
  have hq : (0:ℝ) ≤ ((qG + qH' : ℕ) : ℝ) / Fintype.card R := by positivity
  have hsplit : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M => avg (fun K : R × M → Z =>
      avg (fun s : M × Z => indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2)))))) ≤
      avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M => avg (fun K : R × M → Z =>
      avg (fun s : M × Z => indP ((plusRed F qG qH' qH qD A).run (ω, G, K, H) pk
        (F.eval pk (s, rs + H s)) = (s, rs + H s)) +
        indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2 ∧
          s ∉ candS G K (B2run F qG qH' qH qD pk G K H rs c s).2)))))) := by
    refine avg_mono fun rs => avg_mono fun H => avg_mono fun G => avg_mono fun K => avg_mono fun s => ?_
    have e1 := indP_le_split (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2)
      (s ∈ candS G K (B2run F qG qH' qH qD pk G K H rs c s).2)
    have e2 := indP_mono (plusRed_succ F qG qH' qH qD hF A ω kc G K H rs s)
    linarith
  rw [avg5_add (fun rs H G K s => indP ((plusRed F qG qH' qH qD A).run (ω, G, K, H) pk
        (F.eval pk (s, rs + H s)) = (s, rs + H s)))
      (fun rs H G K s => indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2 ∧
          s ∉ candS G K (B2run F qG qH' qH qD pk G K H rs c s).2))] at hsplit
  have h1 : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M => avg (fun K : R × M → Z =>
      avg (fun s : M × Z => indP ((plusRed F qG qH' qH qD A).run (ω, G, K, H) pk
        (F.eval pk (s, rs + H s)) = (s, rs + H s))))))) =
      avg (fun H : M × Z → R => avg (fun G : R → M => avg (fun K : R × M → Z => avg (fun s : M × Z =>
      avg (fun t : R => indP ((plusRed F qG qH' qH qD A).run (ω, G, K, H) pk
        (F.eval pk (s, t)) = (s, t))))))) := by
    rw [avg5_rot (fun rs H G K s => indP ((plusRed F qG qH' qH qD A).run (ω, G, K, H) pk
        (F.eval pk (s, rs + H s)) = (s, rs + H s)))]
    refine avg_congr fun H => avg_congr fun G => avg_congr fun K => avg_congr fun s => ?_
    exact avg_equiv (Equiv.addRight (H s)) (fun t => indP ((plusRed F qG qH' qH qD A).run (ω, G, K, H) pk
        (F.eval pk (s, t)) = (s, t)))
  have h2 : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M => avg (fun K : R × M → Z =>
      avg (fun s : M × Z => indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2 ∧
          s ∉ candS G K (B2run F qG qH' qH qD pk G K H rs c s).2)))))) ≤
      ((qG + qH' : ℕ) : ℝ) / Fintype.card R := by
    rw [avg5_rot (fun rs H G K s => indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2 ∧
          s ∉ candS G K (B2run F qG qH' qH qD pk G K H rs c s).2))]
    rw [avg5_rot (fun H G K s rs => indP (rs ∈ candR (B2run F qG qH' qH qD pk G K H rs c s).2 ∧
          s ∉ candS G K (B2run F qG qH' qH qD pk G K H rs c s).2))]
    exact avg_le_const hq fun G => avg_le_const hq fun K => avg_le_const hq fun s =>
      stepHp F qG qH' qH qD pk c G K s
  linarith

theorem plus_per (hF : F.Correct) (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) (ω : A.Ω)
    (kc : F.KC) (rs : R) (H : M × Z → R) :
    |avg (fun G : R → M => avg (fun K : R × M → Z => bi (Realrun F qG qH' qH qD (F.keygen kc).1
        (F.keygen kc).2 G K H rs false (A.comp ω (F.keygen kc).1)).1)) -
      avg (fun G : R → M => avg (fun K : R × M → Z => bi (Realrun F qG qH' qH qD (F.keygen kc).1
        (F.keygen kc).2 G K H rs true (A.comp ω (F.keygen kc).1)).1))| ≤
    2 * ((qD : ℝ) / Fintype.card Z) + 2 * avg (fun G : R → M => avg (fun K : R × M → Z =>
      avg (fun s : M × Z => indP (rs ∈ candR (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs
        (A.comp ω (F.keygen kc).1) s).2)))) := by
  have hz : (0:ℝ) ≤ (qD : ℝ) / Fintype.card Z := by positivity
  have hb : ∀ b, |avg (fun G : R → M => avg (fun K : R × M → Z => bi (Realrun F qG qH' qH qD
      (F.keygen kc).1 (F.keygen kc).2 G K H rs b (A.comp ω (F.keygen kc).1)).1)) -
      avg (fun G : R → M => avg (fun K : R × M → Z => avg (fun s : M × Z =>
        bi (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs (A.comp ω (F.keygen kc).1) s).1)))| ≤
      (qD : ℝ) / Fintype.card Z + avg (fun G : R → M => avg (fun K : R × M → Z =>
      avg (fun s : M × Z => indP (rs ∈ candR (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs
        (A.comp ω (F.keygen kc).1) s).2)))) := by
    intro b
    have h1 : |avg (fun G : R → M => avg (fun K : R × M → Z => bi (Realrun F qG qH' qH qD
        (F.keygen kc).1 (F.keygen kc).2 G K H rs b (A.comp ω (F.keygen kc).1)).1)) -
        avg (fun G : R → M => avg (fun K : R × M → Z =>
          bi (A'run F qG qH' qH qD (F.keygen kc).1 G K H rs b (A.comp ω (F.keygen kc).1)).1))| ≤
        (qD : ℝ) / Fintype.card Z :=
      (abs_avg_sub_le _ _).trans (avg_le_const hz fun G => (abs_avg_sub_le _ _).trans
        (stepDB F qG qH' qH qD hF kc G H rs b _))
    have h2 := stepSwap F qG qH' qH qD (F.keygen kc).1 H rs b (A.comp ω (F.keygen kc).1)
    exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  have h0 := hb false
  have h1 := hb true
  rw [abs_sub_comm] at h1
  calc _ ≤ _ := abs_sub_le _ (avg (fun G : R → M => avg (fun K : R × M → Z => avg (fun s : M × Z =>
        bi (B2run F qG qH' qH qD (F.keygen kc).1 G K H rs (A.comp ω (F.keygen kc).1) s).1)))) _
    _ ≤ _ := add_le_add h0 h1
    _ = _ := by ring

theorem plus_P_eq (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) (b : Bool) :
    prob (fun w => plusOut F qG qH' qH qD A b w = true) =
      avg (fun ω : A.Ω => avg (fun kc : F.KC => avg (fun rs : R => avg (fun H : M × Z → R =>
        avg (fun G : R → M => avg (fun K : R × M → Z => bi (Realrun F qG qH' qH qD (F.keygen kc).1
          (F.keygen kc).2 G K H rs b (A.comp ω (F.keygen kc).1)).1)))))) := by
  rw [prob_eq_avg, avg_prod]
  refine avg_congr fun ω => ?_
  rw [avg_prod]; refine avg_congr fun kc => ?_
  rw [avg_prod]; refine avg_congr fun rs => ?_
  rw [avg_prod3, avg3_rot]
  refine avg_congr fun H => avg_congr fun G => avg_congr fun K => ?_
  rw [plus_real_eq F qG qH' qH qD A b _ (fun m₀ m₁ => [(rs, mb' b m₀ m₁)])
    (pext F (F.keygen kc).1 G K H)]
  rfl

theorem plus_ow_eq (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) :
    advOW F (plusRed F qG qH' qH qD A) = avg (fun ω : A.Ω => avg (fun kc : F.KC =>
      avg (fun H : M × Z → R => avg (fun G : R → M => avg (fun K : R × M → Z => avg (fun s : M × Z =>
      avg (fun t : R => indP ((plusRed F qG qH' qH qD A).run (ω, G, K, H) (F.keygen kc).1
        (F.eval (F.keygen kc).1 (s, t)) = (s, t))))))))) := by
  unfold advOW
  rw [prob_eq_avg, avg_prod3]
  erw [avg_prod]
  refine avg_congr fun ω => ?_
  rw [avg_prod3]
  rw [avg4_swap (fun G K H kc => avg (fun x : Dom M Z R => _))]
  rw [avg_comm]
  refine avg_congr fun kc => avg_congr fun H => avg_congr fun G => avg_congr fun K => ?_
  rw [avg_prod]
  refine avg_congr fun s => avg_congr fun t => ?_
  exact ite_eq_indP

theorem avg_aff_le {X : Type*} [Fintype X] {f g : X → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, f x ≤ a + b * g x) : avg f ≤ a + b * avg g := by
  refine (avg_mono h).trans ?_
  rw [avg_add, avg_mul_const]; linarith [avg_const_le (X := X) a ha]

theorem plus_key (hF : F.Correct) (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) (ω : A.Ω)
    (kc : F.KC) :
    avg (fun rs : R => avg (fun H : M × Z → R =>
      |avg (fun G : R → M => avg (fun K : R × M → Z => bi (Realrun F qG qH' qH qD (F.keygen kc).1
        (F.keygen kc).2 G K H rs false (A.comp ω (F.keygen kc).1)).1)) -
      avg (fun G : R → M => avg (fun K : R × M → Z => bi (Realrun F qG qH' qH qD (F.keygen kc).1
        (F.keygen kc).2 G K H rs true (A.comp ω (F.keygen kc).1)).1))|)) ≤
    (2 * ((qD : ℝ) / Fintype.card Z) + 2 * (((qG + qH' : ℕ) : ℝ) / Fintype.card R)) +
      2 * avg (fun H : M × Z → R => avg (fun G : R → M => avg (fun K : R × M → Z =>
        avg (fun s : M × Z => avg (fun t : R => indP ((plusRed F qG qH' qH qD A).run (ω, G, K, H)
          (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, t)) = (s, t))))))) := by
  have hz : (0:ℝ) ≤ 2 * ((qD : ℝ) / Fintype.card Z) := by positivity
  have h1 := avg_aff_le hz (fun rs => avg_aff_le hz (fun H => plus_per F qG qH' qH qD hF A ω kc rs H))
  have h2 := plus_bad_total F qG qH' qH qD hF A ω kc
  linarith

theorem sol_oaepplus_cca (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH' qH qD : ℕ)
    (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) :
    advPlus F qG qH' qH qD A ≤
      2 * advOW F (plusRed F qG qH' qH qD A) + 2 * ((qH' : ℝ) + qD) / Fintype.card Z +
        2 * ((qD : ℝ) + 1) * ((qG : ℝ) + qH' + 1) / Fintype.card R := by
  have hc : (0:ℝ) ≤ 2 * ((qD : ℝ) / Fintype.card Z) + 2 * (((qG + qH' : ℕ) : ℝ) / Fintype.card R) := by
    positivity
  have hmain : advPlus F qG qH' qH qD A ≤
      (2 * ((qD : ℝ) / Fintype.card Z) + 2 * (((qG + qH' : ℕ) : ℝ) / Fintype.card R)) +
        2 * advOW F (plusRed F qG qH' qH qD A) := by
    unfold advPlus
    rw [plus_P_eq, plus_P_eq, plus_ow_eq]
    refine (abs_avg4 _ _).trans ?_
    exact avg_aff_le hc (fun ω => avg_aff_le hc (fun kc => plus_key F qG qH' qH qD hF A ω kc))
  have hZ : (qD : ℝ) / Fintype.card Z ≤ ((qH' : ℝ) + qD) / Fintype.card Z :=
    div_le_div_of_nonneg_right (by have : (0:ℝ) ≤ qH' := by positivity
                                   linarith) (by positivity)
  have hR : ((qG + qH' : ℕ) : ℝ) / Fintype.card R ≤ ((qD : ℝ) + 1) * ((qG : ℝ) + qH' + 1) / Fintype.card R := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast
    have a : (0:ℝ) ≤ qD := by positivity
    have b : (0:ℝ) ≤ qG := by positivity
    have c : (0:ℝ) ≤ qH' := by positivity
    nlinarith
  have e1 : 2 * ((qH' : ℝ) + qD) / Fintype.card Z = 2 * (((qH' : ℝ) + qD) / Fintype.card Z) := by ring
  have e2 : 2 * ((qD : ℝ) + 1) * ((qG : ℝ) + qH' + 1) / Fintype.card R =
      2 * (((qD : ℝ) + 1) * ((qG : ℝ) + qH' + 1) / Fintype.card R) := by ring
  rw [e1, e2]
  linarith

end
end Sol
end CityOAEP

open CityOAEP in
theorem solution {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH' qH qD : ℕ)
    (A : OAdv F.PK (QryP M Z R) (AnsP M Z R) Bool) :
    advPlus F qG qH' qH qD A ≤
      2 * advOW F (plusRed F qG qH' qH qD A) + 2 * ((qH' : ℝ) + qD) / Fintype.card Z +
        2 * ((qD : ℝ) + 1) * ((qG : ℝ) + qH' + 1) / Fintype.card R := by
  exact CityOAEP.Sol.sol_oaepplus_cca F hF qG qH' qH qD A
