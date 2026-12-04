-- Prove2me | solution 1 for PIRLB.compress_perfect
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:04:33.5497+00:00
-- url     : https://prove2.me/submissions/9171d105-3a67-411b-b757-fc3fd163a381

import Definitions.hex_f3.hex_64.Def_PIRLB

open Finset
namespace PIRLB

private theorem prob_uniform_pair {A B : Type*} [Fintype A] [Fintype B]
    (event : A × B → Prop) :
    prob event = (∑ a, prob fun b => event (a,b)) / Fintype.card A := by
  classical
  simp only [prob, ← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm]

private theorem prob_false_eq_compl {B : Type*} [Fintype B] [Nonempty B]
    (f : B → Bool) :
    prob (fun b => f b = false) = 1 - prob (fun b => f b = true) := by
  classical
  have hc : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let a := fun b : B => if f b = true then (1:ℝ) else 0
  have he : prob (fun b => f b = false) = (∑ b, (1-a b)) / Fintype.card B := by
    unfold prob
    rw [← Finset.sum_boole (R := ℝ)]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : f b = false <;> simp [a,hb, Bool.eq_true_of_not_eq_false, Bool.eq_false_of_not_eq_true]
  calc
    _ = (∑ b, (1-a b)) / Fintype.card B := he
    _ = 1 - (∑ b, a b) / Fintype.card B := by
      simp [Finset.sum_sub_distrib, sub_div, hc]
    _ = _ := by
      simp [prob,a, Finset.sum_boole]
      congr 1
      ext b
      simp

private theorem prob_uniform_challenge {B : Type*} [Fintype B] [Nonempty B]
    (f₀ f₁ : B → Bool) :
    prob (fun x : Bool × B => (if x.1 then f₁ x.2 else f₀ x.2) = x.1) =
      (1 + prob (fun b => f₁ b = true) - prob (fun b => f₀ b = true)) / 2 := by
  rw [prob_uniform_pair, Fintype.sum_bool]
  change (prob (fun b => f₁ b = true) + prob (fun b => f₀ b = false)) / (Fintype.card Bool : ℝ) = _
  rw [Fintype.card_bool]
  push_cast
  rw [prob_false_eq_compl]
  ring

namespace Scheme
variable {n k s : ℕ} (P : Scheme n k s)

/-- The Boolean verdict of a server-side test on one online execution. -/
def testOut (A : List Bits × List Bits → P.E → OComp P.X P.Y Bool)
    (D : DB n) (Q : Batch n k) (ω : P.Coins) : Bool :=
  let x := P.run D Q ω
  (A (x.cmsgs, x.smsgs) (P.enc D ω)).eval (P.oracle ω.1)

/-- Converting the uniform challenge game into an additive bound on an event. -/
theorem private_test {δ : ℝ} {q : ℕ} (hp : P.Private δ q)
    (D : DB n) (Q₀ Q₁ : Batch n k)
    (A : List Bits × List Bits → P.E → OComp P.X P.Y Bool)
    (hb : ∀ τ e, (A τ e).QueryBounded q) :
    prob (fun ω => P.testOut A D Q₁ ω = true) ≤
      prob (fun ω => P.testOut A D Q₀ ω = true) + 2 * δ := by
  have h := hp D Q₀ Q₁ A hb
  have he : prob (fun x : Bool × P.Coins =>
      (if x.1 then P.testOut A D Q₁ x.2 else P.testOut A D Q₀ x.2) = x.1) ≤
      1 / 2 + δ := by
    convert h using 1
    congr 1
    funext ⟨b,ω⟩
    cases b <;> rfl
  rw [prob_uniform_challenge] at he
  linarith

/-- Privacy transfer for an independent finite random choice of a q-query test. -/
theorem private_random_test {R : Type*} [Fintype R] [Nonempty R]
    {δ : ℝ} {q : ℕ} (hp : P.Private δ q)
    (D : DB n) (Q₀ Q₁ : Batch n k)
    (A : R → List Bits × List Bits → P.E → OComp P.X P.Y Bool)
    (hb : ∀ r τ e, (A r τ e).QueryBounded q) :
    prob (fun x : R × P.Coins => P.testOut (A x.1) D Q₁ x.2 = true) ≤
      prob (fun x : R × P.Coins => P.testOut (A x.1) D Q₀ x.2 = true) + 2 * δ := by
  classical
  rw [prob_uniform_pair, prob_uniform_pair]
  have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (∑ r : R, (prob (fun ω => P.testOut (A r) D Q₀ ω = true) + 2 * δ)) / Fintype.card R :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun r _ => P.private_test hp D Q₀ Q₁ (A r) (hb r)) (by positivity)
    _ = _ := by simp [Finset.sum_add_distrib, add_div, hc]

end Scheme
end PIRLB

namespace PIRLB.Compression


noncomputable section

theorem finite_range_code {A B : Type*} [Fintype A] (fallback : B)
    (f : A → B) (t : ℕ) (ht : (Set.range f).ncard ≤ 2^t) :
    ∃ enc : A → Fin (2^t), ∃ dec : Fin (2^t) → B, ∀ a, dec (enc a) = f a := by
  classical
  letI : Fintype (Set.range f) := Fintype.ofFinite _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Set.range f) (β := Fin (2^t)) (by simpa using ht)
  let unpack (i : Fin (2^t)) : B :=
    if h : ∃ x : Set.range f, e x = i then (Classical.choose h).val else fallback
  refine ⟨fun a => e ⟨f a, a, rfl⟩, unpack, ?_⟩
  intro a
  let x : Set.range f := ⟨f a,a,rfl⟩
  have hx : ∃ y, e y = e x := ⟨x,rfl⟩
  change unpack (e x) = x.val
  simpa only [unpack, dif_pos hx] using congrArg Subtype.val (e.injective (Classical.choose_spec hx))

end
end PIRLB.Compression

namespace PIRLB.PerfectCompress
open Finset Compression
noncomputable section

private def post {X Y α β : Type} (f : α → β) : OComp X Y α → OComp X Y β
  | .ret a => .ret (f a)
  | .query x c => .query x (fun y => post f (c y))

private theorem post_eval {X Y α β : Type} (f : α → β) (c : OComp X Y α) (O : X → Y) :
    (post f c).eval O = f (c.eval O) := by induction c <;> simp_all [post, OComp.eval]

private theorem post_queries {X Y α β : Type} (f : α → β) (c : OComp X Y α) (O : X → Y) :
    (post f c).queries O = c.queries O := by induction c <;> simp_all [post, OComp.queries]

private theorem lower_averaged {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (event : A × B → Prop) (v : ℝ) (h : ∀ b, v ≤ prob (fun a => event (a,b))) :
    v ≤ prob event := by
  classical
  have hpair : prob event = (∑ b, prob (fun a => event (a,b))) / Fintype.card B := by
    simp only [prob, ← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type,
      ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul]
    rw [Finset.sum_comm]
  rw [hpair, le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  calc
    _ = ∑ _b : B, v := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun b _ => h b

private theorem independent_guess {A B : Type*} [Fintype A] [Fintype B]
    (g : B → A) (F : A → B → Prop) :
    prob (fun b => F (g b) b) / Fintype.card A ≤ prob (fun p : A × B => F p.1 p.2) := by
  classical
  let S := Finset.univ.filter (fun b => F (g b) b)
  let T := Finset.univ.filter (fun p : A × B => F p.1 p.2)
  have hc : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun b => (g b,b))
    · intro b hb
      simpa [T, S] using hb
    · intro _ _ _ _ h
      exact congrArg Prod.snd h
  change (S.card : ℝ) / Fintype.card B / Fintype.card A ≤ (T.card : ℝ) / Fintype.card (A×B)
  rw [div_div, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card B : ℝ) (Fintype.card A)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private theorem download_code {n k s t : ℕ} (P : Scheme n k s) (hdown : P.DownloadBits t)
    (Q₀ : Batch n k) :
    ∃ enc : P.Coins → DB n → Fin (2^t),
    ∃ dec : P.Coins → Fin (2^t) → List Bits,
      ∀ w d, dec w (enc w d) = (P.run d Q₀ w).smsgs := by
  classical
  let f (o : P.ΩO) (a : DB n × Batch n k × P.ΩI × P.ΩS × P.ΩC) :=
    (P.run a.1 a.2.1 (o, a.2.2)).smsgs
  have hx (o : P.ΩO) := finite_range_code [] (f o) t (hdown o)
  choose enc dec hc using hx
  exact ⟨fun w d => enc w.1 (d,Q₀,w.2), fun w a => dec w.1 a,
    fun w d => hc w.1 (d,Q₀,w.2)⟩

theorem compression {n k s : ℕ} (hn : 0 < n) (P : Scheme n k s) (t q : ℕ) (ε : ℝ)
    (hdet : Subsingleton P.ΩC) (hdown : P.DownloadBits t) (hq : P.ClientQueries q)
    (hcor : P.Correct ε) (hpriv : P.Private 0 q) :
    ∃ T : DualPIR n k t s, ε * (2 : ℝ) ^ (-(s : ℤ)) ≤ T.success := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let wc : P.ΩC := Classical.ofNonempty
  let Q₀ : Batch n k := fun _ => ⟨0, hn⟩
  obtain ⟨enc,dec,hdec⟩ := download_code P hdown Q₀
  let R := Fin (2^s) × P.Coins
  let answer (r : R) (Q : Batch n k) (ss : List Bits) :=
    (P.output r.1 Q wc ss).eval (P.oracle r.2.1)
  let T : DualPIR n k t s := {
    R := R
    advice := fun r d => enc r.2 d
    hint := fun _ _ _ _ => 0
    recon := fun r Q a _ => answer r Q (dec r.2 a) }
  refine ⟨T, ?_⟩
  change _ ≤ prob (fun x : R × DB n × Batch n k =>
    answer x.1 x.2.2 (dec x.1.2 (enc x.1.2 x.2.1)) = read x.2.1 x.2.2)
  simp_rw [hdec]
  apply lower_averaged
  rintro ⟨D,Q⟩
  let F (Q' : Batch n k) (g : Fin (2^s)) (w : P.Coins) : Prop :=
    answer (g,w) Q (P.run D Q' w).smsgs = read D Q
  change _ ≤ prob (fun x : R => F Q₀ x.1 x.2)
  let test (g : Fin (2^s)) (τ : List Bits × List Bits) (_ : P.E) :=
    post (fun a => decide (a = read D Q)) (P.output g Q wc τ.2)
  have hb (g : Fin (2^s)) (τ : List Bits × List Bits) (e : P.E) :
      (test g τ e).QueryBounded q := by
    intro O
    simp only [test, post_queries]
    exact le_trans (Nat.le_add_left _ _) (hq O g Q wc τ.2)
  have ht (Q' : Batch n k) (g : Fin (2^s)) (w : P.Coins) :
      P.testOut (test g) D Q' w = true ↔ F Q' g w := by
    simp [Scheme.testOut, test, post_eval, F, answer]
  have hh := P.private_random_test hpriv D Q₀ Q test hb
  simp only [ht, mul_zero, add_zero] at hh
  apply le_trans _ hh
  have hg := independent_guess (P.state D) (F Q)
  apply le_trans _ hg
  have he (w : P.Coins) : F Q (P.state D w) w ↔ P.answer D Q w = read D Q := by
    change (P.output (P.state D w) Q wc (P.run D Q w).smsgs).eval (P.oracle w.1) = _ ↔ _
    rw [hdet.elim wc w.2.2.2]
    rfl
  simp only [he, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hcor D Q) (by positivity)

end
end PIRLB.PerfectCompress

theorem solution {n k s : ℕ} (hn : 0 < n) (P : PIRLB.Scheme n k s) (t q : ℕ) (ε : ℝ)
    (hdet : Subsingleton P.ΩC) (hdown : P.DownloadBits t) (hq : P.ClientQueries q)
    (hcor : P.Correct ε) (hpriv : P.Private 0 q) :
    ∃ T : PIRLB.DualPIR n k t s, ε * (2 : ℝ) ^ (-(s : ℤ)) ≤ T.success :=
  PIRLB.PerfectCompress.compression hn P t q ε hdet hdown hq hcor hpriv
