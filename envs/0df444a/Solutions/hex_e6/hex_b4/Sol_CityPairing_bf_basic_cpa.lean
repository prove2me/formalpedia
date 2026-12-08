-- Prove2me | solution 1 for CityPairing.bf_basic_cpa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:45:55.151263+00:00
-- url     : https://prove2.me/submissions/f85239ef-0d42-4706-9755-4d03d1616170

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

-- ===== Prob =====
namespace CityPairing

open Finset

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext; simp

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w hw => by simp at hw ⊢; exact h w hw)

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ w, E w) :
    prob E = 1 := by
  classical
  unfold prob
  rw [Finset.filter_true_of_mem (fun w _ => h w), Finset.card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

lemma prob_equiv {α β : Type*} [Fintype α] [Fintype β] (f : α ≃ β) (E : β → Prop) :
    prob (fun a => E (f a)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr f]
  congr 1
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

lemma prob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun w : α × β => E w.1) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have hb : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx : ∀ x : α, (∑ _y : β, if E x then (1:ℝ) else 0) =
      (Fintype.card β : ℝ) * (if E x then 1 else 0) := fun x => by simp
  simp only [hx, Nat.cast_mul]
  rw [← Finset.mul_sum]
  rw [mul_comm (Fintype.card α : ℝ), mul_div_mul_left _ _ hb]

lemma prob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (E : β → Prop) :
    prob (fun w : α × β => E w.2) = prob E := by
  have := prob_equiv (Equiv.prodComm α β) (fun w : β × α => E w.1)
  simp only [Equiv.prodComm_apply, Prod.fst_swap] at this
  rw [this, prob_fst]

lemma prob_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
  rw [div_eq_one_iff_eq this]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
  · simp
  · intro w _; by_cases h : E w <;> simp [h]

lemma prob_prod_eq_avg {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / (Fintype.card α : ℝ) := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [prob_eq_sum]
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card β : ℝ)]

lemma prob_prod_ge {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (W : α → Prop)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ a, W a → c ≤ prob (fun b => E (a, b))) :
    c * prob W ≤ prob E := by
  classical
  rw [prob_prod_eq_avg, prob_eq_sum, mul_div_assoc', Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases hW : W a
  · simp only [hW, if_true, mul_one]; exact h a hW
  · simp only [hW, if_false, mul_zero]; exact prob_nonneg _

/-- pointwise equality of the inner probabilities. -/
lemma prob_prod_congr {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E : α × β → Prop) (F : α × γ → Prop)
    (h : ∀ a, prob (fun b => E (a, b)) = prob (fun c => F (a, c))) : prob E = prob F := by
  rw [prob_prod_eq_avg, prob_prod_eq_avg F]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => h a)

lemma prob_pi_forall {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (P : ι → α → Prop) :
    prob (fun w : ι → α => ∀ i, P i (w i)) = ∏ i, prob (P i) := by
  classical
  have hc : (Finset.univ.filter (fun w : ι → α => ∀ i, P i (w i))).card =
      ∏ i, (Finset.univ.filter (P i)).card := by
    have h1 : (Finset.univ.filter (fun w : ι → α => ∀ i, P i (w i))) =
        Fintype.piFinset (fun i => Finset.univ.filter (P i)) := by
      ext w; simp [Fintype.mem_piFinset]
    rw [h1, Fintype.card_piFinset]
  rw [prob_eq_sum, Finset.sum_boole, Fintype.card_pi]
  simp only [prob_eq_sum, Finset.sum_boole]
  rw [Finset.prod_div_distrib]
  push_cast
  congr 1
  rw [← Nat.cast_prod]
  exact_mod_cast hc

/-- Probability that a coordinate of a uniform `c : M → Fin N` pattern holds. -/
lemma coin_pattern_prob {M : Type} [Fintype M] [DecidableEq M] (N : ℕ) [NeZero N]
    (T : Finset M) (m0 : M) (hm0 : m0 ∉ T) :
    prob (fun c : M → Fin N => (∀ m ∈ T, (c m).val ≠ 0) ∧ (c m0).val = 0) =
      (1 / N) * (1 - 1 / N) ^ T.card := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h0 : prob (fun v : Fin N => v.val = 0) = 1 / N := by
    unfold prob
    rw [Fintype.card_fin]
    congr 1
    norm_cast
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have h1 : prob (fun v : Fin N => v.val ≠ 0) = 1 - 1 / N := by
    rw [prob_compl, h0]
  have htrue : prob (fun _ : Fin N => True) = 1 := by
    unfold prob; simp
  rw [prob_congr (F := fun c : M → Fin N => ∀ m, (fun m (v : Fin N) =>
      (m ∈ T → v.val ≠ 0) ∧ (m = m0 → v.val = 0)) m (c m))]
  · rw [prob_pi_forall (fun m (v : Fin N) => (m ∈ T → v.val ≠ 0) ∧ (m = m0 → v.val = 0))]
    have hf : ∀ m, prob (fun v : Fin N => (m ∈ T → v.val ≠ 0) ∧ (m = m0 → v.val = 0)) =
        (if m = m0 then (1 / (N : ℝ)) else if m ∈ T then 1 - 1 / (N : ℝ) else (1 : ℝ)) := by
      intro m
      by_cases hm : m = m0
      · subst hm; simp only [hm0, false_imp_iff, true_and, if_true]; rw [← h0]
        exact prob_congr (fun v => by simp)
      · by_cases hT : m ∈ T
        · simp only [hm, hT, if_false, if_true]; rw [← h1]
          exact prob_congr (fun v => by simp [hm])
        · simp only [hm, hT, if_false]; rw [← htrue]
          exact prob_congr (fun v => by simp [hm, hT])
    simp only [hf]
    rw [Finset.prod_ite, Finset.prod_ite_mem]
    have hs : (Finset.univ.filter (fun m => m = m0)) = {m0} := by ext; simp
    rw [hs, Finset.prod_singleton]
    congr 1
    have : (Finset.univ.filter (fun m => ¬ m = m0)) ∩ T = T := by
      ext m; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun h' => hm0 (h' ▸ h), h⟩
    rw [this, Finset.prod_const]
  · intro c
    constructor
    · rintro ⟨hT, h0⟩ m
      exact ⟨hT m, fun h => h ▸ h0⟩
    · intro h
      exact ⟨fun m hm => (h m).1 hm, (h m0).2 rfl⟩

lemma exp_neg_one_le (q : ℕ) : Real.exp (-1) ≤ (1 - 1 / ((q : ℝ) + 1)) ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : 1 - 1 / ((q : ℝ) + 1) = (1 / (q : ℝ) + 1)⁻¹ := by field_simp; ring
    have h4 : Real.exp (-(1 / (q : ℝ))) ≤ 1 - 1 / ((q : ℝ) + 1) := by
      rw [Real.exp_neg, h1]
      exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
    calc Real.exp (-1) = Real.exp (-(1 / (q : ℝ))) ^ q := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h4 q

/-- The Coron pattern bound: with `N = q + 1` and `|T| ≤ q`, the pattern has probability
at least `1 / (e N)`. -/
lemma coin_pattern_ge {M : Type} [Fintype M] [DecidableEq M] (q : ℕ) (N : ℕ) [NeZero N]
    (hN : N = q + 1) (T : Finset M) (hT : T.card ≤ q) (m0 : M) (hm0 : m0 ∉ T) :
    Real.exp (-1) / N ≤
      prob (fun c : M → Fin N => (∀ m ∈ T, (c m).val ≠ 0) ∧ (c m0).val = 0) := by
  rw [coin_pattern_prob N T m0 hm0]
  have hNr : (N : ℝ) = (q : ℝ) + 1 := by rw [hN]; push_cast; ring
  have hNpos : (0 : ℝ) < N := by rw [hNr]; positivity
  have hle : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hNpos, hNr]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have h0 : (0 : ℝ) ≤ 1 - 1 / N := by linarith
  have h1 : (1 : ℝ) - 1 / N ≤ 1 := by have : (0 : ℝ) < 1 / N := by positivity
                                      linarith
  calc Real.exp (-1) / N = (1 / N) * Real.exp (-1) := by ring
    _ ≤ (1 / N) * (1 - 1 / N) ^ q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hNr]; exact exp_neg_one_le q
    _ ≤ (1 / N) * (1 - 1 / N) ^ T.card := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one h0 h1 hT

/-- an event ignoring the last coordinate. -/
lemma prob_drop_last {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty γ]
    (Q : α × β → Prop) :
    prob (fun p : α × β × γ => Q (p.1, p.2.1)) = prob Q := by
  rw [← prob_fst (β := γ) Q]
  exact (prob_equiv (Equiv.prodAssoc α β γ).symm (fun w : (α × β) × γ => Q w.1))

/-- resampling a function at one point. -/
lemma prob_update {Ω X Y : Type} [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype Y]
    [Nonempty Y] (z : Ω → X) (Q : Ω × (X → Y) → Prop) :
    prob (fun p : Ω × (X → Y) × Y => Q (p.1, Function.update p.2.1 (z p.1) p.2.2)) =
      prob Q := by
  let e : Ω × (X → Y) × Y ≃ Ω × (X → Y) × Y :=
    { toFun := fun p => (p.1, Function.update p.2.1 (z p.1) p.2.2, p.2.1 (z p.1))
      invFun := fun p => (p.1, Function.update p.2.1 (z p.1) p.2.2, p.2.1 (z p.1))
      left_inv := fun p => by
        rcases p with ⟨o, h, a⟩
        simp
      right_inv := fun p => by
        rcases p with ⟨o, h, a⟩
        simp }
  rw [← prob_drop_last (γ := Y) Q]
  exact prob_equiv e (fun p => Q (p.1, p.2.1))

/-- union bound over a guessed index. -/
lemma prob_guess_ge {Ω : Type*} [Fintype Ω] (q : ℕ) [NeZero q] (E : Ω → Prop)
    (F : Ω × Fin q → Prop) (h : ∀ w, E w → ∃ j, F (w, j)) :
    prob E ≤ q * prob F := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have key : (1 / (q : ℝ)) * prob E ≤ prob F := by
    apply prob_prod_ge F E _ (by positivity)
    intro w hw
    obtain ⟨j, hj⟩ := h w hw
    unfold prob
    rw [Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ hq.le
    have : 1 ≤ (Finset.univ.filter (fun b : Fin q => F (w, b))).card :=
      Finset.card_pos.2 ⟨j, by simp [hj]⟩
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_left key hq.le
  rwa [← mul_assoc, mul_one_div_cancel hq.ne', one_mul] at this

/-- partition by the value of a function. -/
lemma prob_partition {Ω Y : Type*} [Fintype Ω] [Fintype Y] [DecidableEq Y] (f : Ω → Y)
    (E : Ω → Prop) : prob E = ∑ y, prob (fun w => E w ∧ f w = y) := by
  classical
  simp only [prob_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  by_cases hE : E w
  · simp [hE]
  · simp [hE]

end CityPairing

-- ===== Grp =====
namespace CityPairing

variable {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
  [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]

omit [DecidableEq G] in
lemma BilinGroup.P_ne_zero (B : BilinGroup p G GT) : B.P ≠ 0 := by
  intro h; apply B.nondeg; simp [h]

omit [DecidableEq G] in
lemma BilinGroup.smul_bijective (B : BilinGroup p G GT) :
    Function.Bijective (fun a : ZMod p => a • B.P) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by rw [ZMod.card, B.card_eq]⟩
  intro a b hab
  have h : (a - b) • B.P = 0 := by rw [sub_smul]; exact sub_eq_zero.2 hab
  rcases smul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h B.P_ne_zero

omit [DecidableEq G] in
lemma BilinGroup.exists_smul (B : BilinGroup p G GT) (y : G) : ∃ c : ZMod p, c • B.P = y :=
  B.smul_bijective.2 y

omit [DecidableEq G] in
lemma BilinGroup.e_right_inj (B : BilinGroup p G GT) {y z : G} (h : B.e y B.P = B.e z B.P) :
    y = z := by
  obtain ⟨c, hc⟩ := B.exists_smul (y - z)
  have h2 : c • B.e B.P B.P = 0 := by
    rw [← LinearMap.map_smul₂, hc, map_sub, LinearMap.sub_apply, h, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · rw [h3, zero_smul] at hc; exact sub_eq_zero.1 hc.symm
  · exact absurd h3 B.nondeg

omit [DecidableEq G] in
lemma BilinGroup.e_symm_P (B : BilinGroup p G GT) (v : G) : B.e B.P v = B.e v B.P := by
  obtain ⟨c, rfl⟩ := B.exists_smul v
  simp

omit [DecidableEq G] in
lemma BilinGroup.smul_ePP_inj (B : BilinGroup p G GT) {a b : ZMod p}
    (h : a • B.e B.P B.P = b • B.e B.P B.P) : a = b := by
  have h2 : (a - b) • B.e B.P B.P = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd h3 B.nondeg

/-- the generator bijection as an equivalence. -/
noncomputable def BilinGroup.eP (B : BilinGroup p G GT) : ZMod p ≃ G :=
  Equiv.ofBijective _ B.smul_bijective

omit [DecidableEq G] in
@[simp] lemma BilinGroup.eP_apply (B : BilinGroup p G GT) (a : ZMod p) : B.eP a = a • B.P := rfl

omit [DecidableEq G] in
theorem bls_verify_iff' (B : BilinGroup p G GT) (x : ZMod p) (h σ : G) :
    blsVerify B (x • B.P) h σ ↔ σ = x • h := by
  unfold blsVerify
  constructor
  · intro hv
    apply B.e_right_inj
    rw [hv]; simp
  · rintro rfl; simp

omit [DecidableEq G] in
theorem bf_correct' {W : Type} [AddCommGroup W] (B : BilinGroup p G GT) (H2 : GT → W)
    (s r : ZMod p) (Q : G) (m : W) :
    bfDec B H2 (s • Q) (bfEnc B (s • B.P) Q H2 m r) = m := by
  simp [bfDec, bfEnc, smul_comm r s]

theorem rogue_key' {M : Type} [Fintype M] [DecidableEq M] (B : BilinGroup p G GT)
    (n qS : ℕ) (hn : 1 ≤ n) (m : M) :
    advAgg B false n qS (rogueForger B m) = 1 := by
  have : Nonempty M := ⟨m⟩
  apply prob_true
  rintro ⟨ω, x, H⟩
  simp [aggWins, rogueForger, OComp.run, blsO, aggVerify, hn]

lemma prob_const_inner {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (E : α × β → Prop)
    (t : ℝ) (h : ∀ a, prob (fun b => E (a, b)) = t) : prob E = t := by
  rw [prob_prod_eq_avg]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma prob_eq_point (x : ZMod p) : prob (fun c : ZMod p => x = c) = 1 / (p : ℝ) := by
  classical
  unfold prob
  rw [ZMod.card]
  congr 1
  norm_cast
  rw [Finset.card_eq_one]
  exact ⟨x, by ext v; simp [eq_comm]⟩

theorem ddh_pairing' [DecidableEq GT] (B : BilinGroup p G GT) :
    advDDH B (pairDDH B) = 1 - 1 / (p : ℝ) := by
  have h1 : prob (fun w : (pairDDH B).Ω × ZMod p × ZMod p =>
      (pairDDH B).run w.1 (w.2.1 • B.P, w.2.2 • B.P, (w.2.1 * w.2.2) • B.P) = true) = 1 := by
    apply prob_true
    rintro ⟨ω, a, b⟩
    simp [pairDDH, mul_smul, smul_comm a b]
  have h2 : prob (fun w : (pairDDH B).Ω × ZMod p × ZMod p × ZMod p =>
      (pairDDH B).run w.1 (w.2.1 • B.P, w.2.2.1 • B.P, w.2.2.2 • B.P) = true) = 1 / (p : ℝ) := by
    apply prob_const_inner
    intro ω
    apply prob_const_inner
    intro a
    apply prob_const_inner
    intro b
    rw [← prob_eq_point (a * b)]
    apply prob_congr
    intro c
    simp only [pairDDH, decide_eq_true_eq, map_smul, LinearMap.smul_apply]
    rw [smul_smul, mul_comm b a]
    constructor
    · intro h; exact B.smul_ePP_inj h
    · intro h; rw [h]
  unfold advDDH
  rw [h1, h2, abs_of_nonneg]
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
  linarith

theorem bdh_cdh' (B : BilinGroup p G GT) (A : Adv (G × G) G) :
    advCDH B A ≤ advBDH B (bdhOfCdh B A) := by
  let e : A.Ω × ZMod p × ZMod p × ZMod p ≃ (A.Ω × ZMod p × ZMod p) × ZMod p :=
    { toFun := fun w => ((w.1, w.2.1, w.2.2.1), w.2.2.2)
      invFun := fun w => (w.1.1, w.1.2.1, w.1.2.2, w.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : advCDH B A = prob (fun w : A.Ω × ZMod p × ZMod p × ZMod p =>
      A.run w.1 (w.2.1 • B.P, w.2.2.1 • B.P) = (w.2.1 * w.2.2.1) • B.P) := by
    unfold advCDH
    rw [← prob_fst (β := ZMod p)]
    exact (prob_equiv e _).symm
  rw [h1]
  apply prob_mono
  rintro ⟨ω, a, b, c⟩ h
  simp only [bdhOfCdh] at h ⊢
  rw [h]
  simp [smul_smul, mul_comm]

end CityPairing

-- ===== Bls =====
namespace CityPairing

variable {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
  [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
  {M : Type}

omit [Fintype G] [DecidableEq G] in
lemma blsO_mono (qS : ℕ) (x : ZMod p) (H : M → G) {α : Type}
    (comp : OComp (M ⊕ M) G α) (L : List M) :
    ∀ m ∈ L, m ∈ (comp.run (blsO qS x H) L).2 := by
  induction comp generalizing L with
  | ret a => intro m hm; exact hm
  | query qr cont ih =>
    intro m hm
    cases qr with
    | inl y => exact ih _ _ m hm
    | inr y =>
      simp only [OComp.run, blsO]
      split_ifs
      · exact ih _ _ m (List.mem_append_left _ hm)
      · exact ih _ _ m hm

omit [Fintype G] [DecidableEq G] in
lemma blsO_len (qS : ℕ) (x : ZMod p) (H : M → G) {α : Type}
    (comp : OComp (M ⊕ M) G α) (L : List M) (hL : L.length ≤ qS) :
    (comp.run (blsO qS x H) L).2.length ≤ qS := by
  induction comp generalizing L with
  | ret a => exact hL
  | query qr cont ih =>
    cases qr with
    | inl y => exact ih _ _ hL
    | inr y =>
      simp only [OComp.run, blsO]
      split_ifs with h
      · exact ih _ _ (by simp; omega)
      · exact ih _ _ hL

/-- The random oracle programmed by the Coron-style reductions. -/
def Hs (B : BilinGroup p G GT) {N : ℕ} (b : ZMod p) (c : M → Fin N) (r : M → ZMod p) : M → G :=
  fun m => if (c m).val = 0 then b • B.P + r m • B.P else r m • B.P

/-- `r ↦ Hs b c r` is a bijection. -/
noncomputable def HsEquiv (B : BilinGroup p G GT) {N : ℕ} (b : ZMod p) (c : M → Fin N) :
    (M → ZMod p) ≃ (M → G) :=
  Equiv.piCongrRight (fun m => (Equiv.addLeft (if (c m).val = 0 then b else 0)).trans B.eP)

omit [DecidableEq G] in
lemma HsEquiv_apply (B : BilinGroup p G GT) {N : ℕ} (b : ZMod p) (c : M → Fin N)
    (r : M → ZMod p) : HsEquiv B b c r = Hs B b c r := by
  funext m
  simp only [HsEquiv, Hs, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.trans_apply,
    Equiv.coe_addLeft, BilinGroup.eP_apply]
  split_ifs
  · rw [add_smul]
  · rw [zero_add]

omit [DecidableEq G] in
lemma bls_agree (B : BilinGroup p G GT) {N : ℕ} (qS : ℕ) (a b : ZMod p) (c : M → Fin N)
    (r : M → ZMod p) {α : Type} (comp : OComp (M ⊕ M) G α) (L : List M)
    (hgood : ∀ m ∈ (comp.run (blsO qS a (Hs B b c r)) L).2, (c m).val ≠ 0) :
    comp.run (blsSimO B qS (a • B.P) (b • B.P) c r) L =
      comp.run (blsO qS a (Hs B b c r)) L := by
  induction comp generalizing L with
  | ret a => rfl
  | query qr cont ih =>
    have hO : blsSimO B qS (a • B.P) (b • B.P) c r L qr = blsO qS a (Hs B b c r) L qr := by
      cases qr with
      | inl y => simp only [blsSimO, blsO, Hs]
      | inr y =>
        by_cases h : L.length < qS
        · have hy : (c y).val ≠ 0 := by
            apply hgood
            simp only [OComp.run, blsO, h, if_true]
            exact blsO_mono qS a _ _ _ y (by simp)
          simp only [blsSimO, blsO, Hs, h, if_true, hy, if_false]
          rw [smul_comm]
        · simp [blsSimO, blsO, h]
    show OComp.run _ (cont (blsSimO B qS (a • B.P) (b • B.P) c r L qr).1)
        (blsSimO B qS (a • B.P) (b • B.P) c r L qr).2 =
      OComp.run _ (cont (blsO qS a (Hs B b c r) L qr).1) (blsO qS a (Hs B b c r) L qr).2
    rw [hO]
    exact ih _ _ hgood

variable [Fintype M] [DecidableEq M]

/-- Generic Coron-partition bound for the BLS simulation. -/
lemma coron_generic {α : Type} (B : BilinGroup p G GT) (qS n N : ℕ) [NeZero N]
    (hN : N = qS + n + 1) (F : OAdv G (M ⊕ M) G α)
    (tgt : α → M) (ex : α → List M)
    (win : ZMod p → (M → G) → α → Prop)
    (red : G → (M → ZMod p) → α → G)
    (halg : ∀ (a b : ZMod p) (c : M → Fin N) (r : M → ZMod p) (o : α),
      win a (Hs B b c r) o → (c (tgt o)).val = 0 → (∀ m ∈ ex o, (c m).val ≠ 0) →
        red (a • B.P) r o = (a * b) • B.P) :
    prob (fun w : F.Ω × ZMod p × (M → G) =>
        win w.2.1 w.2.2 ((F.comp w.1 (w.2.1 • B.P)).run (blsO qS w.2.1 w.2.2) []).1 ∧
        tgt ((F.comp w.1 (w.2.1 • B.P)).run (blsO qS w.2.1 w.2.2) []).1 ∉
          ((F.comp w.1 (w.2.1 • B.P)).run (blsO qS w.2.1 w.2.2) []).2 ∧
        tgt ((F.comp w.1 (w.2.1 • B.P)).run (blsO qS w.2.1 w.2.2) []).1 ∉
          ex ((F.comp w.1 (w.2.1 • B.P)).run (blsO qS w.2.1 w.2.2) []).1 ∧
        (ex ((F.comp w.1 (w.2.1 • B.P)).run (blsO qS w.2.1 w.2.2) []).1).length ≤ n) ≤
      Real.exp 1 * N *
        prob (fun w : (F.Ω × (M → Fin N) × (M → ZMod p)) × ZMod p × ZMod p =>
          red (w.2.1 • B.P) w.1.2.2
            ((F.comp w.1.1 (w.2.1 • B.P)).run
              (blsSimO B qS (w.2.1 • B.P) (w.2.2 • B.P) w.1.2.1 w.1.2.2) []).1 =
            (w.2.1 * w.2.2) • B.P) := by
  classical
  let out : F.Ω × ZMod p × (M → G) → α × List M := fun w =>
    (F.comp w.1 (w.2.1 • B.P)).run (blsO qS w.2.1 w.2.2) []
  let W : F.Ω × ZMod p × (M → G) → Prop := fun w =>
    win w.2.1 w.2.2 (out w).1 ∧ tgt (out w).1 ∉ (out w).2 ∧ tgt (out w).1 ∉ ex (out w).1 ∧
      (ex (out w).1).length ≤ n
  let T : F.Ω × ZMod p × (M → G) → Finset M := fun w =>
    (out w).2.toFinset ∪ (ex (out w).1).toFinset
  let Ev : (F.Ω × ZMod p × (M → G)) × (M → Fin N) → Prop := fun w =>
    W w.1 ∧ (∀ m ∈ T w.1, (w.2 m).val ≠ 0) ∧ (w.2 (tgt (out w.1).1)).val = 0
  let S : (F.Ω × (M → Fin N) × (M → ZMod p)) × ZMod p × ZMod p → Prop := fun w =>
    red (w.2.1 • B.P) w.1.2.2
      ((F.comp w.1.1 (w.2.1 • B.P)).run
        (blsSimO B qS (w.2.1 • B.P) (w.2.2 • B.P) w.1.2.1 w.1.2.2) []).1 =
      (w.2.1 * w.2.2) • B.P
  change prob W ≤ Real.exp 1 * N * prob S
  -- Step A
  have hA : ∀ w : (F.Ω × (M → Fin N) × (M → ZMod p)) × ZMod p × ZMod p,
      Ev ((w.1.1, w.2.1, Hs B w.2.2 w.1.2.1 w.1.2.2), w.1.2.1) → S w := by
    rintro ⟨⟨ω, c, r⟩, a, b⟩ ⟨⟨hw, -, -, -⟩, hgood, hc0⟩
    simp only [S]
    have hag := bls_agree B qS a b c r (F.comp ω (a • B.P)) []
      (fun m hm => hgood m (by simp only [T, out, Finset.mem_union, List.mem_toFinset]; exact Or.inl hm))
    rw [hag]
    exact halg a b c r _ hw hc0
      (fun m hm => hgood m (by simp only [T, out, Finset.mem_union, List.mem_toFinset]; exact Or.inr hm))
  -- Step B
  let Φ : ((F.Ω × ZMod p × (M → G)) × (M → Fin N)) × ZMod p ≃
      (F.Ω × (M → Fin N) × (M → ZMod p)) × ZMod p × ZMod p :=
    { toFun := fun w => ((w.1.1.1, w.1.2, (HsEquiv B w.2 w.1.2).symm w.1.1.2.2), w.1.1.2.1, w.2)
      invFun := fun w => (((w.1.1, w.2.1, HsEquiv B w.2.2 w.1.2.1 w.1.2.2), w.1.2.1), w.2.2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  have hB : prob (fun w : (F.Ω × (M → Fin N) × (M → ZMod p)) × ZMod p × ZMod p =>
      Ev ((w.1.1, w.2.1, Hs B w.2.2 w.1.2.1 w.1.2.2), w.1.2.1)) = prob Ev := by
    rw [← prob_equiv Φ]
    rw [← prob_fst (β := ZMod p) Ev]
    apply prob_congr
    intro w
    simp only [Φ, Equiv.coe_fn_mk, ← HsEquiv_apply, Equiv.apply_symm_apply]
  -- Step C
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hC : Real.exp (-1) / N * prob W ≤ prob Ev := by
    apply prob_prod_ge Ev W _ (by positivity)
    intro w hw
    have hcard : (T w).card ≤ qS + n := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact (List.toFinset_card_le _).trans (blsO_len qS w.2.1 w.2.2 _ [] (by simp))
      · exact (List.toFinset_card_le _).trans hw.2.2.2
    have hm0 : tgt (out w).1 ∉ T w := by
      simp only [T, Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hw.2.1, hw.2.2.1⟩
    have := coin_pattern_ge (M := M) (qS + n) N hN (T w) hcard (tgt (out w).1) hm0
    refine this.trans (le_of_eq (prob_congr (fun c => ?_)))
    simp only [Ev, hw, true_and]
  have hS : Real.exp (-1) / N * prob W ≤ prob S := by
    calc Real.exp (-1) / N * prob W ≤ prob Ev := hC
      _ = _ := hB.symm
      _ ≤ prob S := prob_mono hA
  have h3 := mul_le_mul_of_nonneg_left hS (mul_nonneg (Real.exp_pos 1).le hNpos.le)
  have h4 : Real.exp 1 * N * (Real.exp (-1) / N * prob W) = prob W := by
    have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    linear_combination (prob W) * this
  rw [h4] at h3
  exact h3

theorem bls_euf_cma' (B : BilinGroup p G GT) (qS : ℕ) (F : OAdv G (M ⊕ M) G (M × G)) :
    advBLS B qS F ≤ Real.exp 1 * (qS + 1) * advCDH B (blsRed B (qS + 1) qS F) := by
  have key := coron_generic B qS 0 (qS + 1) rfl F (tgt := Prod.fst) (ex := fun _ => [])
    (win := fun a H o => blsVerify B (a • B.P) (H o.1) o.2)
    (red := fun X r o => o.2 - r o.1 • X)
    (by
      intro a b c r o hw hc _
      rw [bls_verify_iff'] at hw
      rw [hw]
      simp only [Hs, hc, if_true]
      rw [smul_add, smul_smul, smul_comm a (r o.1), mul_smul]
      abel)
  have hl : advBLS B qS F ≤ _ := prob_mono (E := blsWins B qS F) (fun w hw => ?_) |>.trans key
  · refine hl.trans (le_of_eq ?_)
    push_cast
    rfl
  · exact ⟨hw.1, hw.2, by simp, by simp⟩

omit [DecidableEq G] [Fintype M] [DecidableEq M] in
lemma agg_sum (B : BilinGroup p G GT) {N : ℕ} (b : ZMod p) (c : M → Fin N) (r : M → ZMod p)
    (l : List (G × M)) (h : ∀ m ∈ l.map Prod.snd, (c m).val ≠ 0) :
    (l.map (fun vm => B.e (Hs B b c r vm.2) vm.1)).sum =
      B.e (l.map (fun vm => r vm.2 • vm.1)).sum B.P := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (c x.2).val ≠ 0 := h x.2 (by simp)
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [ih (fun m hm => h m (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hm))]
    congr 1
    simp only [Hs, hx, if_false, map_smul, LinearMap.smul_apply, B.e_symm_P]

theorem bgls_agg' (B : BilinGroup p G GT) (n qS : ℕ) (F : OAdv G (M ⊕ M) G (AggOut G M)) :
    advAgg B true n qS F ≤
      Real.exp 1 * (qS + n + 1) * advCDH B (aggRed B (qS + n + 1) qS F) := by
  have key := coron_generic B qS n (qS + n + 1) rfl F (tgt := fun o => o.1)
    (ex := fun o => o.2.1.map Prod.snd)
    (win := fun a H o => aggVerify B H (a • B.P) o.1 o.2.1 o.2.2)
    (red := fun X r o => o.2.2 - r o.1 • X - (o.2.1.map (fun vm => r vm.2 • vm.1)).sum)
    (by
      intro a b c r o hw hc hex
      unfold aggVerify at hw
      rw [agg_sum B b c r o.2.1 hex] at hw
      have h2 : B.e o.2.2 B.P =
          B.e (a • Hs B b c r o.1 + (o.2.1.map (fun vm => r vm.2 • vm.1)).sum) B.P := by
        rw [hw]; simp
      have h3 := B.e_right_inj h2
      rw [h3]
      simp only [Hs, hc, if_true]
      rw [smul_add, smul_smul, smul_comm a (r o.1), mul_smul]
      abel)
  have hl : advAgg B true n qS F ≤ _ :=
    prob_mono (E := aggWins B true n qS F) (fun w hw => ?_) |>.trans key
  · refine hl.trans (le_of_eq ?_)
    push_cast
    rfl
  · obtain ⟨h1, h2, h3, h4⟩ := hw
    have h5 := List.nodup_cons.1 (h4 rfl)
    exact ⟨h1, h2, h5.1, by simpa using h3⟩

end CityPairing

-- ===== Pub =====
namespace CityPairing

variable {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
  [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
  {W : Type} [AddCommGroup W]

lemma prob_assoc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (E : (α × β) × γ → Prop) :
    prob (fun w : α × β × γ => E ((w.1, w.2.1), w.2.2)) = prob E :=
  prob_equiv (Equiv.prodAssoc α β γ).symm E

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun w => E w ∨ F w) ≤ prob E + prob F := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro w _
  by_cases hE : E w <;> by_cases hF : F w <;> simp [hE, hF]

/-- sandwich: two events that agree outside a bad event. -/
lemma prob_sandwich {Ω : Type*} [Fintype Ω] (E I Bd : Ω → Prop)
    (h : ∀ w, ¬ Bd w → (E w ↔ I w)) :
    prob (fun w => I w ∧ ¬ Bd w) ≤ prob E ∧
      prob E ≤ prob (fun w => I w ∧ ¬ Bd w) + prob Bd := by
  classical
  constructor
  · exact prob_mono (fun w hw => (h w hw.2).2 hw.1)
  · refine (prob_mono (F := fun w => (I w ∧ ¬ Bd w) ∨ Bd w) (fun w hw => ?_)).trans
      (prob_or_le _ _)
    by_cases hb : Bd w
    · exact Or.inr hb
    · exact Or.inl ⟨(h w hb).1 hw, hb⟩

/-- logging oracle with a challenge pad function `f`. -/
def uO (qH : ℕ) (U : G) (h : GT → W) (f : W × W → W) :
    Bool × List GT → PubQ GT W → (G × W) × (Bool × List GT)
  | (false, L), .inl mm => ((U, f mm), (true, L))
  | (true, L), .inl _ => ((0, 0), (true, L))
  | (s, L), .inr x => if L.length < qH then ((0, h x), (s, L ++ [x])) else ((0, 0), (s, L))

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma pubSimO_eq (qH : ℕ) (Z : G) (V : W) (h : GT → W) :
    pubSimO qH Z V h = uO qH Z h (fun _ => V) := by
  funext s q
  rcases s with ⟨_ | _, L⟩ <;> rcases q with mm | x <;> rfl

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma uO_after {α : Type} (qH : ℕ) (U : G) (h : GT → W) (f f' : W × W → W)
    (c : OComp (PubQ GT W) (G × W) α) (L : List GT) :
    c.run (uO qH U h f) (true, L) = c.run (uO qH U h f') (true, L) := by
  induction c generalizing L with
  | ret a => rfl
  | query q k ih =>
    rcases q with mm | x
    · exact ih _ _
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _
      · exact ih _ _

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma uO_chal [Fintype W] {α : Type} (qH : ℕ) (U : G) (h : GT → W) (m : W × W → W)
    (P : α × (Bool × List GT) → Prop)
    (c : OComp (PubQ GT W) (G × W) α) (L : List GT) :
    prob (fun ρ : W => P (c.run (uO qH U h (fun mm => m mm + ρ)) (false, L))) =
      prob (fun V : W => P (c.run (uO qH U h (fun _ => V)) (false, L))) := by
  induction c generalizing L with
  | ret a => rfl
  | query q k ih =>
    rcases q with mm | x
    · simp only [OComp.run, uO]
      simp_rw [uO_after qH U h _ (fun _ => (0 : W))]
      exact prob_equiv (Equiv.addLeft (m mm))
        (fun V : W => P ((k (U, V)).run (uO qH U h (fun _ => (0 : W))) (true, L)))
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _
      · exact ih _ _

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma uO_mono {α : Type} (qH : ℕ) (U : G) (h : GT → W) (f : W × W → W)
    (c : OComp (PubQ GT W) (G × W) α) (s : Bool) (L : List GT) (z : GT) (hz : z ∈ L) :
    z ∈ (c.run (uO qH U h f) (s, L)).2.2 := by
  induction c generalizing s L with
  | ret a => exact hz
  | query q k ih =>
    rcases s with _ | _ <;> rcases q with mm | x
    · exact ih _ _ _ hz
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _ _ (List.mem_append_left _ hz)
      · exact ih _ _ _ hz
    · exact ih _ _ _ hz
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _ _ (List.mem_append_left _ hz)
      · exact ih _ _ _ hz

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [Module (ZMod p) GT] in
lemma uO_len {α : Type} (qH : ℕ) (U : G) (h : GT → W) (f : W × W → W)
    (c : OComp (PubQ GT W) (G × W) α) (s : Bool) (L : List GT) (h1 : L.length ≤ qH) :
    (c.run (uO qH U h f) (s, L)).2.2.length ≤ qH := by
  induction c generalizing s L with
  | ret a => exact h1
  | query q k ih =>
    rcases s with _ | _ <;> rcases q with mm | x
    · exact ih _ _ _ h1
    · simp only [OComp.run, uO]
      split_ifs with hv
      · exact ih _ _ _ (by simp; omega)
      · exact ih _ _ _ h1
    · exact ih _ _ _ h1
    · simp only [OComp.run, uO]
      split_ifs with hv
      · exact ih _ _ _ (by simp; omega)
      · exact ih _ _ _ h1

/-- identical until the ideal run queries `D = r • e(Q, Ppub)`. -/
lemma pub_couple [DecidableEq GT] {α : Type} (B : BilinGroup p G GT) (qH : ℕ) (Ppub Q : G)
    (h : GT → W) (r : ZMod p) (b : Bool) (ρ : W) (c : OComp (PubQ GT W) (G × W) α)
    (s : Bool) (L : List GT) :
    (c.run (pubO B qH Ppub Q (Function.update h (r • B.e Q Ppub) ρ) r b) (s, L)).1 =
        (c.run (uO qH (r • B.P) h (fun mm => (if b then mm.2 else mm.1) + ρ)) (s, L)).1 ∨
      r • B.e Q Ppub ∈
        (c.run (uO qH (r • B.P) h (fun mm => (if b then mm.2 else mm.1) + ρ)) (s, L)).2.2 := by
  induction c generalizing s L with
  | ret a => exact Or.inl rfl
  | query q k ih =>
    rcases q with mm | x
    · rcases s with _ | _
      · simp only [OComp.run, pubO, uO, bfEnc, Function.update_self]
        exact ih _ _ _
      · exact ih _ _ _
    · simp only [OComp.run, pubO, uO]
      by_cases hv : L.length < qH
      · simp only [hv, if_true]
        by_cases hX : x = r • B.e Q Ppub
        · subst hX
          exact Or.inr (uO_mono qH _ h _ _ _ _ _
            (List.mem_append_right _ (List.mem_singleton_self _)))
        · rw [Function.update_of_ne hX]
          exact ih _ _ _
      · simp only [hv, if_false]
        exact ih _ _ _

section Main

variable [Fintype GT] [DecidableEq GT] [Fintype W] [DecidableEq W]

abbrev PPre (G : Type) (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) :=
  A.Ω × ZMod p × G × ZMod p

/-- ideal run: hash answers by `h`, challenge pad `m_b + ρ`. -/
def iRun (B : BilinGroup p G GT) (qH : ℕ) (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) (b : Bool)
    (a : PPre (p := p) G A × (GT → W)) (ρ : W) : Bool × (Bool × List GT) :=
  (A.comp a.1.1 (a.1.2.1 • B.P, a.1.2.2.1)).run
    (uO qH (a.1.2.2.2 • B.P) a.2 (fun mm => (if b then mm.2 else mm.1) + ρ)) (false, [])

/-- the reduction's run. -/
def sRun (B : BilinGroup p G GT) (qH : ℕ) (A : OAdv (G × G) (PubQ GT W) (G × W) Bool)
    (a : PPre (p := p) G A × (GT → W)) (V : W) : Bool × (Bool × List GT) :=
  (A.comp a.1.1 (a.1.2.1 • B.P, a.1.2.2.1)).run
    (uO qH (a.1.2.2.2 • B.P) a.2 (fun _ => V)) (false, [])

lemma pub_ideal_sim (B : BilinGroup p G GT) (qH : ℕ)
    (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) (b : Bool)
    (P : PPre (p := p) G A × (GT → W) → Bool × (Bool × List GT) → Prop) :
    prob (fun w : PPre (p := p) G A × (GT → W) × W =>
        P (w.1, w.2.1) (iRun B qH A b (w.1, w.2.1) w.2.2)) =
      prob (fun w : PPre (p := p) G A × (GT → W) × W =>
        P (w.1, w.2.1) (sRun B qH A (w.1, w.2.1) w.2.2)) := by
  have h1 := prob_assoc (fun w : (PPre (p := p) G A × (GT → W)) × W =>
    P w.1 (iRun B qH A b w.1 w.2))
  have h2 := prob_assoc (fun w : (PPre (p := p) G A × (GT → W)) × W =>
    P w.1 (sRun B qH A w.1 w.2))
  refine h1.trans (Eq.trans ?_ h2.symm)
  apply prob_prod_congr
  intro a
  exact uO_chal qH (a.1.2.2.2 • B.P) a.2 (fun mm => if b then mm.2 else mm.1) (P a)
    (A.comp a.1.1 (a.1.2.1 • B.P, a.1.2.2.1)) []

theorem bf_pub_cpa' (B : BilinGroup p G GT) (qH : ℕ) [NeZero qH]
    (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) :
    advPub B qH A ≤ qH * advBDH B (pubRed qH A) := by
  let D : PPre (p := p) G A → GT := fun a => a.2.2.2 • B.e a.2.2.1 (a.2.1 • B.P)
  let Bs : ℝ := prob (fun w : PPre (p := p) G A × (GT → W) × W =>
    D w.1 ∈ (sRun B qH A (w.1, w.2.1) w.2.2).2.2)
  let J : ℝ := prob (fun w : PPre (p := p) G A × (GT → W) × W =>
    (sRun B qH A (w.1, w.2.1) w.2.2).1 = true ∧ ¬ D w.1 ∈ (sRun B qH A (w.1, w.2.1) w.2.2).2.2)
  -- each real game is sandwiched
  have hsand : ∀ b, J ≤ prob (fun w => pubOut B qH A b w = true) ∧
      prob (fun w => pubOut B qH A b w = true) ≤ J + Bs := by
    intro b
    let Q : PPre (p := p) G A × (GT → W) → Prop := fun q =>
      ((A.comp q.1.1 (q.1.2.1 • B.P, q.1.2.2.1)).run
        (pubO B qH (q.1.2.1 • B.P) q.1.2.2.1 q.2 q.1.2.2.2 b) (false, [])).1 = true
    let e : A.Ω × ZMod p × G × ZMod p × (GT → W) ≃ PPre (p := p) G A × (GT → W) :=
      { toFun := fun w => ((w.1, w.2.1, w.2.2.1, w.2.2.2.1), w.2.2.2.2)
        invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hreal : prob (fun w => pubOut B qH A b w = true) =
        prob (fun w : PPre (p := p) G A × (GT → W) × W =>
          Q (w.1, Function.update w.2.1 (D w.1) w.2.2)) :=
      (prob_equiv e Q).trans (prob_update D Q).symm
    rw [hreal]
    have hs := prob_sandwich
      (fun w : PPre (p := p) G A × (GT → W) × W => Q (w.1, Function.update w.2.1 (D w.1) w.2.2))
      (fun w => (iRun B qH A b (w.1, w.2.1) w.2.2).1 = true)
      (fun w => D w.1 ∈ (iRun B qH A b (w.1, w.2.1) w.2.2).2.2)
      (by
        intro w hw
        rcases pub_couple B qH (w.1.2.1 • B.P) w.1.2.2.1 w.2.1 w.1.2.2.2 b w.2.2
          (A.comp w.1.1 (w.1.2.1 • B.P, w.1.2.2.1)) false [] with h | h
        · simp only [Q, iRun, D]
          rw [h]
        · exact absurd h hw)
    have hJ := pub_ideal_sim B qH A b (fun a r => r.1 = true ∧ ¬ D a.1 ∈ r.2.2)
    have hBs := pub_ideal_sim B qH A b (fun a r => D a.1 ∈ r.2.2)
    rw [hJ, hBs] at hs
    exact hs
  -- guessing the query
  have hguess : Bs ≤ qH * advBDH B (pubRed qH A) := by
    let F : (PPre (p := p) G A × (GT → W) × W) × Fin qH → Prop := fun w =>
      ((sRun B qH A (w.1.1, w.1.2.1) w.1.2.2).2.2[w.2.val]?).getD 0 = D w.1.1
    have h1 : Bs ≤ qH * prob F := by
      apply prob_guess_ge qH _ F
      intro w hw
      have hlen := uO_len qH (w.1.2.2.2 • B.P) w.2.1 (fun _ => w.2.2)
        (A.comp w.1.1 (w.1.2.1 • B.P, w.1.2.2.1)) false [] (by simp)
      obtain ⟨n, hn, hZ⟩ := List.getElem_of_mem hw
      refine ⟨⟨n, lt_of_lt_of_le hn hlen⟩, ?_⟩
      simp only [F]
      rw [List.getElem?_eq_getElem hn, hZ]
      rfl
    let e : (PPre (p := p) G A × (GT → W) × W) × Fin qH ≃
        (pubRed qH A).Ω × ZMod p × ZMod p × ZMod p :=
      { toFun := fun w => ((w.1.1.1, w.1.2.1, w.1.2.2, w.2), w.1.1.2.1, B.eP.symm w.1.1.2.2.1,
          w.1.1.2.2.2)
        invFun := fun q => (((q.1.1, q.2.1, B.eP q.2.2.1, q.2.2.2), q.1.2.1, q.1.2.2.1), q.1.2.2.2)
        left_inv := fun w => by
          rcases w with ⟨⟨⟨ω, s, Q, r⟩, h, V⟩, j⟩
          simp only [Equiv.apply_symm_apply]
        right_inv := fun q => by
          rcases q with ⟨⟨ω, h, V, j⟩, a, b, c⟩
          simp only [Equiv.symm_apply_apply] }
    have h2 : prob F = advBDH B (pubRed qH A) := by
      unfold advBDH
      rw [← prob_equiv e]
      apply prob_congr
      rintro ⟨⟨⟨ω, s, Q, r⟩, h, V⟩, j⟩
      have hQ : (B.eP.symm Q) • B.P = Q := B.eP.apply_symm_apply Q
      have hD : r • B.e Q (s • B.P) = (s * B.eP.symm Q * r) • B.e B.P B.P := by
        conv_lhs => rw [← hQ]
        simp only [map_smul, LinearMap.smul_apply, smul_smul]
        congr 1; ring
      change F (((ω, s, Q, r), h, V), j) ↔
        (((A.comp ω (s • B.P, (B.eP.symm Q) • B.P)).run (pubSimO qH (r • B.P) V h)
          (false, [])).2.2[j.val]?).getD 0 = (s * B.eP.symm Q * r) • B.e B.P B.P
      rw [hQ, pubSimO_eq, ← hD]
      rfl
    rw [h2] at h1
    exact h1
  unfold advPub
  have h0 := hsand false
  have h1 := hsand true
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

end Main

end CityPairing

-- ===== Ibe1 =====
namespace CityPairing

variable {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
  [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
  {W : Type} [AddCommGroup W] {ID : Type} [DecidableEq ID]

/-- generic IND-ID-CPA style oracle: `H₁` answers `a1`, extraction answers `ax`, `H₂`
answers `h`, challenge answers `fc`; bookkeeping of `ibeO`. -/
def gO (qE qH : ℕ) (a1 ax : ID → G) (h : GT → W) (fc : ID → W → W → G × W) :
    IBESt ID GT → IBEQ ID GT W → (G × W) × IBESt ID GT
  | st, .h1 id => ((a1 id, 0), st)
  | st, .h2 x =>
    if st.log.length < qH then ((0, h x), { st with log := st.log ++ [x] }) else ((0, 0), st)
  | st, .ext id =>
    if st.ext.length < qE ∧ st.ch ≠ some id then
      ((ax id, 0), { st with ext := st.ext ++ [id] })
    else ((0, 0), st)
  | st, .chal id m0 m1 =>
    if st.ch = none ∧ id ∉ st.ext then (fc id m0 m1, { st with ch := some id })
    else ((0, 0), st)

omit [DecidableEq G] in
lemma ibeO_eq (B : BilinGroup p G GT) (qE qH : ℕ) (s : ZMod p) (H1 : ID → G) (H2 : GT → W)
    (r : ZMod p) (b : Bool) :
    ibeO B qE qH s H1 H2 r b = gO qE qH H1 (fun id => s • H1 id) H2
      (fun id m0 m1 => bfEnc B (s • B.P) (H1 id) H2 (if b then m1 else m0) r) := by
  funext st q
  cases q <;> rfl

omit [DecidableEq G] in
lemma ibeSimO_eq (B : BilinGroup p G GT) {N : ℕ} (qE qH : ℕ) (X Y Z : G) (c : ID → Fin N)
    (ρ : ID → ZMod p) (h : GT → W) (V : W) :
    ibeSimO B qE qH X Y Z c ρ h V =
      gO qE qH (fun id => if (c id).val = 0 then Y + ρ id • B.P else ρ id • B.P)
        (fun id => if (c id).val = 0 then 0 else ρ id • X) h (fun _ _ _ => (Z, V)) := by
  funext st q
  cases q <;> rfl

section gen

omit [Fact p.Prime] [Module (ZMod p) G] [Fintype G] [DecidableEq G] [AddCommGroup GT]
  [Module (ZMod p) GT]

variable (qE qH : ℕ) (a1 ax : ID → G) (h : GT → W) (fc : ID → W → W → G × W)

/-- invariants preserved by every oracle step are preserved by runs. -/
lemma gO_run_inv {α : Type} (Inv : IBESt ID GT → Prop)
    (hstep : ∀ st q, Inv st → Inv (gO qE qH a1 ax h fc st q).2)
    (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT) (hst : Inv st) :
    Inv (c.run (gO qE qH a1 ax h fc) st).2 := by
  induction c generalizing st with
  | ret a => exact hst
  | query q k ih => exact ih _ _ (hstep st q hst)

lemma gO_log_mono {α : Type} (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT) (z : GT)
    (hz : z ∈ st.log) : z ∈ (c.run (gO qE qH a1 ax h fc) st).2.log := by
  refine gO_run_inv qE qH a1 ax h fc (fun st => z ∈ st.log) ?_ c st hz
  intro st q hq
  cases q <;> simp only [gO] <;> (try split_ifs) <;> first | exact hq | simp [hq]

lemma gO_ext_mono {α : Type} (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT) (z : ID)
    (hz : z ∈ st.ext) : z ∈ (c.run (gO qE qH a1 ax h fc) st).2.ext := by
  refine gO_run_inv qE qH a1 ax h fc (fun st => z ∈ st.ext) ?_ c st hz
  intro st q hq
  cases q <;> simp only [gO] <;> (try split_ifs) <;> first | exact hq | simp [hq]

lemma gO_log_len {α : Type} (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT)
    (hz : st.log.length ≤ qH) : (c.run (gO qE qH a1 ax h fc) st).2.log.length ≤ qH := by
  refine gO_run_inv qE qH a1 ax h fc (fun st => st.log.length ≤ qH) ?_ c st hz
  intro st q hq
  cases q <;> simp only [gO] <;> (try split_ifs) <;> first | exact hq | (simp; omega)

lemma gO_ext_len {α : Type} (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT)
    (hz : st.ext.length ≤ qE) : (c.run (gO qE qH a1 ax h fc) st).2.ext.length ≤ qE := by
  refine gO_run_inv qE qH a1 ax h fc (fun st => st.ext.length ≤ qE) ?_ c st hz
  intro st q hq
  cases q <;> simp only [gO] <;> (try split_ifs) <;> first | exact hq | (simp; omega)

lemma gO_ch_some {α : Type} (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT) (j : ID)
    (hz : st.ch = some j) : (c.run (gO qE qH a1 ax h fc) st).2.ch = some j := by
  refine gO_run_inv qE qH a1 ax h fc (fun st => st.ch = some j) ?_ c st hz
  intro st q hq
  cases q <;> simp only [gO] <;> (try split_ifs) <;> first | exact hq | simp_all

lemma gO_ch_inv {α : Type} (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT)
    (hz : ∀ j, st.ch = some j → j ∉ st.ext) :
    ∀ j, (c.run (gO qE qH a1 ax h fc) st).2.ch = some j →
      j ∉ (c.run (gO qE qH a1 ax h fc) st).2.ext := by
  refine gO_run_inv qE qH a1 ax h fc (fun st => ∀ j, st.ch = some j → j ∉ st.ext) ?_ c st hz
  intro st q hq
  cases q with
  | h1 id => exact hq
  | h2 x => simp only [gO]; split_ifs <;> exact hq
  | ext id =>
    simp only [gO]
    split_ifs with h1
    · intro j hj
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hq j hj, fun hji => h1.2 (hji ▸ hj)⟩
    · exact hq
  | chal id m0 m1 =>
    simp only [gO]
    split_ifs with h1
    · intro j hj
      simp only [Option.some.injEq] at hj
      exact hj ▸ h1.2
    · exact hq

/-- after the challenge, the challenge-answer function is irrelevant. -/
lemma gO_after {α : Type} (fc' : ID → W → W → G × W)
    (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT) (j : ID) (hj : st.ch = some j) :
    c.run (gO qE qH a1 ax h fc) st = c.run (gO qE qH a1 ax h fc') st := by
  induction c generalizing st with
  | ret a => rfl
  | query q k ih =>
    cases q with
    | h1 id => exact ih _ _ hj
    | h2 x =>
      simp only [OComp.run, gO]
      split_ifs
      · exact ih _ _ hj
      · exact ih _ _ hj
    | ext id =>
      simp only [OComp.run, gO]
      split_ifs
      · exact ih _ _ hj
      · exact ih _ _ hj
    | chal id m0 m1 =>
      have hno : ¬ (st.ch = none ∧ id ∉ st.ext) := by simp [hj]
      simp only [OComp.run, gO, if_neg hno]
      exact ih _ _ hj

/-- extraction answers only matter on extracted identities. -/
lemma gO_agree {α : Type} (ax' : ID → G)
    (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT)
    (hgood : ∀ id ∈ (c.run (gO qE qH a1 ax h fc) st).2.ext, ax' id = ax id) :
    c.run (gO qE qH a1 ax' h fc) st = c.run (gO qE qH a1 ax h fc) st := by
  induction c generalizing st with
  | ret a => rfl
  | query q k ih =>
    cases q with
    | h1 id => exact ih _ _ hgood
    | h2 x =>
      simp only [OComp.run, gO] at hgood ⊢
      split_ifs at hgood ⊢
      · exact ih _ _ hgood
      · exact ih _ _ hgood
    | ext id =>
      simp only [OComp.run, gO] at hgood ⊢
      split_ifs at hgood ⊢ with h1
      · have : ax' id = ax id :=
          hgood id (gO_ext_mono qE qH a1 ax h fc _ _ id (by simp))
        rw [this]
        exact ih _ _ hgood
      · exact ih _ _ hgood
    | chal id m0 m1 =>
      simp only [OComp.run, gO] at hgood ⊢
      split_ifs at hgood ⊢
      · exact ih _ _ hgood
      · exact ih _ _ hgood

/-- identical until a bad point is logged, or a challenge outside `i` is accepted. -/
lemma gO_couple {α : Type} (h' : GT → W) (fc' : ID → W → W → G × W) (bad : GT → Prop)
    (i : Option ID) (hh : ∀ x, ¬ bad x → h x = h' x)
    (hf : ∀ id m0 m1, some id = i → fc id m0 m1 = fc' id m0 m1)
    (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT) :
    c.run (gO qE qH a1 ax h fc) st = c.run (gO qE qH a1 ax h' fc') st ∨
      (∃ x, bad x ∧ x ∈ (c.run (gO qE qH a1 ax h fc) st).2.log ∧
        x ∈ (c.run (gO qE qH a1 ax h' fc') st).2.log) ∨
      (∃ j, some j ≠ i ∧ (c.run (gO qE qH a1 ax h fc) st).2.ch = some j ∧
        (c.run (gO qE qH a1 ax h' fc') st).2.ch = some j) := by
  induction c generalizing st with
  | ret a => exact Or.inl rfl
  | query q k ih =>
    cases q with
    | h1 id => exact ih _ _
    | h2 x =>
      by_cases hlen : st.log.length < qH
      · simp only [OComp.run, gO, if_pos hlen]
        by_cases hb : bad x
        · exact Or.inr (Or.inl ⟨x, hb, gO_log_mono _ _ _ _ _ _ _ _ _ (by simp),
            gO_log_mono _ _ _ _ _ _ _ _ _ (by simp)⟩)
        · rw [hh x hb]
          exact ih _ _
      · simp only [OComp.run, gO, if_neg hlen]
        exact ih _ _
    | ext id =>
      simp only [OComp.run, gO]
      split_ifs
      · exact ih _ _
      · exact ih _ _
    | chal id m0 m1 =>
      by_cases hc : st.ch = none ∧ id ∉ st.ext
      · simp only [OComp.run, gO, if_pos hc]
        by_cases hi : some id = i
        · rw [hf id m0 m1 hi]
          exact ih _ _
        · exact Or.inr (Or.inr ⟨id, hi, gO_ch_some _ _ _ _ _ _ _ _ _ rfl,
            gO_ch_some _ _ _ _ _ _ _ _ _ rfl⟩)
      · simp only [OComp.run, gO, if_neg hc]
        exact ih _ _

/-- a uniform pad hides the challenge message. -/
lemma gO_chal_swap [Fintype W] {α : Type} (U : G) (m : ID → W → W → W)
    (P : α × IBESt ID GT → Prop)
    (c : OComp (IBEQ ID GT W) (G × W) α) (st : IBESt ID GT) :
    prob (fun ρ : W => P (c.run (gO qE qH a1 ax h (fun id m0 m1 => (U, m id m0 m1 + ρ))) st)) =
      prob (fun V : W => P (c.run (gO qE qH a1 ax h (fun _ _ _ => (U, V))) st)) := by
  induction c generalizing st with
  | ret a => rfl
  | query q k ih =>
    cases q with
    | h1 id => exact ih _ _
    | h2 x =>
      simp only [OComp.run, gO]
      split_ifs
      · exact ih _ _
      · exact ih _ _
    | ext id =>
      simp only [OComp.run, gO]
      split_ifs
      · exact ih _ _
      · exact ih _ _
    | chal id m0 m1 =>
      by_cases hc : st.ch = none ∧ id ∉ st.ext
      · simp only [OComp.run, gO, if_pos hc]
        have key : ∀ (y : G × W) (f : ID → W → W → G × W),
            (k y).run (gO qE qH a1 ax h f) { st with ch := some id } =
              (k y).run (gO qE qH a1 ax h (fun _ _ _ => (U, 0))) { st with ch := some id } :=
          fun y f => gO_after qE qH a1 ax h f _ (k y) _ id rfl
        calc prob (fun ρ : W => P ((k (U, m id m0 m1 + ρ)).run
                (gO qE qH a1 ax h (fun id m0 m1 => (U, m id m0 m1 + ρ)))
                { st with ch := some id }))
            = prob (fun ρ : W => P ((k (U, m id m0 m1 + ρ)).run
                (gO qE qH a1 ax h (fun _ _ _ => (U, 0))) { st with ch := some id })) :=
              prob_congr (fun ρ => by rw [key])
          _ = prob (fun V : W => P ((k (U, V)).run
                (gO qE qH a1 ax h (fun _ _ _ => (U, 0))) { st with ch := some id })) :=
              prob_equiv (Equiv.addLeft (m id m0 m1))
                (fun V : W => P ((k (U, V)).run
                  (gO qE qH a1 ax h (fun _ _ _ => (U, 0))) { st with ch := some id }))
          _ = _ := prob_congr (fun V => by rw [key (U, V) (fun _ _ _ => (U, V))])
      · simp only [OComp.run, gO, if_neg hc]
        exact ih _ _

end gen

end CityPairing

-- ===== Ibe2 =====
namespace CityPairing

variable {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
  [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
  [Fintype GT] [DecidableEq GT] {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
  {ID : Type} [Fintype ID] [DecidableEq ID]

/-- coins fixed before the random oracle `H₂`: `(ω, s, r, H₁)`. -/
abbrev IPre (p : ℕ) (Ω G ID : Type) := Ω × ZMod p × ZMod p × (ID → G)

/-- the pairing value masking a challenge to identity `i`. -/
def Dpt {Ω : Type} (B : BilinGroup p G GT) (a : IPre p Ω G ID) (i : ID) : GT :=
  a.2.2.1 • B.e (a.2.2.2 i) (a.2.1 • B.P)

/-- run with real `H₁` and extraction, hash `h`, challenge answers `fc`. -/
def gRun (B : BilinGroup p G GT) (qE qH : ℕ) (A : OAdv G (IBEQ ID GT W) (G × W) Bool)
    (fc : ID → W → W → G × W) (a : IPre p A.Ω G ID) (h : GT → W) : Bool × IBESt ID GT :=
  (A.comp a.1 (a.2.1 • B.P)).run
    (gO qE qH a.2.2.2 (fun id => a.2.1 • a.2.2.2 id) h fc) ⟨[], none, []⟩

/-- the real game. -/
def ibeR (B : BilinGroup p G GT) (qE qH : ℕ) (A : OAdv G (IBEQ ID GT W) (G × W) Bool) (b : Bool)
    (a : IPre p A.Ω G ID) (H2 : GT → W) : Bool × IBESt ID GT :=
  gRun B qE qH A
    (fun id m0 m1 => bfEnc B (a.2.1 • B.P) (a.2.2.2 id) H2 (if b then m1 else m0) a.2.2.1) a H2

/-- challenge pad `m_b + ρ`. -/
def ibeI (B : BilinGroup p G GT) (qE qH : ℕ) (A : OAdv G (IBEQ ID GT W) (G × W) Bool) (b : Bool)
    (a : IPre p A.Ω G ID) (h : GT → W) (ρ : W) : Bool × IBESt ID GT :=
  gRun B qE qH A (fun _ m0 m1 => (a.2.2.1 • B.P, (if b then m1 else m0) + ρ)) a h

/-- uniform challenge pad `V`. -/
def ibeS (B : BilinGroup p G GT) (qE qH : ℕ) (A : OAdv G (IBEQ ID GT W) (G × W) Bool)
    (a : IPre p A.Ω G ID) (h : GT → W) (V : W) : Bool × IBESt ID GT :=
  gRun B qE qH A (fun _ _ _ => (a.2.2.1 • B.P, V)) a h

/-- the masking value of the challenge (if any) was not logged. -/
def good {Ω : Type} (B : BilinGroup p G GT) (a : IPre p Ω G ID) (res : Bool × IBESt ID GT) :
    Prop :=
  ∀ i, res.2.ch = some i → Dpt B a i ∉ res.2.log

lemma key_some (B : BilinGroup p G GT) (qE qH : ℕ) (A : OAdv G (IBEQ ID GT W) (G × W) Bool)
    (b : Bool) (i : ID) (Q : IPre p A.Ω G ID → Bool × IBESt ID GT → Prop)
    (hQ : ∀ a res, Q a res → res.2.ch = some i ∧ Dpt B a i ∉ res.2.log) :
    prob (fun w : IPre p A.Ω G ID × (GT → W) => Q w.1 (ibeR B qE qH A b w.1 w.2)) =
      prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
        Q w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2)) := by
  have h1 := prob_update (fun a : IPre p A.Ω G ID => Dpt B a i)
    (fun w : IPre p A.Ω G ID × (GT → W) => Q w.1 (ibeR B qE qH A b w.1 w.2))
  rw [← h1]
  have h2 : prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
        Q w.1 (ibeR B qE qH A b w.1 (Function.update w.2.1 (Dpt B w.1 i) w.2.2))) =
      prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
        Q w.1 (ibeI B qE qH A b w.1 w.2.1 w.2.2)) := by
    apply prob_congr
    intro w
    rcases gO_couple qE qH w.1.2.2.2 (fun id => w.1.2.1 • w.1.2.2.2 id)
      (Function.update w.2.1 (Dpt B w.1 i) w.2.2)
      (fun id m0 m1 => bfEnc B (w.1.2.1 • B.P) (w.1.2.2.2 id)
        (Function.update w.2.1 (Dpt B w.1 i) w.2.2) (if b then m1 else m0) w.1.2.2.1)
      w.2.1 (fun _ m0 m1 => (w.1.2.2.1 • B.P, (if b then m1 else m0) + w.2.2))
      (fun x => x = Dpt B w.1 i) (some i)
      (fun x hx => Function.update_of_ne hx _ _)
      (fun id m0 m1 hid => by
        have : id = i := Option.some.inj hid
        subst this
        simp only [bfEnc]
        congr 2
        exact Function.update_self _ _ _)
      (A.comp w.1.1 (w.1.2.1 • B.P)) ⟨[], none, []⟩ with he | ⟨x, hx, hxR, hxI⟩ | ⟨j, hj, hR, hI⟩
    · simp only [ibeR, ibeI, gRun]
      rw [he]
    · subst hx
      constructor
      · intro hq; exact absurd hxR (hQ _ _ hq).2
      · intro hq; exact absurd hxI (hQ _ _ hq).2
    · constructor
      · intro hq; exact absurd (hR.symm.trans (hQ _ _ hq).1) hj
      · intro hq; exact absurd (hI.symm.trans (hQ _ _ hq).1) hj
  have h3 : prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
        Q w.1 (ibeI B qE qH A b w.1 w.2.1 w.2.2)) =
      prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
        Q w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2)) := by
    have e1 := prob_assoc (fun w : (IPre p A.Ω G ID × (GT → W)) × W =>
      Q w.1.1 (ibeI B qE qH A b w.1.1 w.1.2 w.2))
    have e2 := prob_assoc (fun w : (IPre p A.Ω G ID × (GT → W)) × W =>
      Q w.1.1 (ibeS B qE qH A w.1.1 w.1.2 w.2))
    refine e1.trans (Eq.trans ?_ e2.symm)
    apply prob_prod_congr
    intro a
    exact gO_chal_swap qE qH a.1.2.2.2 (fun id => a.1.2.1 • a.1.2.2.2 id) a.2 (a.1.2.2.1 • B.P)
      (fun _ m0 m1 => if b then m1 else m0) (fun res => Q a.1 res)
      (A.comp a.1.1 (a.1.2.1 • B.P)) ⟨[], none, []⟩
  exact h2.trans h3

lemma key_none (B : BilinGroup p G GT) (qE qH : ℕ) (A : OAdv G (IBEQ ID GT W) (G × W) Bool)
    (b : Bool) (Q : IPre p A.Ω G ID → Bool × IBESt ID GT → Prop)
    (hQ : ∀ a res, Q a res → res.2.ch = none) :
    prob (fun w : IPre p A.Ω G ID × (GT → W) => Q w.1 (ibeR B qE qH A b w.1 w.2)) =
      prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
        Q w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2)) := by
  rw [← prob_drop_last (γ := W)
    (fun w : IPre p A.Ω G ID × (GT → W) => Q w.1 (ibeR B qE qH A b w.1 w.2))]
  apply prob_congr
  intro w
  rcases gO_couple qE qH w.1.2.2.2 (fun id => w.1.2.1 • w.1.2.2.2 id) w.2.1
    (fun id m0 m1 => bfEnc B (w.1.2.1 • B.P) (w.1.2.2.2 id) w.2.1 (if b then m1 else m0)
      w.1.2.2.1)
    w.2.1 (fun _ _ _ => (w.1.2.2.1 • B.P, w.2.2)) (fun _ => False) none
    (fun x _ => rfl) (fun id m0 m1 hid => by cases hid)
    (A.comp w.1.1 (w.1.2.1 • B.P)) ⟨[], none, []⟩ with he | ⟨x, hx, -⟩ | ⟨j, -, hR, hI⟩
  · simp only [ibeR, ibeS, gRun]
    rw [he]
  · exact hx.elim
  · constructor
    · intro hq
      have := hR.symm.trans (hQ _ _ hq)
      cases this
    · intro hq
      have := hI.symm.trans (hQ _ _ hq)
      cases this

lemma key_good (B : BilinGroup p G GT) (qE qH : ℕ) (A : OAdv G (IBEQ ID GT W) (G × W) Bool)
    (b : Bool) (T : Bool → Prop) :
    prob (fun w : IPre p A.Ω G ID × (GT → W) =>
        T (ibeR B qE qH A b w.1 w.2).1 ∧ good B w.1 (ibeR B qE qH A b w.1 w.2)) =
      prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
        T (ibeS B qE qH A w.1 w.2.1 w.2.2).1 ∧ good B w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2)) := by
  classical
  rw [prob_partition (fun w : IPre p A.Ω G ID × (GT → W) => (ibeR B qE qH A b w.1 w.2).2.ch),
    prob_partition (fun w : IPre p A.Ω G ID × (GT → W) × W =>
      (ibeS B qE qH A w.1 w.2.1 w.2.2).2.ch)]
  apply Finset.sum_congr rfl
  intro o _
  cases o with
  | none =>
    exact key_none B qE qH A b (fun a res => (T res.1 ∧ good B a res) ∧ res.2.ch = none)
      (fun a res h => h.2)
  | some i =>
    exact key_some B qE qH A b i (fun a res => (T res.1 ∧ good B a res) ∧ res.2.ch = some i)
      (fun a res h => ⟨h.2, h.1.2 i h.2⟩)

/-- game hop: the advantage is at most the probability that the uniform-pad game logs the
masking value of its challenge. -/
lemma ibe_hop (B : BilinGroup p G GT) (qE qH : ℕ) (A : OAdv G (IBEQ ID GT W) (G × W) Bool) :
    advIBE B qE qH A ≤ prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
      ¬ good B w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2)) := by
  classical
  let J : ℝ := prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
    (ibeS B qE qH A w.1 w.2.1 w.2.2).1 = true ∧ good B w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2))
  let Gd : ℝ := prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
    good B w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2))
  have hsand : ∀ b, J ≤ prob (fun w => ibeOut B qE qH A b w = true) ∧
      prob (fun w => ibeOut B qE qH A b w = true) ≤ J + (1 - Gd) := by
    intro b
    let e : A.Ω × ZMod p × ZMod p × (ID → G) × (GT → W) ≃ IPre p A.Ω G ID × (GT → W) :=
      { toFun := fun w => ((w.1, w.2.1, w.2.2.1, w.2.2.2.1), w.2.2.2.2)
        invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hreal : prob (fun w => ibeOut B qE qH A b w = true) =
        prob (fun w : IPre p A.Ω G ID × (GT → W) => (ibeR B qE qH A b w.1 w.2).1 = true) := by
      rw [← prob_equiv e]
      apply prob_congr
      intro w
      unfold ibeOut
      rw [ibeO_eq]
      rfl
    rw [hreal]
    have hk : prob (fun w : IPre p A.Ω G ID × (GT → W) =>
        (ibeR B qE qH A b w.1 w.2).1 = true ∧ good B w.1 (ibeR B qE qH A b w.1 w.2)) = J :=
      key_good B qE qH A b (fun x => x = true)
    have hg : prob (fun w : IPre p A.Ω G ID × (GT → W) =>
        good B w.1 (ibeR B qE qH A b w.1 w.2)) = Gd := by
      have := key_good B qE qH A b (fun _ => True)
      simp only [true_and] at this
      exact this
    constructor
    · rw [← hk]
      exact prob_mono (fun w hw => hw.1)
    · have h1 : prob (fun w : IPre p A.Ω G ID × (GT → W) =>
          (ibeR B qE qH A b w.1 w.2).1 = true) ≤
          prob (fun w : IPre p A.Ω G ID × (GT → W) =>
            (ibeR B qE qH A b w.1 w.2).1 = true ∧ good B w.1 (ibeR B qE qH A b w.1 w.2)) +
          prob (fun w : IPre p A.Ω G ID × (GT → W) =>
            ¬ good B w.1 (ibeR B qE qH A b w.1 w.2)) := by
        refine (prob_mono (fun w hw => ?_)).trans (prob_or_le _ _)
        by_cases hgd : good B w.1 (ibeR B qE qH A b w.1 w.2)
        · exact Or.inl ⟨hw, hgd⟩
        · exact Or.inr hgd
      rw [hk, prob_compl, hg] at h1
      exact h1
  have h0 := hsand false
  have h1 := hsand true
  rw [prob_compl]
  unfold advIBE
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

end CityPairing

-- ===== Ibe3 =====
namespace CityPairing

variable {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
  [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
  [Fintype GT] [DecidableEq GT] {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
  {ID : Type} [Fintype ID] [DecidableEq ID]

lemma ibeRed_run (B : BilinGroup p G GT) (N : ℕ) [NeZero N] (qE qH : ℕ) [NeZero qH]
    (A : OAdv G (IBEQ ID GT W) (G × W) Bool) (ω : A.Ω) (c : ID → Fin N) (ρ : ID → ZMod p)
    (h : GT → W) (V : W) (j : Fin qH) (X Y Z : G) (res : Bool × IBESt ID GT)
    (hres : (A.comp ω X).run (ibeSimO B qE qH X Y Z c ρ h V) ⟨[], none, []⟩ = res) (i : ID)
    (hch : res.2.ch = some i) :
    (ibeRed B N qE qH A).run (ω, c, ρ, h, V, j) (X, Y, Z) =
      (res.2.log[j.val]?).getD 0 - ρ i • B.e X Z := by
  subst hres
  simp only [ibeRed, hch]

/-- the uniform-pad game logs its masking value with probability at most
`e (qE + 1) qH · advBDH`. -/
lemma ibe_bad (B : BilinGroup p G GT) (qE qH : ℕ) [NeZero qH]
    (A : OAdv G (IBEQ ID GT W) (G × W) Bool) :
    prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
        ¬ good B w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2)) ≤
      Real.exp 1 * ((qE : ℝ) + 1) * qH * advBDH B (ibeRed B (qE + 1) qE qH A) := by
  classical
  let F1 : (IPre p A.Ω G ID × (GT → W) × W) × Fin qH → Prop := fun w =>
    ∃ i, (ibeS B qE qH A w.1.1 w.1.2.1 w.1.2.2).2.ch = some i ∧
      ((ibeS B qE qH A w.1.1 w.1.2.1 w.1.2.2).2.log[w.2.val]?).getD 0 = Dpt B w.1.1 i
  have hg : prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
      ¬ good B w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2)) ≤ qH * prob F1 := by
    apply prob_guess_ge qH _ F1
    intro w hw
    unfold good at hw
    push_neg at hw
    obtain ⟨i, hch, hlog⟩ := hw
    have hlen : (ibeS B qE qH A w.1 w.2.1 w.2.2).2.log.length ≤ qH :=
      gO_log_len qE qH _ _ _ _ _ _ (by simp)
    obtain ⟨n, hn, hZ⟩ := List.getElem_of_mem hlog
    refine ⟨⟨n, lt_of_lt_of_le hn hlen⟩, i, hch, ?_⟩
    rw [List.getElem?_eq_getElem hn, hZ]
    rfl
  let Ev : ((IPre p A.Ω G ID × (GT → W) × W) × Fin qH) × (ID → Fin (qE + 1)) → Prop := fun w =>
    ∃ i, (ibeS B qE qH A w.1.1.1 w.1.1.2.1 w.1.1.2.2).2.ch = some i ∧
      ((ibeS B qE qH A w.1.1.1 w.1.1.2.1 w.1.1.2.2).2.log[w.1.2.val]?).getD 0 =
        Dpt B w.1.1.1 i ∧
      (∀ id ∈ (ibeS B qE qH A w.1.1.1 w.1.1.2.1 w.1.1.2.2).2.ext, (w.2 id).val ≠ 0) ∧
      (w.2 i).val = 0
  have hNpos : (0 : ℝ) < ((qE + 1 : ℕ) : ℝ) := by positivity
  have hC : Real.exp (-1) / ((qE + 1 : ℕ) : ℝ) * prob F1 ≤ prob Ev := by
    apply prob_prod_ge Ev F1 _ (by positivity)
    rintro w ⟨i, hch, hlog⟩
    have hi : i ∉ (ibeS B qE qH A w.1.1 w.1.2.1 w.1.2.2).2.ext :=
      gO_ch_inv qE qH _ _ _ _ _ _ (by simp) i hch
    have hcard : (ibeS B qE qH A w.1.1 w.1.2.1 w.1.2.2).2.ext.toFinset.card ≤ qE :=
      (List.toFinset_card_le _).trans (gO_ext_len qE qH _ _ _ _ _ _ (by simp))
    have := coin_pattern_ge (M := ID) qE (qE + 1) rfl _ hcard i (by simpa using hi)
    refine this.trans (prob_mono (fun c hc => ?_))
    exact ⟨i, hch, hlog, fun id hid => hc.1 id (List.mem_toFinset.2 hid), hc.2⟩
  -- change of variables
  let Φ : (((IPre p A.Ω G ID × (GT → W) × W) × Fin qH) × (ID → Fin (qE + 1))) × ZMod p ≃
      (ibeRed B (qE + 1) qE qH A).Ω × ZMod p × ZMod p × ZMod p :=
    { toFun := fun w => ((w.1.1.1.1.1, w.1.2, (HsEquiv B w.2 w.1.2).symm w.1.1.1.1.2.2.2,
          w.1.1.1.2.1, w.1.1.1.2.2, w.1.1.2), w.1.1.1.1.2.1, w.2, w.1.1.1.1.2.2.1)
      invFun := fun q => (((((q.1.1, q.2.1, q.2.2.2, HsEquiv B q.2.2.1 q.1.2.1 q.1.2.2.1),
          q.1.2.2.2.1, q.1.2.2.2.2.1), q.1.2.2.2.2.2), q.1.2.1), q.2.2.1)
      left_inv := fun w => by
        rcases w with ⟨⟨⟨⟨⟨ω, s, r, H1⟩, h, V⟩, j⟩, c⟩, b⟩
        simp only [Equiv.apply_symm_apply]
      right_inv := fun q => by
        rcases q with ⟨⟨ω, c, ρ, h, V, j⟩, a, b, z⟩
        simp only [Equiv.symm_apply_apply] }
  have hB : prob (fun q : (ibeRed B (qE + 1) qE qH A).Ω × ZMod p × ZMod p × ZMod p =>
      Ev ((((q.1.1, q.2.1, q.2.2.2, Hs B q.2.2.1 q.1.2.1 q.1.2.2.1),
          q.1.2.2.2.1, q.1.2.2.2.2.1), q.1.2.2.2.2.2), q.1.2.1)) = prob Ev := by
    rw [← prob_equiv Φ]
    rw [← prob_fst (β := ZMod p) Ev]
    apply prob_congr
    intro w
    simp only [Φ, Equiv.coe_fn_mk, ← HsEquiv_apply, Equiv.apply_symm_apply]
  -- on the event, the reduction succeeds
  have hA : ∀ q : (ibeRed B (qE + 1) qE qH A).Ω × ZMod p × ZMod p × ZMod p,
      Ev ((((q.1.1, q.2.1, q.2.2.2, Hs B q.2.2.1 q.1.2.1 q.1.2.2.1),
          q.1.2.2.2.1, q.1.2.2.2.2.1), q.1.2.2.2.2.2), q.1.2.1) →
      (ibeRed B (qE + 1) qE qH A).run q.1 (q.2.1 • B.P, q.2.2.1 • B.P, q.2.2.2 • B.P) =
        (q.2.1 * q.2.2.1 * q.2.2.2) • B.e B.P B.P := by
    rintro ⟨⟨ω, c, ρ, h, V, j⟩, a, b, z⟩ hq
    have hEv : Ev ((((ω, a, z, Hs B b c ρ), h, V), j), c) := hq
    obtain ⟨i, hch, hlog, hgood, hc0⟩ := hEv
    dsimp only at hch hlog hgood hc0
    have hrun : (A.comp ω (a • B.P)).run
        (ibeSimO B qE qH (a • B.P) (b • B.P) (z • B.P) c ρ h V) ⟨[], none, []⟩ =
        ibeS B qE qH A (ω, a, z, Hs B b c ρ) h V := by
      rw [ibeSimO_eq]
      exact gO_agree qE qH (Hs B b c ρ) (fun id => a • Hs B b c ρ id) h
        (fun _ _ _ => (z • B.P, V)) (fun id => if (c id).val = 0 then 0 else ρ id • (a • B.P))
        (A.comp ω (a • B.P)) ⟨[], none, []⟩
        (fun id hid => by
          have := hgood id hid
          simp only [Hs, this, if_false]
          rw [smul_comm])
    rw [ibeRed_run B (qE + 1) qE qH A ω c ρ h V j _ _ _ _ hrun i hch, hlog]
    simp only [Dpt, Hs, hc0, if_true, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_add, smul_smul]
    module
  have hS : Real.exp (-1) / ((qE + 1 : ℕ) : ℝ) * prob F1 ≤
      advBDH B (ibeRed B (qE + 1) qE qH A) := by
    calc Real.exp (-1) / ((qE + 1 : ℕ) : ℝ) * prob F1 ≤ prob Ev := hC
      _ = _ := hB.symm
      _ ≤ advBDH B (ibeRed B (qE + 1) qE qH A) := prob_mono hA
  have h3 := mul_le_mul_of_nonneg_left hS (mul_nonneg (Real.exp_pos 1).le hNpos.le)
  have h4 : Real.exp 1 * ((qE + 1 : ℕ) : ℝ) * (Real.exp (-1) / ((qE + 1 : ℕ) : ℝ) * prob F1) =
      prob F1 := by
    have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    linear_combination (prob F1) * this
  rw [h4] at h3
  have hq : (0 : ℝ) ≤ qH := Nat.cast_nonneg _
  calc prob (fun w : IPre p A.Ω G ID × (GT → W) × W =>
        ¬ good B w.1 (ibeS B qE qH A w.1 w.2.1 w.2.2)) ≤ qH * prob F1 := hg
    _ ≤ qH * (Real.exp 1 * ((qE + 1 : ℕ) : ℝ) * advBDH B (ibeRed B (qE + 1) qE qH A)) :=
        mul_le_mul_of_nonneg_left h3 hq
    _ = _ := by push_cast; ring

theorem bf_basic_cpa' (B : BilinGroup p G GT) (qE qH : ℕ) [NeZero qH]
    (A : OAdv G (IBEQ ID GT W) (G × W) Bool) :
    advIBE B qE qH A ≤
      Real.exp 1 * (qE + 1) * qH * advBDH B (ibeRed B (qE + 1) qE qH A) :=
  (ibe_hop B qE qH A).trans (ibe_bad B qE qH A)

end CityPairing

open CityPairing in
/-- Solution for `CityPairing.bf_basic_cpa`. -/
theorem solution {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    [Fintype GT] [DecidableEq GT] {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
    {ID : Type} [Fintype ID] [DecidableEq ID] (B : BilinGroup p G GT) (qE qH : ℕ) [NeZero qH]
    (A : OAdv G (IBEQ ID GT W) (G × W) Bool) :
    advIBE B qE qH A ≤
      Real.exp 1 * (qE + 1) * qH * advBDH B (ibeRed B (qE + 1) qE qH A) :=
  CityPairing.bf_basic_cpa' B qE qH A
