-- Prove2me | solution 1 for QRandSelfRed.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:49:29.473317+00:00
-- url     : https://prove2.me/submissions/c151d207-6c5c-4c14-9ff7-aab86d82f2d4

import Definitions.hex_c8.hex_0c.Def_QRandSelfRed_Classical

open QRandSelfRed
open Matrix

namespace A8L34

variable {𝔽 : Type} {n : ℕ} {Ans : Type}

lemma bind_ret {α : Type} (p : CProg 𝔽 n Ans α) : p.bind CProg.ret = p := by
  induction p with
  | ret a => rfl
  | sample k ih => simp only [CProg.bind]; congr 1; funext c; exact ih c
  | callO z k ih => simp only [CProg.bind]; congr 1; funext c; exact ih c
  | callV z y k ih => simp only [CProg.bind]; congr 1; funext c; exact ih c
  | entry i j k ih => simp only [CProg.bind]; congr 1; funext c; exact ih c
  | tick c k ih => simp only [CProg.bind]; congr 1

lemma bind_assoc {α β γ : Type} (p : CProg 𝔽 n Ans α) (f : α → CProg 𝔽 n Ans β)
    (g : β → CProg 𝔽 n Ans γ) : (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  induction p with
  | ret a => rfl
  | sample k ih => simp only [CProg.bind]; congr 1; funext c; exact ih c
  | callO z k ih => simp only [CProg.bind]; congr 1; funext c; exact ih c
  | callV z y k ih => simp only [CProg.bind]; congr 1; funext c; exact ih c
  | entry i j k ih => simp only [CProg.bind]; congr 1; funext c; exact ih c
  | tick c k ih => simp only [CProg.bind]; congr 1

variable [Fintype 𝔽]

lemma callAll_bind {β : Type} (O : (Fin n → 𝔽) → Ans) (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool)
    (M : Matrix (Fin n) (Fin n) 𝔽) (P : β → Prop) (wO wV wE wT : ℕ) (zs : List (Fin n → 𝔽))
    (k : List Ans → CProg 𝔽 n Ans β) :
    ((callAll zs).bind k).prob O Vf M P = (k (zs.map O)).prob O Vf M P ∧
      ((callAll zs).bind k).cost O Vf M wO wV wE wT =
        wO * zs.length + (k (zs.map O)).cost O Vf M wO wV wE wT := by
  induction zs generalizing k with
  | nil => simp [callAll, CProg.bind]
  | cons z zs ih =>
    simp only [callAll, CProg.bind, CProg.prob, CProg.cost]
    rw [bind_assoc]
    simp only [CProg.bind]
    obtain ⟨h1, h2⟩ := ih (fun ys => k (O z :: ys))
    refine ⟨?_, ?_⟩
    · rw [h1]
      rfl
    · rw [h2]
      simp only [List.map_cons, List.length_cons]
      ring

variable [Field 𝔽] [DecidableEq 𝔽]

/-- The candidate computed by the procedure for the pair `p`. -/
def candOf (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ}
    (Ω : Table 𝔽 n G.length t R) (v : Fin n → 𝔽) (p : (Fin G.length → 𝔽) × Fin R) :
    Fin n → 𝔽 :=
  (((queryPoints G Ω v p.1 p.2).map O).take t).sum -
    (((queryPoints G Ω v p.1 p.2).map O).drop t).sum + hAlpha G p.1

lemma queryPoints_length (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ} (ht : 1 ≤ t)
    (Ω : Table 𝔽 n G.length t R) (v : Fin n → 𝔽) (α : Fin G.length → 𝔽) (r : Fin R) :
    (queryPoints G Ω v α r).length = 2 * t := by
  simp only [queryPoints, List.length_append, List.length_ofFn, List.length_singleton]
  omega

lemma candOf_eq (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽)))
    {t R : ℕ} (Ω : Table 𝔽 n G.length t R) (v : Fin n → 𝔽) (p : (Fin G.length → 𝔽) × Fin R) :
    candOf O G Ω v p = candidate O G Ω v p.1 p.2 := by
  simp only [candOf, candidate, brSample, queryPoints, tabLast, List.map_append, List.map_ofFn]
  have h1 : (List.ofFn (O ∘ Ω.a p.1 p.2)).length = t := List.length_ofFn
  rw [List.take_append_of_le_length (by rw [h1]), List.take_of_length_le (by rw [h1]),
    List.drop_append_of_le_length (by rw [h1]), List.drop_of_length_le (by rw [h1]),
    List.nil_append, List.sum_append, List.sum_ofFn, List.sum_ofFn]
  simp

lemma genListAux_bind {β : Type} (O : (Fin n → 𝔽) → (Fin n → 𝔽))
    (Vf : (Fin n → 𝔽) → (Fin n → 𝔽) → Bool) (M : Matrix (Fin n) (Fin n) 𝔽) (P : β → Prop)
    (wO wV wE wT : ℕ) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ} (ht : 1 ≤ t)
    (Ω : Table 𝔽 n G.length t R) (v : Fin n → 𝔽) (ps : List ((Fin G.length → 𝔽) × Fin R))
    (k : List (Fin n → 𝔽) → CProg 𝔽 n (Fin n → 𝔽) β) :
    ((genListAux G Ω v ps).bind k).prob O Vf M P = (k (ps.map (candOf O G Ω v))).prob O Vf M P ∧
      ((genListAux G Ω v ps).bind k).cost O Vf M wO wV wE wT =
        ps.length * (wT * ((2 * t + 2 * G.length + 2) * n) + wO * (2 * t) + wT * (2 * t * n)) +
          (k (ps.map (candOf O G Ω v))).cost O Vf M wO wV wE wT := by
  induction ps generalizing k with
  | nil => simp [genListAux, CProg.bind]
  | cons p ps ih =>
    simp only [genListAux, CProg.bind, CProg.prob, CProg.cost]
    rw [bind_assoc]
    obtain ⟨c1, c2⟩ := callAll_bind O Vf M P wO wV wE wT (queryPoints G Ω v p.1 p.2)
      (fun ys => (CProg.tick (2 * t * n) ((genListAux G Ω v ps).bind fun rest =>
        CProg.ret (((ys.take t).sum - (ys.drop t).sum + hAlpha G p.1) :: rest))).bind k)
    rw [c1, c2]
    simp only [CProg.bind, CProg.prob, CProg.cost]
    rw [bind_assoc]
    simp only [CProg.bind]
    obtain ⟨i1, i2⟩ := ih (fun rest => k
      (((((queryPoints G Ω v p.1 p.2).map O).take t).sum -
        (((queryPoints G Ω v p.1 p.2).map O).drop t).sum + hAlpha G p.1) :: rest))
    refine ⟨?_, ?_⟩
    · rw [i1]
      rfl
    · rw [i2, queryPoints_length G ht]
      simp only [List.map_cons, List.length_cons]
      have : (k (((((queryPoints G Ω v p.1 p.2).map O).take t).sum -
          (((queryPoints G Ω v p.1 p.2).map O).drop t).sum + hAlpha G p.1) ::
            ps.map (candOf O G Ω v))).cost O Vf M wO wV wE wT =
          (k (candOf O G Ω v p :: ps.map (candOf O G Ω v))).cost O Vf M wO wV wE wT := rfl
      rw [this]
      ring

lemma pairList_length (d R : ℕ) :
    (pairList (𝔽 := 𝔽) d R).length = Fintype.card 𝔽 ^ d * R := by
  simp [pairList, Finset.length_toList, Fintype.card_prod, Fintype.card_fun]

end A8L34

open A8L34 in
/-- **Lemma 3.4** (arXiv:2609.39823v1, Lemma 3.4, p. 14). "Let `K = q^d R`. Given `G`, `Ω`,
and `v`, the list `ℒ_{G,Ω}(v)` can be generated explicitly in time `Õ(KT)`. It uses
`2tK = Õ(K)` queries to `U_𝒪` and no queries to `U_M`."
`genListProg G Ω v` is the generation procedure of the proof (p. 14), in the unit-cost
field-operation model with cost `T` per oracle call. With one universal `C`: for every field,
`n`, `t ≥ 1`, `R`, list `G` (`d = |G|`), table `Ω` for `G`, vector `v`, oracle `𝒪`, matrix
`M` and `T ≥ n`: the procedure outputs `ℒ_{G,Ω}(v)` with probability one, makes exactly `2tK`
oracle calls and no entry query on every run, and runs in time
`≤ C · t · K · T · (log₂(2 + n + q + K))^C` (the `Õ` hides `t = O(log(1/ε))` and
`polylog(n, q, K)`). -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n t R : ℕ}, 1 ≤ t →
        ∀ (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (Ω : Table 𝔽 n G.length t R)
          (v : Fin n → 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (M : Matrix (Fin n) (Fin n) 𝔽)
          (T : ℕ), n ≤ T →
          (genListProg G Ω v).prob O (fun _ _ => true) M (· = candList O G Ω v) = 1 ∧
          (genListProg G Ω v).cost O (fun _ _ => true) M 1 0 0 0 =
            2 * t * (Fintype.card 𝔽 ^ G.length * R) ∧
          (genListProg G Ω v).cost O (fun _ _ => true) M 0 0 1 0 = 0 ∧
          ((genListProg G Ω v).cost O (fun _ _ => true) M T 0 1 1 : ℝ) ≤
            C * t * ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ) * T *
              polylog C ((n : ℝ) + Fintype.card 𝔽 + ((Fintype.card 𝔽 ^ G.length * R : ℕ) : ℝ))
          := by
  refine ⟨10, by norm_num, ?_⟩
  intro 𝔽 _ _ _ n t R ht G Ω v O M T hT
  have hprog : genListProg G Ω v = (genListAux G Ω v (pairList G.length R)).bind CProg.ret :=
    (bind_ret _).symm
  have hlist : (pairList G.length R).map (candOf O G Ω v) = candList O G Ω v := by
    unfold candList
    apply List.map_congr_left
    intro p _
    exact candOf_eq O G Ω v p
  have hK := pairList_length (𝔽 := 𝔽) G.length R
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hprog, (genListAux_bind O _ M _ 0 0 0 0 G ht Ω v _ CProg.ret).1]
    simp [CProg.prob, hlist]
  · rw [hprog, (genListAux_bind O _ M (fun _ => True) 1 0 0 0 G ht Ω v _ CProg.ret).2, hK]
    simp [CProg.cost]
    ring
  · rw [hprog, (genListAux_bind O _ M (fun _ => True) 0 0 1 0 G ht Ω v _ CProg.ret).2]
    simp [CProg.cost]
  · rw [hprog, (genListAux_bind O _ M (fun _ => True) T 0 1 1 G ht Ω v _ CProg.ret).2, hK]
    simp only [CProg.cost, add_zero, one_mul]
    set K : ℕ := Fintype.card 𝔽 ^ G.length * R with hKdef
    set d : ℕ := G.length with hd
    set X : ℝ := (n : ℝ) + Fintype.card 𝔽 + (K : ℝ) with hX
    set Lg : ℝ := Real.logb 2 (2 + X) with hLg
    have hX0 : 0 ≤ X := by positivity
    have hLg1 : 1 ≤ Lg := by
      rw [hLg, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      simp only [Real.rpow_one]
      linarith
    have hpoly : Lg ≤ polylog 10 X := by
      unfold polylog
      rw [← hLg]
      calc Lg = Lg ^ (1 : ℝ) := (Real.rpow_one Lg).symm
        _ ≤ Lg ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLg1 (by norm_num)
    -- the main estimate, per pair
    by_cases hK0 : K = 0
    · rw [hK0]
      simp
    · have hR : 1 ≤ R := by
        rcases Nat.eq_zero_or_pos R with h | h
        · exact absurd (by rw [hKdef, h, mul_zero]) hK0
        · exact h
      have hq : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
      have hdK : (2 : ℝ) ^ d ≤ K := by
        have h1 : 2 ^ d ≤ Fintype.card 𝔽 ^ d := Nat.pow_le_pow_left hq d
        have h2 : Fintype.card 𝔽 ^ d ≤ K := by
          rw [hKdef]
          exact Nat.le_mul_of_pos_right _ hR
        exact_mod_cast h1.trans h2
      have hdL : (d : ℝ) ≤ Lg := by
        rw [hLg, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
        rw [Real.rpow_natCast]
        linarith
      have hnT : (n : ℝ) ≤ T := by exact_mod_cast hT
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hK1 : (0 : ℝ) ≤ K := by positivity
      have hT0 : (0 : ℝ) ≤ T := by positivity
      push_cast
      -- per-pair cost: (2t + 2d + 2) n + 2 t T + 2 t n ≤ 10 t T Lg
      have hper : (2 * (t : ℝ) + 2 * d + 2) * n + T * (2 * t) + 2 * t * n ≤ 10 * t * T * Lg := by
        have e1 : (2 * (t : ℝ) + 2 * d + 2) * n + T * (2 * t) + 2 * t * n ≤
            (6 * (t : ℝ) + 2 * d + 2) * T := by nlinarith
        have e2 : (6 * (t : ℝ) + 2 * d + 2) ≤ 10 * t * Lg := by nlinarith
        nlinarith
      calc (K : ℝ) * ((2 * t + 2 * d + 2) * n + T * (2 * t) + 2 * t * n)
          ≤ K * (10 * t * T * Lg) := mul_le_mul_of_nonneg_left hper hK1
        _ ≤ K * (10 * t * T * polylog 10 X) := by
            apply mul_le_mul_of_nonneg_left _ hK1
            apply mul_le_mul_of_nonneg_left hpoly
            positivity
        _ = 10 * t * K * T * polylog 10 X := by ring
