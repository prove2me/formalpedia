-- Prove2me | solution 2 for CommThresholdPR.StrongConverse.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:39:57.187953+00:00
-- url     : https://prove2.me/submissions/ce93d47f-67ff-4594-9425-a95900f97e56

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto
import Theorems.hex_6b.hex_16.Thm_CommThresholdPR_StrongConverse_lemma_C_1

-- ===== inlined module L61aux =====

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

section L61aux
variable {Ω : Type} [Fintype Ω]

theorem l61_map_toReal {C : Type} [Fintype C] (p : PMF Ω) (f : Ω → C) (c : C) :
    ((p.map f) c).toReal = prob p (fun ω => f ω = c) := by
  classical
  rw [map_apply_toReal, prob_def]

theorem l61_sum_map {C : Type} [Fintype C] (p : PMF Ω) (f : Ω → C) (F : C → ℝ) :
    ∑ c, ((p.map f) c).toReal * F c = ∑ ω, (p ω).toReal * F (f ω) := by
  classical
  simp_rw [map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [ite_mul]

theorem l61_entropy_sum {Z : Type} [Fintype Z] (p : PMF Ω) (f : Ω → Z) :
    entropy p f = -∑ ω, (p ω).toReal * Real.logb 2 (prob p (fun ω' => f ω' = f ω)) := by
  unfold entropy
  rw [show (∑ z, ((p.map f) z).toReal * Real.logb 2 ((p.map f) z).toReal) = _ from
    l61_sum_map p f (fun c => Real.logb 2 ((p.map f) c).toReal)]
  simp_rw [l61_map_toReal]

theorem l61_toReal_eq_zero (p : PMF Ω) (ω : Ω) : (p ω).toReal = 0 ↔ p ω = 0 := by
  rw [ENNReal.toReal_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (PMF.apply_ne_top p ω)
  · intro h; exact Or.inl h

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- A conditional row `law of c given E`. -/
def l61Row (p : PMF Ω) (E : Ω → Prop) (c : Ω → γ) : PMF γ := (condition p E).map c

theorem l61_row_toReal (p : PMF Ω) (E : Ω → Prop) (c : Ω → γ) (h : 0 < prob p E) (g : γ) :
    ((l61Row p E c) g).toReal = prob p (fun ω => c ω = g ∧ E ω) / prob p E := by
  unfold l61Row; rw [l61_map_toReal, prob_condition _ _ _ h]; rfl

theorem l61_prob_and_le (p : PMF Ω) (E F : Ω → Prop) : prob p (fun ω => E ω ∧ F ω) ≤ prob p F :=
  prob_mono p (fun _ h => h.2)

/-- `I(B;C|A) = E_{a,b} D(P_{C|a,b} ‖ P_{C|a})` (Fact 2.2). -/
theorem l61_cmi_eq (p : PMF Ω) (a : Ω → α) (b : Ω → β) (c : Ω → γ) :
    cmi p b c a = ∑ x, ∑ y, prob p (fun ω => a ω = x ∧ b ω = y) *
      divSum (l61Row p (fun ω => a ω = x ∧ b ω = y) c) (l61Row p (fun ω => a ω = x) c) := by
  classical
  -- canonical marginals
  set PA : α → ℝ := fun x => prob p (fun ω => a ω = x) with hPA
  set PAB : α → β → ℝ := fun x y => prob p (fun ω => a ω = x ∧ b ω = y) with hPAB
  set PAC : α → γ → ℝ := fun x g => prob p (fun ω => a ω = x ∧ c ω = g) with hPAC
  set PABC : α → β → γ → ℝ := fun x y g => prob p (fun ω => a ω = x ∧ b ω = y ∧ c ω = g)
    with hPABC
  set Lg : α → β → γ → ℝ := fun x y g =>
    Real.logb 2 ((PABC x y g / PAB x y) / (PAC x g / PA x)) with hLg
  -- Step 1: LHS as a sum over ω
  have h1 : cmi p b c a = ∑ ω, (p ω).toReal * (Real.logb 2 (PABC (a ω) (b ω) (c ω)) +
      Real.logb 2 (PA (a ω)) - Real.logb 2 (PAB (a ω) (b ω)) -
      Real.logb 2 (PAC (a ω) (c ω))) := by
    unfold cmi condEntropy
    rw [l61_entropy_sum, l61_entropy_sum, l61_entropy_sum, l61_entropy_sum]
    have e1 : ∀ ω, prob p (fun ω' => (b ω', a ω') = (b ω, a ω)) = PAB (a ω) (b ω) := by
      intro ω; refine prob_congr _ (fun ω' _ => ?_); simp [Prod.ext_iff, and_comm]
    have e2 : ∀ ω, prob p (fun ω' => (b ω', (a ω', c ω')) = (b ω, (a ω, c ω))) =
        PABC (a ω) (b ω) (c ω) := by
      intro ω; refine prob_congr _ (fun ω' _ => ?_); simp [Prod.ext_iff]; tauto
    have e3 : ∀ ω, prob p (fun ω' => (a ω', c ω') = (a ω, c ω)) = PAC (a ω) (c ω) := by
      intro ω; refine prob_congr _ (fun ω' _ => ?_); simp [Prod.ext_iff]
    simp_rw [e1, e2, e3]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  -- Step 2: RHS summands
  have h2 : ∀ x y, PAB x y * divSum (l61Row p (fun ω => a ω = x ∧ b ω = y) c)
      (l61Row p (fun ω => a ω = x) c) = ∑ g, PABC x y g * Lg x y g := by
    intro x y
    by_cases hxy : 0 < PAB x y
    · have hx : 0 < PA x := lt_of_lt_of_le hxy (prob_mono p (fun ω h => h.1))
      unfold divSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [l61_row_toReal _ _ _ hxy, l61_row_toReal _ _ _ hx]
      have q1 : prob p (fun ω => c ω = g ∧ a ω = x ∧ b ω = y) = PABC x y g := by
        refine prob_congr _ (fun ω _ => ?_); tauto
      have q2 : prob p (fun ω => c ω = g ∧ a ω = x) = PAC x g := by
        refine prob_congr _ (fun ω _ => ?_); tauto
      rw [q1, q2]
      show PAB x y * (PABC x y g / PAB x y * Real.logb 2 (PABC x y g / PAB x y / (PAC x g / PA x)))
        = PABC x y g * Lg x y g
      have hc : PAB x y * (PABC x y g / PAB x y) = PABC x y g := by field_simp
      rw [← mul_assoc, hc]
    · have h0 : PAB x y = 0 := le_antisymm (not_lt.1 hxy) (prob_nonneg _ _)
      rw [h0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun g _ => ?_
      have : PABC x y g = 0 := le_antisymm (h0 ▸ prob_mono p (fun ω h => ⟨h.1, h.2.1⟩))
        (prob_nonneg _ _)
      rw [this, zero_mul]
  -- Step 3: regroup the RHS as a sum over ω
  have h3 : (∑ x, ∑ y, ∑ g, PABC x y g * Lg x y g) =
      ∑ ω, (p ω).toReal * Lg (a ω) (b ω) (c ω) := by
    have := l61_sum_map p (fun ω => (a ω, b ω, c ω)) (fun t => Lg t.1 t.2.1 t.2.2)
    rw [← this]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun g _ => ?_
    rw [l61_map_toReal]
    congr 1
    refine prob_congr _ (fun ω _ => ?_); simp [Prod.ext_iff]
  refine Eq.trans h1 (Eq.trans ?_ (Eq.trans h3.symm
    (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (h2 x y).symm)))
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : (p ω).toReal = 0
  · rw [hω, zero_mul, zero_mul]
  · have hsupp : ω ∈ p.support := by
      rw [PMF.mem_support_iff]; intro h; exact hω (by rw [h]; rfl)
    have pos : ∀ E : Ω → Prop, E ω → 0 < prob p E := fun E hE =>
      (prob_pos_iff p E).2 ⟨ω, hsupp, hE⟩
    have h1' := pos (fun ω' => a ω' = a ω ∧ b ω' = b ω ∧ c ω' = c ω) ⟨rfl, rfl, rfl⟩
    have h2' := pos (fun ω' => a ω' = a ω) rfl
    have h3' := pos (fun ω' => a ω' = a ω ∧ b ω' = b ω) ⟨rfl, rfl⟩
    have h4' := pos (fun ω' => a ω' = a ω ∧ c ω' = c ω) ⟨rfl, rfl⟩
    congr 1
    simp only [hLg]
    rw [Real.logb_div (div_pos h1' h3').ne' (div_pos h4' h2').ne',
      Real.logb_div h1'.ne' h3'.ne', Real.logb_div h4'.ne' h2'.ne']
    ring

/-- Jensen for `√` with probability weights. -/
theorem l61_sum_sqrt {ι : Type} (s : Finset ι) (w d : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, 0 ≤ d i) (hs : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * Real.sqrt (d i) ≤ Real.sqrt (∑ i ∈ s, w i * d i) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * Real.sqrt (d i))
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (d i)) = w i * Real.sqrt (d i) :=
    fun i => by rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * Real.sqrt (d i)) ^ 2 = w i * d i := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hd i)]
  simp only [e1, e2, e3, hs, one_mul] at cs
  exact (le_abs_self _).trans (Real.abs_le_sqrt cs)

/-- Averaged Pinsker bound for rows: `E_{a,b} TV(P_{C|a}, P_{C|a,b}) ≤ √(ln 2/2 · I(B;C|A))`. -/
theorem l61_tv_le (p : PMF Ω) (a : Ω → α) (b : Ω → β) (c : Ω → γ) :
    ∑ x, ∑ y, prob p (fun ω => a ω = x ∧ b ω = y) *
      tv (l61Row p (fun ω => a ω = x) c) (l61Row p (fun ω => a ω = x ∧ b ω = y) c) ≤
    Real.sqrt (Real.log 2 / 2 * cmi p b c a) := by
  classical
  set P : α × β → ℝ := fun t => prob p (fun ω => a ω = t.1 ∧ b ω = t.2) with hP
  set dv : α × β → ℝ := fun t => if 0 < P t then divSum (l61Row p (fun ω => a ω = t.1 ∧ b ω = t.2) c)
    (l61Row p (fun ω => a ω = t.1) c) else 0 with hdv
  have hPnn : ∀ t, 0 ≤ P t := fun t => prob_nonneg _ _
  have hdnn : ∀ t, 0 ≤ dv t := by
    intro t; simp only [hdv]; split_ifs with h
    · refine divSum_nonneg _ _ (fun g hg => ?_)
      have hx : 0 < prob p (fun ω => a ω = t.1) :=
        lt_of_lt_of_le h (prob_mono p (fun ω h => h.1))
      have hg' := (l61_toReal_eq_zero _ _).2 hg
      rw [l61_row_toReal _ _ _ hx] at hg'
      have hz : prob p (fun ω => c ω = g ∧ a ω = t.1) = 0 := by
        rcases div_eq_zero_iff.1 hg' with h' | h'
        · exact h'
        · exact absurd h' hx.ne'
      apply (l61_toReal_eq_zero _ _).1
      rw [l61_row_toReal _ _ _ h]
      have : prob p (fun ω => c ω = g ∧ a ω = t.1 ∧ b ω = t.2) = 0 :=
        le_antisymm (hz ▸ prob_mono p (fun ω h => ⟨h.1, h.2.1⟩)) (prob_nonneg _ _)
      rw [this, zero_div]
    · exact le_rfl
  have hsum1 : ∑ t, P t = 1 := by
    have := pmf_sum_toReal (p.map (fun ω => (a ω, b ω)))
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [l61_map_toReal]
    refine prob_congr _ (fun ω _ => ?_); simp [Prod.ext_iff]
  have hpt : ∀ t, P t * tv (l61Row p (fun ω => a ω = t.1) c)
      (l61Row p (fun ω => a ω = t.1 ∧ b ω = t.2) c) ≤
      P t * Real.sqrt (Real.log 2 / 2 * dv t) := by
    intro t
    by_cases h : 0 < P t
    · refine mul_le_mul_of_nonneg_left ?_ (hPnn t)
      rw [tv_comm]
      refine pinsker _ _ (dv t) ?_
      simp only [hdv, if_pos h]
      rw [divergence_eq_divSum]
      intro g hg
      have hx : 0 < prob p (fun ω => a ω = t.1) :=
        lt_of_lt_of_le h (prob_mono p (fun ω h => h.1))
      have hg' := (l61_toReal_eq_zero _ _).2 hg
      rw [l61_row_toReal _ _ _ hx] at hg'
      have hz : prob p (fun ω => c ω = g ∧ a ω = t.1) = 0 := by
        rcases div_eq_zero_iff.1 hg' with h' | h'
        · exact h'
        · exact absurd h' hx.ne'
      apply (l61_toReal_eq_zero _ _).1
      rw [l61_row_toReal _ _ _ h]
      have : prob p (fun ω => c ω = g ∧ a ω = t.1 ∧ b ω = t.2) = 0 :=
        le_antisymm (hz ▸ prob_mono p (fun ω h => ⟨h.1, h.2.1⟩)) (prob_nonneg _ _)
      rw [this, zero_div]
    · have h0 : P t = 0 := le_antisymm (not_lt.1 h) (hPnn t)
      rw [h0, zero_mul, zero_mul]
  have hcmi : cmi p b c a = ∑ t, P t * dv t := by
    rw [l61_cmi_eq, ← Finset.sum_product']
    refine Finset.sum_congr (by ext; simp) fun t _ => ?_
    simp only [hdv, hP]
    split_ifs with h
    · rfl
    · have h0 : prob p (fun ω => a ω = t.1 ∧ b ω = t.2) = 0 := le_antisymm (not_lt.1 h) (prob_nonneg _ _)
      rw [h0, zero_mul, zero_mul]
  calc ∑ x, ∑ y, prob p (fun ω => a ω = x ∧ b ω = y) *
        tv (l61Row p (fun ω => a ω = x) c) (l61Row p (fun ω => a ω = x ∧ b ω = y) c)
      = ∑ t : α × β, P t * tv (l61Row p (fun ω => a ω = t.1) c)
          (l61Row p (fun ω => a ω = t.1 ∧ b ω = t.2) c) := by
        rw [Fintype.sum_prod_type]
    _ ≤ ∑ t, P t * Real.sqrt (Real.log 2 / 2 * dv t) := Finset.sum_le_sum fun t _ => hpt t
    _ = Real.sqrt (Real.log 2 / 2) * ∑ t, P t * Real.sqrt (dv t) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [Real.sqrt_mul (by positivity)]; ring
    _ ≤ Real.sqrt (Real.log 2 / 2) * Real.sqrt (∑ t, P t * dv t) :=
        mul_le_mul_of_nonneg_left (l61_sum_sqrt _ P dv hPnn hdnn hsum1) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.log 2 / 2 * cmi p b c a) := by
        rw [hcmi, Real.sqrt_mul (by positivity)]

end L61aux
end CommThresholdPR.StrongConverse

-- ===== inlined module L61 =====

/-! # CT.L61 — milestone `lemma_6_1` (local name `ct_lemma_6_1`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

section L61leaf
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

open Classical in
theorem l61_leaf_err (g : TotalRelation X Y A B) (pa : X → PMF A) (pb : Y → PMF B)
    (μ : PMF (X × Y)) :
    lawError g ((BinaryTree.leaf pa pb).law μ) = ∑ xy, (μ xy).toReal * ∑ a, (pa xy.1 a).toReal *
      ∑ b, (pb xy.2 b).toReal * (if g.accepts xy.1 xy.2 a b then 0 else 1) := by
  classical
  unfold lawError BinaryTree.law
  rw [prob_bind]
  refine Finset.sum_congr rfl fun xy _ => ?_
  congr 1
  rw [prob_map]
  have hrun : (BinaryTree.leaf pa pb).finiteRun xy.1 xy.2 = (pa xy.1).bind (fun av =>
      (pb xy.2).map (fun bv => ((fun i => ([] : List Bool)[i.val]?), av, bv))) := by
    simp only [BinaryTree.finiteRun, BinaryTree.run, PMF.map_bind, PMF.map_comp]
    rfl
  rw [hrun, prob_bind]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [prob_map, prob_def]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : g.accepts xy.1 xy.2 a b <;> simp [h]

end L61leaf

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution {V : Type} [Fintype V] (g : TotalRelation X Y A B)
    (lam : PMF (Record X Y A B V)) (hlocal : localOutputs lam) :
    ∃ σ : Protocol X Y A B, σ.cost = 0 ∧
      protocolError g (lam.map (fun z => (z.x,z.y))) σ ≤
        lawError g lam + 2 * Real.sqrt (Real.log 2 * infoSum lam) := by
  classical
  set ν := lam.map (fun z => (z.x, z.y)) with hν
  let rXY : X → Y → PMF V := fun x y => l61Row lam (fun z => z.x = x ∧ z.y = y) Record.v
  let rX : X → PMF V := fun x => l61Row lam (fun z => z.x = x) Record.v
  let rY : Y → PMF V := fun y => l61Row lam (fun z => z.y = y) Record.v
  let oA : X → V → PMF A := fun x v => l61Row lam (fun z => z.x = x ∧ z.v = v) Record.a
  let oB : Y → V → PMF B := fun y v => l61Row lam (fun z => z.y = y ∧ z.v = v) Record.b
  let D : (X × Y) ⊕ (X ⊕ Y) → PMF V := fun i => Sum.elim (fun xy => rXY xy.1 xy.2) (Sum.elim rX rY) i
  obtain ⟨k, seed, S, hmarg, hpair⟩ := lemma_C_1 D
  let sA : X → Fin k → V := fun x r => S (Sum.inr (Sum.inl x)) r
  let sB : Y → Fin k → V := fun y r => S (Sum.inr (Sum.inr y)) r
  let sS : X → Y → Fin k → V := fun x y r => S (Sum.inl (x, y)) r
  let F : X → Y → V → V → ℝ := fun x y v w => ∑ a, (oA x v a).toReal *
      ∑ b, (oB y w b).toReal * (if g.accepts x y a b then 0 else 1)
  have hF0 : ∀ x y v w, 0 ≤ F x y v w := fun x y v w =>
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
  have hF1 : ∀ x y v w, F x y v w ≤ 1 := by
    intro x y v w
    calc F x y v w ≤ ∑ a, (oA x v a).toReal * 1 := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc (∑ b, (oB y w b).toReal * (if g.accepts x y a b then 0 else 1))
              ≤ ∑ b, (oB y w b).toReal * 1 := Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
            _ = 1 := by simp only [mul_one]; exact pmf_sum_toReal _
      _ = 1 := by simp only [mul_one]; exact pmf_sum_toReal _
  refine ⟨Protocol.withPublic seed (fun r => BinaryTree.leaf (fun x => oA x (sA x r))
    (fun y => oB y (sB y r))), ?_, ?_⟩
  · rw [cost_eq_zero_iff]
    intro r _
    exact ⟨_, _, rfl⟩
  rw [withPublic_error]
  simp_rw [l61_leaf_err]
  -- pointwise coupling bound
  have hpt : ∀ x y r, F x y (sA x r) (sB y r) ≤ F x y (sS x y r) (sS x y r) +
      (if sA x r ≠ sS x y r then 1 else 0) + (if sB y r ≠ sS x y r then 1 else 0) := by
    intro x y r
    by_cases h1 : sA x r = sS x y r
    · by_cases h2 : sB y r = sS x y r
      · rw [h1, h2]; simp
      · have := hF0 x y (sS x y r) (sS x y r)
        have := hF1 x y (sA x r) (sB y r)
        simp only [h2, ne_eq, not_false_eq_true, if_true]; split_ifs <;> linarith
    · have := hF0 x y (sS x y r) (sS x y r)
      have := hF1 x y (sA x r) (sB y r)
      simp only [h1, ne_eq, not_false_eq_true, if_true]; split_ifs <;> linarith
  -- expected values over the seed
  have hE1 : ∀ x y, ∑ r, (seed r).toReal * F x y (sS x y r) (sS x y r) =
      ∑ v, (rXY x y v).toReal * F x y v v := by
    intro x y
    have := l61_sum_map seed (S (Sum.inl (x, y))) (fun v => F x y v v)
    rw [hmarg] at this
    exact this.symm
  have hE2 : ∀ x y, ∑ r, (seed r).toReal * (if sA x r ≠ sS x y r then 1 else 0) ≤
      2 * tv (rX x) (rXY x y) := by
    intro x y
    have h := hpair (Sum.inr (Sum.inl x)) (Sum.inl (x, y))
    have : ∑ r, (seed r).toReal * (if sA x r ≠ sS x y r then (1:ℝ) else 0) =
        prob seed (fun r => S (Sum.inr (Sum.inl x)) r ≠ S (Sum.inl (x, y)) r) := by
      rw [prob_def]; refine Finset.sum_congr rfl fun r _ => ?_; split_ifs <;> simp_all
    rw [this]; exact h.1.trans h.2
  have hE3 : ∀ x y, ∑ r, (seed r).toReal * (if sB y r ≠ sS x y r then 1 else 0) ≤
      2 * tv (rY y) (rXY x y) := by
    intro x y
    have h := hpair (Sum.inr (Sum.inr y)) (Sum.inl (x, y))
    have : ∑ r, (seed r).toReal * (if sB y r ≠ sS x y r then (1:ℝ) else 0) =
        prob seed (fun r => S (Sum.inr (Sum.inr y)) r ≠ S (Sum.inl (x, y)) r) := by
      rw [prob_def]; refine Finset.sum_congr rfl fun r _ => ?_; split_ifs <;> simp_all
    rw [this]; exact h.1.trans h.2
  -- the three averaged terms
  have hT1 : ∑ xy : X × Y, (ν xy).toReal * ∑ v, (rXY xy.1 xy.2 v).toReal * F xy.1 xy.2 v v =
      lawError g lam := by
    have hlaw : lawError g lam = ∑ x, ∑ y, ∑ v, ∑ a, ∑ b,
        prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v ∧ z.a = a ∧ z.b = b) *
          (if g.accepts x y a b then 0 else 1) := by
      unfold lawError
      rw [prob_def]
      have := l61_sum_map lam (fun z => (z.x, z.y, z.v, z.a, z.b))
        (fun t => if g.accepts t.1 t.2.1 t.2.2.2.1 t.2.2.2.2 then (0:ℝ) else 1)
      simp only [Fintype.sum_prod_type] at this
      rw [show (∑ ω, if ¬ g.accepts ω.x ω.y ω.a ω.b then (lam ω).toReal else 0) =
          ∑ ω, (lam ω).toReal * (if g.accepts ω.x ω.y ω.a ω.b then 0 else 1) from
        Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp_all]
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [l61_map_toReal]
      congr 1
      exact prob_congr _ (fun z _ => by simp [Prod.ext_iff])
    rw [hlaw, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hν' : (ν (x, y)).toReal = prob lam (fun z => z.x = x ∧ z.y = y) := by
      rw [hν, l61_map_toReal]; exact prob_congr _ (fun z _ => by simp [Prod.ext_iff])
    rw [hν', Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hc1 : prob lam (fun z => z.v = v ∧ z.x = x ∧ z.y = y) =
        prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v) :=
      prob_congr _ (fun z _ => by tauto)
    by_cases h0 : prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v) = 0
    · have hR : ∀ a b, prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v ∧ z.a = a ∧ z.b = b) = 0 :=
        fun a b => le_antisymm (h0 ▸ prob_mono _ (fun z h => ⟨h.1, h.2.1, h.2.2.1⟩))
          (prob_nonneg _ _)
      simp only [hR, zero_mul, Finset.sum_const_zero]
      by_cases hxy : 0 < prob lam (fun z => z.x = x ∧ z.y = y)
      · show prob lam (fun z => z.x = x ∧ z.y = y) *
          ((l61Row lam (fun z => z.x = x ∧ z.y = y) Record.v v).toReal * F x y v v) = 0
        rw [l61_row_toReal _ _ _ hxy, hc1, h0]; simp
      · rw [le_antisymm (not_lt.1 hxy) (prob_nonneg _ _), zero_mul]
    · have hpos : 0 < prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v) :=
        lt_of_le_of_ne (prob_nonneg _ _) (Ne.symm h0)
      have hxy : 0 < prob lam (fun z => z.x = x ∧ z.y = y) :=
        lt_of_lt_of_le hpos (prob_mono _ (fun z h => ⟨h.1, h.2.1⟩))
      have hxv : 0 < prob lam (fun z => z.x = x ∧ z.v = v) :=
        lt_of_lt_of_le hpos (prob_mono _ (fun z h => ⟨h.1, h.2.2⟩))
      have hyv : 0 < prob lam (fun z => z.y = y ∧ z.v = v) :=
        lt_of_lt_of_le hpos (prob_mono _ (fun z h => ⟨h.2.1, h.2.2⟩))
      show prob lam (fun z => z.x = x ∧ z.y = y) *
          ((l61Row lam (fun z => z.x = x ∧ z.y = y) Record.v v).toReal *
            ∑ a, (l61Row lam (fun z => z.x = x ∧ z.v = v) Record.a a).toReal *
              ∑ b, (l61Row lam (fun z => z.y = y ∧ z.v = v) Record.b b).toReal *
                (if g.accepts x y a b then 0 else 1)) = _
      rw [l61_row_toReal _ _ _ hxy, hc1]
      have hm : prob lam (fun z => z.x = x ∧ z.y = y) *
          (prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v) / prob lam (fun z => z.x = x ∧ z.y = y))
          = prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v) := by field_simp
      rw [← mul_assoc, hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [l61_row_toReal _ _ _ hxv, l61_row_toReal _ _ _ hyv]
      have hloc := hlocal x y v hpos a b
      have hab : prob lam (fun z => z.a = a ∧ z.x = x ∧ z.v = v) /
            prob lam (fun z => z.x = x ∧ z.v = v) *
          (prob lam (fun z => z.b = b ∧ z.y = y ∧ z.v = v) /
            prob lam (fun z => z.y = y ∧ z.v = v)) =
          cprob lam (fun z => z.a = a ∧ z.b = b) (fun z => z.x = x ∧ z.y = y ∧ z.v = v) := by
        rw [hloc]; rfl
      have hcm := cprob_mul lam (fun z => z.a = a ∧ z.b = b)
        (fun z => z.x = x ∧ z.y = y ∧ z.v = v) hpos
      have hc2 : prob lam (fun z => (z.a = a ∧ z.b = b) ∧ z.x = x ∧ z.y = y ∧ z.v = v) =
          prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v ∧ z.a = a ∧ z.b = b) :=
        prob_congr _ (fun z _ => by tauto)
      calc prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v) *
            (prob lam (fun z => z.a = a ∧ z.x = x ∧ z.v = v) /
              prob lam (fun z => z.x = x ∧ z.v = v) *
            (prob lam (fun z => z.b = b ∧ z.y = y ∧ z.v = v) /
              prob lam (fun z => z.y = y ∧ z.v = v) * (if g.accepts x y a b then 0 else 1)))
          = (cprob lam (fun z => z.a = a ∧ z.b = b) (fun z => z.x = x ∧ z.y = y ∧ z.v = v) *
              prob lam (fun z => z.x = x ∧ z.y = y ∧ z.v = v)) *
              (if g.accepts x y a b then 0 else 1) := by rw [← hab]; ring
        _ = _ := by rw [hcm, hc2]
  have hT2 : ∑ xy : X × Y, (ν xy).toReal * tv (rX xy.1) (rXY xy.1 xy.2) ≤
      Real.sqrt (Real.log 2 / 2 * cmi lam Record.y Record.v Record.x) := by
    have h := l61_tv_le lam Record.x Record.y Record.v
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [hν, l61_map_toReal]
    refine prob_congr _ (fun z _ => ?_); simp [Prod.ext_iff]
  have hT3 : ∑ xy : X × Y, (ν xy).toReal * tv (rY xy.2) (rXY xy.1 xy.2) ≤
      Real.sqrt (Real.log 2 / 2 * cmi lam Record.x Record.v Record.y) := by
    have h := l61_tv_le lam Record.y Record.x Record.v
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hc : (fun z : Record X Y A B V => z.x = x ∧ z.y = y) = (fun z => z.y = y ∧ z.x = x) := by
      funext z; exact propext and_comm
    simp only [rXY, hc]
    congr 1
    rw [hν, l61_map_toReal]
    refine prob_congr _ (fun z _ => ?_); simp [Prod.ext_iff, and_comm]
  -- combine
  have hνnn : ∀ xy, 0 ≤ (ν xy).toReal := fun _ => ENNReal.toReal_nonneg
  have hstep : ∑ r, (seed r).toReal * ∑ xy : X × Y, (ν xy).toReal * F xy.1 xy.2 (sA xy.1 r) (sB xy.2 r)
      ≤ ∑ xy : X × Y, (ν xy).toReal * (∑ v, (rXY xy.1 xy.2 v).toReal * F xy.1 xy.2 v v
        + 2 * tv (rX xy.1) (rXY xy.1 xy.2) + 2 * tv (rY xy.2) (rXY xy.1 xy.2)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun xy _ => ?_
    rw [← hE1]
    calc ∑ r, (seed r).toReal * ((ν xy).toReal * F xy.1 xy.2 (sA xy.1 r) (sB xy.2 r))
        ≤ ∑ r, (seed r).toReal * ((ν xy).toReal * (F xy.1 xy.2 (sS xy.1 xy.2 r) (sS xy.1 xy.2 r) +
          (if sA xy.1 r ≠ sS xy.1 xy.2 r then 1 else 0) +
          (if sB xy.2 r ≠ sS xy.1 xy.2 r then 1 else 0))) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hpt _ _ _) (hνnn xy)) ENNReal.toReal_nonneg
      _ = (ν xy).toReal * (∑ r, (seed r).toReal * F xy.1 xy.2 (sS xy.1 xy.2 r) (sS xy.1 xy.2 r) +
          ∑ r, (seed r).toReal * (if sA xy.1 r ≠ sS xy.1 xy.2 r then 1 else 0) +
          ∑ r, (seed r).toReal * (if sB xy.2 r ≠ sS xy.1 xy.2 r then 1 else 0)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (hνnn xy)
          linarith [hE2 xy.1 xy.2, hE3 xy.1 xy.2]
  have hsplit : ∑ xy : X × Y, (ν xy).toReal * (∑ v, (rXY xy.1 xy.2 v).toReal * F xy.1 xy.2 v v
        + 2 * tv (rX xy.1) (rXY xy.1 xy.2) + 2 * tv (rY xy.2) (rXY xy.1 xy.2)) =
      lawError g lam + 2 * ∑ xy : X × Y, (ν xy).toReal * tv (rX xy.1) (rXY xy.1 xy.2) +
        2 * ∑ xy : X × Y, (ν xy).toReal * tv (rY xy.2) (rXY xy.1 xy.2) := by
    rw [← hT1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_; ring
  -- final square-root arithmetic
  set u := cmi lam Record.x Record.v Record.y
  set w := cmi lam Record.y Record.v Record.x
  have hu : 0 ≤ u := cmi_nonneg _ _ _ _
  have hw : 0 ≤ w := cmi_nonneg _ _ _ _
  have hinfo : infoSum lam = u + w := rfl
  have hfin : 2 * Real.sqrt (Real.log 2 / 2 * w) + 2 * Real.sqrt (Real.log 2 / 2 * u) ≤
      2 * Real.sqrt (Real.log 2 * (u + w)) := by
    have hl : 0 ≤ Real.log 2 / 2 := by positivity
    rw [Real.sqrt_mul hl, Real.sqrt_mul hl, Real.sqrt_mul (by positivity)]
    have key : Real.sqrt w + Real.sqrt u ≤ Real.sqrt 2 * Real.sqrt (u + w) := by
      rw [← Real.sqrt_mul (by norm_num)]
      apply Real.le_sqrt_of_sq_le
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hw, sq_nonneg (Real.sqrt w - Real.sqrt u)]
    have h2 : Real.sqrt (Real.log 2) = Real.sqrt (Real.log 2 / 2) * Real.sqrt 2 := by
      rw [← Real.sqrt_mul hl]; congr 1; ring
    rw [h2]
    have := Real.sqrt_nonneg (Real.log 2 / 2)
    nlinarith
  rw [hinfo]
  linarith [hstep, hsplit, hT2, hT3]

