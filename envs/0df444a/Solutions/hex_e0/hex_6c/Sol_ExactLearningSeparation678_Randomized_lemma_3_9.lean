-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:47:19.487541+00:00
-- url     : https://prove2.me/submissions/2ee679ae-6523-451a-af02-7d01b0600a15

import Definitions.hex_4e.hex_c3.Def_ExactLearningSeparation678_Randomized_Observations

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.L39

open QAlgorithms

section Trees

variable {ι : Type}

/-- Substitute known answers into a decision tree. -/
def subst {α : Type} (P : ι → Option Bool) : DecisionTree ι Bool α → DecisionTree ι Bool α
  | .leaf a => .leaf a
  | .node i next =>
    match P i with
    | some b => subst P (next b)
    | none => .node i (fun c => subst P (next c))

/-- Override an oracle by known answers. -/
def ov (P : ι → Option Bool) (o : ι → Bool) : ι → Bool := fun i => (P i).getD (o i)

theorem eval_subst {α : Type} (P : ι → Option Bool) (T : DecisionTree ι Bool α)
    (o : ι → Bool) : (subst P T).eval o = T.eval (ov P o) := by
  induction T with
  | leaf a => rfl
  | node i next ih =>
    cases h : P i with
    | none =>
      have : ov P o i = o i := by simp [ov, h]
      simp only [subst, h, DecisionTree.eval, ih, this]
    | some b =>
      have : ov P o i = b := by simp [ov, h]
      simp only [subst, h, DecisionTree.eval, ih, this]

theorem queries_subst {α : Type} (P : ι → Option Bool) (T : DecisionTree ι Bool α)
    (o : ι → Bool) : (subst P T).queries o ≤ T.queries (ov P o) := by
  induction T with
  | leaf a => simp [subst, DecisionTree.queries]
  | node i next ih =>
    cases h : P i with
    | none =>
      have : ov P o i = o i := by simp [ov, h]
      simp only [subst, h, DecisionTree.queries, this]
      exact Nat.add_le_add_left (ih _) 1
    | some b =>
      have : ov P o i = b := by simp [ov, h]
      simp only [subst, h, DecisionTree.queries, this]
      exact le_trans (ih b) (Nat.le_add_left _ _)

/-- The tree that records its transcript in its leaves. -/
def recTree {O : Type} (D : ℕ) :
    List (ι × Bool) → DecisionTree ι Bool O → DecisionTree ι Bool (Transcript ι O D)
  | hist, .leaf o => .leaf (fun i => hist[i.val]?, o)
  | hist, .node i next => .node i (fun b => recTree D (hist ++ [(i, b)]) (next b))

theorem eval_recTree {O : Type} (D : ℕ) (A : DecisionTree ι Bool O) (hist : List (ι × Bool))
    (o : ι → Bool) : (recTree D hist A).eval o =
      (fun i => (hist ++ (queryTrace A o).1)[i.val]?, (queryTrace A o).2) := by
  induction A generalizing hist with
  | leaf a => simp [recTree, DecisionTree.eval, queryTrace]
  | node i next ih =>
    simp only [recTree, DecisionTree.eval, ih, queryTrace]
    simp

theorem queries_recTree {O : Type} (D : ℕ) (A : DecisionTree ι Bool O)
    (hist : List (ι × Bool)) (o : ι → Bool) : (recTree D hist A).queries o = A.queries o := by
  induction A generalizing hist with
  | leaf a => simp [recTree, DecisionTree.queries]
  | node i next ih => simp only [recTree, DecisionTree.queries, ih]

theorem record_eq {O : Type} (D : ℕ) (A : DecisionTree ι Bool O) (o : ι → Bool) :
    record D A o = (recTree D [] A).eval o := by
  rw [eval_recTree]; simp [record]

end Trees

section Weights

variable {X Z : Type} [Fintype X] [Fintype Z] [DecidableEq Z]

/-- Weight condition: nonnegative and uniform on every set of at most `k` inputs. -/
def Wk (k : ℕ) (w : (X → Z) → ℝ) : Prop :=
  (∀ f, 0 ≤ w f) ∧ ∀ r ≤ k, ∀ ys : Fin r → X, Function.Injective ys → ∀ v : Fin r → Z,
    ∑ f, (if (fun i => f (ys i)) = v then w f else 0) = (1 / (Fintype.card Z : ℝ)) ^ r

theorem Wk.sum_one {k : ℕ} {w : (X → Z) → ℝ} (hw : Wk k w) : ∑ f, w f = 1 := by
  have := hw.2 0 (Nat.zero_le _) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  rw [pow_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [if_pos (funext fun i => i.elim0)]

theorem resample (w φ : (X → Z) → ℝ) (x : X) (z : Z)
    (hφ : ∀ f u, φ (Function.update f x u) = φ f) :
    ∑ f, w (Function.update f x z) * φ f =
      (Fintype.card Z : ℝ) * ∑ f, (if f x = z then w f * φ f else 0) := by
  have h1 : ∀ f, w (Function.update f x z) * φ f =
      w (Function.update f x z) * φ (Function.update f x z) := fun f => by rw [hφ]
  rw [Finset.sum_congr rfl (fun f _ => h1 f)]
  rw [← Finset.sum_fiberwise Finset.univ (fun f => f x)
    (fun f => w (Function.update f x z) * φ (Function.update f x z))]
  have h2 : ∀ u : Z, ∑ f ∈ Finset.univ.filter (fun f : X → Z => f x = u),
      w (Function.update f x z) * φ (Function.update f x z) =
      ∑ g ∈ Finset.univ.filter (fun g : X → Z => g x = z), w g * φ g := by
    intro u
    apply Finset.sum_nbij' (fun f => Function.update f x z) (fun g => Function.update g x u)
    · intro f _; simp
    · intro g _; simp
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Function.update_idem]
      rw [← hf]; exact Function.update_eq_self x f
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp only [Function.update_idem]
      rw [← hg]; exact Function.update_eq_self x g
    · intro f _; rfl
  rw [Finset.sum_congr rfl (fun u _ => h2 u), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_filter]

theorem cond_eq [Nonempty Z] (w φ : (X → Z) → ℝ) (x : X) (z : Z)
    (hφ : ∀ f u, φ (Function.update f x u) = φ f) :
    ∑ f, (if f x = z then w f * φ f else 0) =
      (1 / (Fintype.card Z : ℝ)) * ∑ f, w (Function.update f x z) * φ f := by
  have hℓ : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  rw [resample w φ x z hφ]; field_simp

theorem Wk_resample (k : ℕ) (w : (X → Z) → ℝ) (hw : Wk (k + 1) w) (x : X) (z : Z) :
    Wk k (fun f => w (Function.update f x z)) := by
  refine ⟨fun f => hw.1 _, fun r hr ys hys v => ?_⟩
  by_cases hx : ∃ i, ys i = x
  · obtain ⟨i0, hi0⟩ := hx
    have hne : ∀ i, i ≠ i0 → ys i ≠ x := fun i hi h => hi (hys (h.trans hi0.symm))
    have key : ∑ f, (if (fun i => f (ys i)) = v then w (Function.update f x z) else 0) =
        ∑ g, (if (fun i => g (ys i)) = Function.update v i0 z then w g else 0) := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_nbij' (fun f => Function.update f x z)
        (fun g => Function.update g x (v i0))
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        funext i
        by_cases hi : i = i0
        · subst hi; simp [hi0]
        · rw [Function.update_of_ne (hne i hi), Function.update_of_ne hi, ← hf]
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        funext i
        by_cases hi : i = i0
        · subst hi; simp [hi0]
        · rw [Function.update_of_ne (hne i hi)]
          have := congrFun hg i
          simp only [Function.update_of_ne hi] at this
          exact this
      · intro f hf
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        simp only [Function.update_idem]
        have : f x = v i0 := by rw [← hi0]; exact congrFun hf i0
        rw [← this]; exact Function.update_eq_self x f
      · intro g hg
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [Function.update_idem]
        have : g x = z := by
          have := congrFun hg i0
          simp only [Function.update_self] at this
          rw [← hi0]; exact this
        rw [← this]; exact Function.update_eq_self x g
      · intro f _; rfl
    rw [key]
    exact hw.2 r (by omega) ys hys _
  · push Not at hx
    have hψ : ∀ (f : X → Z) (u : Z), (if (fun i => (Function.update f x u) (ys i)) = v
        then (1 : ℝ) else 0) = (if (fun i => f (ys i)) = v then (1 : ℝ) else 0) := by
      intro f u
      have : (fun i => (Function.update f x u) (ys i)) = (fun i => f (ys i)) :=
        funext fun i => Function.update_of_ne (hx i) _ _
      rw [this]
    have e1 : ∑ f, (if (fun i => f (ys i)) = v then w (Function.update f x z) else 0) =
        ∑ f, w (Function.update f x z) * (if (fun i => f (ys i)) = v then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    rw [e1, resample w _ x z hψ]
    have hinj : Function.Injective (Fin.cons x ys : Fin (r + 1) → X) :=
      Fin.cons_injective_of_injective (by rintro ⟨i, hi⟩; exact hx i hi) hys
    have h2 := hw.2 (r + 1) (by omega) _ hinj (Fin.cons z v)
    have e2 : ∑ f, (if f x = z then w f * (if (fun i => f (ys i)) = v then (1 : ℝ) else 0)
        else 0) = ∑ f, (if (fun i => f ((Fin.cons x ys : Fin (r + 1) → X) i)) =
          (Fin.cons z v : Fin (r + 1) → Z) then w f else 0) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      have : (fun i => f ((Fin.cons x ys : Fin (r + 1) → X) i)) =
          (Fin.cons (f x) (fun i => f (ys i)) : Fin (r + 1) → Z) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      simp only [this, Fin.cons_inj]
      by_cases h1 : f x = z <;> by_cases h2 : (fun i => f (ys i)) = v <;> simp [h1, h2]
    rw [e2, h2]
    have hℓ : (Fintype.card Z : ℝ) ≠ 0 := by
      have : Nonempty Z := ⟨z⟩
      exact_mod_cast Fintype.card_ne_zero
    rw [pow_succ]; field_simp

/-- The uniform weight on `X → Z`. -/
noncomputable def uw (X Z : Type) [Fintype X] [Fintype Z] : (X → Z) → ℝ :=
  fun _ => ((Fintype.card (X → Z) : ℝ))⁻¹

theorem uw_sum [Nonempty Z] : ∑ f, uw X Z f = 1 := by
  simp only [uw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (X → Z) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem E_bounds (w : (X → Z) → ℝ) (hw0 : ∀ f, 0 ≤ w f) (hw1 : ∑ f, w f = 1)
    (φ : (X → Z) → ℝ) (hφ : ∀ f, 0 ≤ φ f ∧ φ f ≤ 1) :
    0 ≤ ∑ f, w f * φ f ∧ ∑ f, w f * φ f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun f _ => mul_nonneg (hw0 f) (hφ f).1
  · calc ∑ f, w f * φ f ≤ ∑ f, w f * 1 :=
          Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hφ f).2 (hw0 f)
      _ = 1 := by simp [hw1]

theorem core [Nonempty Z] {α : Type} (D : ℕ) : ∀ (k : ℕ) (w : (X → Z) → ℝ), Wk k w →
    ∀ (A : DecisionTree (X × Z) Bool α), A.MakesAtMost D → ∀ (h : α → ℝ),
      (∀ a, 0 ≤ h a ∧ h a ≤ 1) →
      |∑ f, w f * h (A.eval (equalityOracle f)) - ∑ f, uw X Z f * h (A.eval (equalityOracle f))|
        ≤ (D.choose k : ℝ) * (2 / (Fintype.card Z : ℝ)) ^ k := by
  have hℓ : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) ≤ 2 / (Fintype.card Z : ℝ) := by positivity
  -- a leaf gives difference zero
  have hleaf : ∀ (w : (X → Z) → ℝ), ∑ f, w f = 1 → ∀ (c : ℝ),
      |∑ f, w f * c - ∑ f, uw X Z f * c| = 0 := by
    intro w hw c
    rw [← Finset.sum_mul, ← Finset.sum_mul, hw, uw_sum]; simp
  induction D with
  | zero =>
    intro k w hw A hA h hh
    cases A with
    | leaf a =>
      simp only [DecisionTree.eval]
      rw [hleaf w hw.sum_one]; positivity
    | node i next =>
      exfalso
      have := hA (fun _ => false)
      simp [DecisionTree.queries] at this
  | succ D ih =>
    intro k w hw A hA h hh
    cases A with
    | leaf a =>
      simp only [DecisionTree.eval]
      rw [hleaf w hw.sum_one]; positivity
    | node i next =>
      obtain ⟨x, z⟩ := i
      cases k with
      | zero =>
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
        have h1 := E_bounds w hw.1 hw.sum_one
          (fun f => h ((DecisionTree.node (x, z) next).eval (equalityOracle f)))
          (fun f => hh _)
        have h2 := E_bounds (uw X Z) (fun f => by simp only [uw]; positivity) uw_sum
          (fun f => h ((DecisionTree.node (x, z) next).eval (equalityOracle f)))
          (fun f => hh _)
        rw [abs_sub_le_iff]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      | succ k =>
        set P1 : X × Z → Option Bool := fun q => if q = (x, z) then some false else none
          with hP1
        set P2 : X × Z → Option Bool := fun q => if q.1 = x then some (decide (z = q.2))
          else none with hP2
        set TF := subst P1 (next false) with hTF
        set TT := subst P2 (next true) with hTT
        set TF' := subst P2 TF with hTF'
        have hov1 : ∀ o, ov P1 o (x, z) = false := fun o => by simp [ov, hP1]
        have hov2 : ∀ o, ov P2 o (x, z) = true := fun o => by simp [ov, hP2]
        have hMF : TF.MakesAtMost D := by
          intro o
          rw [hTF]
          have h1 := queries_subst P1 (next false) o
          have h2 := hA (ov P1 o)
          simp only [DecisionTree.queries, hov1] at h2
          omega
        have hMT : TT.MakesAtMost D := by
          intro o
          rw [hTT]
          have h1 := queries_subst P2 (next true) o
          have h2 := hA (ov P2 o)
          simp only [DecisionTree.queries, hov2] at h2
          omega
        have hMF' : TF'.MakesAtMost D := fun o =>
          le_trans (queries_subst P2 TF o) (hMF _)
        have ovP1 : ∀ f : X → Z, f x ≠ z → ov P1 (equalityOracle f) = equalityOracle f := by
          intro f hf; funext q
          by_cases hq : q = (x, z)
          · subst hq; simp [ov, hP1, equalityOracle, hf]
          · simp [ov, hP1, hq]
        have ovP2 : ∀ f : X → Z, f x = z → ov P2 (equalityOracle f) = equalityOracle f := by
          intro f hf; funext q
          by_cases hq : q.1 = x
          · simp only [ov, hP2, hq, if_true, Option.getD_some, equalityOracle, hf]
          · simp [ov, hP2, hq]
        have ovP2u : ∀ (f : X → Z) (u : Z),
            ov P2 (equalityOracle (Function.update f x u)) = ov P2 (equalityOracle f) := by
          intro f u; funext q
          by_cases hq : q.1 = x
          · simp [ov, hP2, hq]
          · simp only [ov, hP2, hq, if_false, Option.getD_none, equalityOracle]
            rw [show q = (q.1, q.2) from rfl, Function.update_of_ne hq]
        set φF : (X → Z) → ℝ := fun f => h (TF.eval (equalityOracle f)) with hφF
        set φT : (X → Z) → ℝ := fun f => h (TT.eval (equalityOracle f)) with hφT
        set φF' : (X → Z) → ℝ := fun f => h (TF'.eval (equalityOracle f)) with hφF'
        have hindT : ∀ f u, φT (Function.update f x u) = φT f := by
          intro f u; simp only [hφT, hTT, eval_subst, ovP2u]
        have hindF' : ∀ f u, φF' (Function.update f x u) = φF' f := by
          intro f u; simp only [hφF', hTF', eval_subst P2 TF, ovP2u]
        have hpt : ∀ f, h ((DecisionTree.node (x, z) next).eval (equalityOracle f)) =
            φF f + (if f x = z then φT f - φF' f else 0) := by
          intro f
          simp only [DecisionTree.eval]
          by_cases hf : f x = z
          · have e1 : equalityOracle f (x, z) = true := by simp [equalityOracle, hf]
            have e2 : φF' f = φF f := by
              simp only [hφF', hφF, hTF', eval_subst P2 TF, ovP2 f hf]
            rw [e1, if_pos hf, e2]
            simp only [hφT, hTT, eval_subst, ovP2 f hf]; ring
          · have e1 : equalityOracle f (x, z) = false := by simp [equalityOracle, hf]
            rw [e1, if_neg hf]
            simp only [hφF, hTF, eval_subst, ovP1 f hf]; ring
        have hsplit : ∀ w' : (X → Z) → ℝ,
            ∑ f, w' f * h ((DecisionTree.node (x, z) next).eval (equalityOracle f)) =
              ∑ f, w' f * φF f + ∑ f, (if f x = z then w' f * φT f else 0) -
                ∑ f, (if f x = z then w' f * φF' f else 0) := by
          intro w'
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hpt f]; split_ifs <;> ring
        rw [hsplit w, hsplit (uw X Z), cond_eq w φT x z hindT, cond_eq w φF' x z hindF',
          cond_eq (uw X Z) φT x z hindT, cond_eq (uw X Z) φF' x z hindF']
        have huw : ∀ φ : (X → Z) → ℝ, ∑ f, uw X Z (Function.update f x z) * φ f =
            ∑ f, uw X Z f * φ f := fun φ => rfl
        rw [huw, huw]
        have IF := ih (k + 1) w hw TF hMF h hh
        have IT := ih k _ (Wk_resample k w hw x z) TT hMT h hh
        have IF' := ih k _ (Wk_resample k w hw x z) TF' hMF' h hh
        try simp only at IT IF'
        set L := (1 / (Fintype.card Z : ℝ)) with hL
        have hL0 : 0 ≤ L := by positivity
        set B := (2 / (Fintype.card Z : ℝ)) with hB
        have hBL : B = 2 * L := by rw [hB, hL]; ring
        have key : (∑ f, w f * φF f + L * ∑ f, w (Function.update f x z) * φT f -
            L * ∑ f, w (Function.update f x z) * φF' f) -
            (∑ f, uw X Z f * φF f + L * ∑ f, uw X Z f * φT f - L * ∑ f, uw X Z f * φF' f) =
            (∑ f, w f * φF f - ∑ f, uw X Z f * φF f) +
            L * (∑ f, w (Function.update f x z) * φT f - ∑ f, uw X Z f * φT f) -
            L * (∑ f, w (Function.update f x z) * φF' f - ∑ f, uw X Z f * φF' f) := by ring
        rw [key]
        calc _ ≤ |∑ f, w f * φF f - ∑ f, uw X Z f * φF f| +
              L * |∑ f, w (Function.update f x z) * φT f - ∑ f, uw X Z f * φT f| +
              L * |∑ f, w (Function.update f x z) * φF' f - ∑ f, uw X Z f * φF' f| := by
              refine le_trans (abs_sub _ _) ?_
              refine add_le_add (le_trans (abs_add_le _ _) ?_) ?_
              · rw [abs_mul, abs_of_nonneg hL0]
              · rw [abs_mul, abs_of_nonneg hL0]
          _ ≤ (D.choose (k + 1) : ℝ) * B ^ (k + 1) + L * ((D.choose k : ℝ) * B ^ k) +
              L * ((D.choose k : ℝ) * B ^ k) := by
              gcongr
          _ = ((D + 1).choose (k + 1) : ℝ) * B ^ (k + 1) := by
              rw [Nat.choose_succ_succ', Nat.cast_add, hBL]; ring

end Weights

theorem map_toReal {α β : Type} [Fintype α] (p : PMF α) (g : α → β) (b : β) :
    ((p.map g) b).toReal = ∑ a, if g a = b then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = b
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

theorem kwise_Wk {X Z : Type} [Fintype X] [Fintype Z] [Nonempty Z] [DecidableEq Z] (k : ℕ)
    (law : PMF (X → Z)) (hF : KWiseUniform k law) : Wk k (fun f => (law f).toReal) := by
  refine ⟨fun f => ENNReal.toReal_nonneg, fun r hr ys hys v => ?_⟩
  have := congrArg (fun p : PMF (Fin r → Z) => (p v).toReal) (hF r hr ys hys)
  rw [map_toReal] at this
  refine Eq.trans ?_ (this.trans ?_)
  · refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : (fun i => f (ys i)) = v <;> simp [h]
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_fin]
  push_cast; rw [one_div, inv_pow]

theorem swap_sum {Y T : Type} [Fintype Y] [Fintype T] [DecidableEq T] (rec : Y → T) (w : Y → ℝ)
    (g : T → ℝ) : ∑ τ, g τ * (∑ f, if rec f = τ then w f else 0) = ∑ f, w f * g (rec f) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]; simp [mul_comm]

theorem half_l1 {T : Type} [Fintype T] (P Q : T → ℝ) (h : ∑ τ, P τ = ∑ τ, Q τ) :
    (1 / 2 : ℝ) * ∑ τ, |P τ - Q τ| =
      ∑ τ, (if Q τ < P τ then (1 : ℝ) else 0) * P τ -
        ∑ τ, (if Q τ < P τ then (1 : ℝ) else 0) * Q τ := by
  have hpt : ∀ τ, |P τ - Q τ| = 2 * ((if Q τ < P τ then (1 : ℝ) else 0) * P τ -
      (if Q τ < P τ then (1 : ℝ) else 0) * Q τ) - (P τ - Q τ) := by
    intro τ
    by_cases hτ : Q τ < P τ
    · rw [if_pos hτ, abs_of_pos (by linarith)]; ring
    · rw [if_neg hτ, abs_of_nonpos (by linarith)]; ring
  rw [Finset.sum_congr rfl (fun τ _ => hpt τ), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, h, ← Finset.sum_sub_distrib]
  ring

end ExactLearningSeparation678.Randomized.L39

open ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.L39

theorem solution {X Z O : Type} [Fintype X] [Fintype Z] [Nonempty Z]
    [DecidableEq Z] [Fintype O] (k D : ℕ) (hk : 1 ≤ k) (law : PMF (X → Z))
    (hF : KWiseUniform k law) (A : QAlgorithms.DecisionTree (X × Z) Bool O)
    (hA : A.MakesAtMost D) :
    tv (equalityLaw D A law) (equalityLaw D A (PMF.uniformOfFintype (X → Z))) ≤
      (D.choose k : ℝ) * (2 / (Fintype.card Z : ℝ)) ^ k := by
  set rec : (X → Z) → Transcript (X × Z) O D := fun f => record D A (equalityOracle f)
    with hrec
  set P : Transcript (X × Z) O D → ℝ := fun τ => ∑ f, if rec f = τ then (law f).toReal else 0
    with hP
  set Q : Transcript (X × Z) O D → ℝ := fun τ => ∑ f, if rec f = τ then uw X Z f else 0
    with hQ
  have eP : ∀ τ, ((equalityLaw D A law) τ).toReal = P τ := fun τ => by
    rw [equalityLaw, map_toReal]
    simp only [hP]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : record D A (equalityOracle f) = τ <;> simp [h, hrec]
  have eQ : ∀ τ, ((equalityLaw D A (PMF.uniformOfFintype (X → Z))) τ).toReal = Q τ := by
    intro τ
    rw [equalityLaw, map_toReal]
    simp only [hQ]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : record D A (equalityOracle f) = τ <;> simp [h, hrec, uw, PMF.uniformOfFintype_apply]
  have hw := kwise_Wk k law hF
  have hsP : ∑ τ, P τ = 1 := by
    have := swap_sum rec (fun f => (law f).toReal) (fun _ => 1)
    simp only [one_mul, mul_one] at this
    rw [this]; exact hw.sum_one
  have hsQ : ∑ τ, Q τ = 1 := by
    have := swap_sum rec (uw X Z) (fun _ => 1)
    simp only [one_mul, mul_one] at this
    rw [this]; exact uw_sum
  unfold tv PureDPQR.tvDist
  simp only [eP, eQ]
  rw [half_l1 P Q (by rw [hsP, hsQ]), swap_sum, swap_sum]
  set g : Transcript (X × Z) O D → ℝ := fun τ => if Q τ < P τ then (1 : ℝ) else 0 with hg
  have hg01 : ∀ τ, 0 ≤ g τ ∧ g τ ≤ 1 := by
    intro τ; simp only [hg]; split_ifs <;> norm_num
  have hcore := core D k (fun f => (law f).toReal) hw (recTree D [] A)
    (fun o => by rw [queries_recTree]; exact hA o) g hg01
  have e : ∀ f, (recTree D [] A).eval (equalityOracle f) = rec f := fun f => by
    rw [hrec]; simp only [record_eq]
  simp only [e] at hcore
  exact le_trans (le_abs_self _) hcore
