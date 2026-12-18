-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:03:50.985152+00:00
-- url     : https://prove2.me/submissions/ca3b55aa-27e4-4658-a5d0-da0f188fd0cd

import Definitions.hex_1a.hex_b9.Def_LindbladQueryOptimal_Simulation_Histories

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open LindbladQueryOptimal.Simulation
attribute [local instance] Classical.propDecidable Classical.decEq

namespace L14

variable {r : ℕ} {s E : Type} [Fintype s] [Fintype E]

def active (j : Fin r) (h : History r 1) : Prop := ∀ k : Fin r, j ≤ k → h k = 0

def one1 : Fin (1 + 1) := ⟨1, by norm_num⟩

lemma pos_jump (j : Fin r) (h : History r 1) (k : Fin 1) (x : s) :
    localPosition (a := s) (e := E) j h (.inl (.inr (k, x))) = .inl (Function.update h j one1, x) := by
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  rfl

lemma pos_inj (j : Fin r) (h : History r 1) (hh : active j h) :
    Function.Injective (localPosition (a := s) (e := E) j h) := by
  intro u v huv
  rcases u with (x | ⟨k, x⟩) | z <;> rcases v with (x' | ⟨k', x'⟩) | z'
  · simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv; rw [huv.2]
  · rw [pos_jump] at huv
    simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv
    have := congrFun huv.1 j
    rw [Function.update_self, hh j le_rfl] at this
    exact absurd this (by decide)
  · simp [localPosition] at huv
  · rw [pos_jump] at huv
    simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv
    have := congrFun huv.1 j
    rw [Function.update_self, hh j le_rfl] at this
    exact absurd this.symm (by decide)
  · rw [pos_jump, pos_jump] at huv
    simp only [Sum.inl.injEq, Prod.mk.injEq] at huv
    have hk : k = k' := Subsingleton.elim _ _
    rw [hk, huv.2]
  · simp [localPosition] at huv
  · simp [localPosition] at huv
  · simp [localPosition] at huv
  · simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at huv; rw [huv.2.2]

lemma pos_disj (j : Fin r) (h1 h2 : History r 1) (hh1 : active j h1) (hh2 : active j h2) (hne : h1 ≠ h2)
    (u v : Sum (LocalPublic 1 s) E) :
    localPosition (a := s) (e := E) j h1 u ≠ localPosition (a := s) (e := E) j h2 v := by
  intro huv
  rcases u with (x | ⟨k, x⟩) | z <;> rcases v with (x' | ⟨k', x'⟩) | z'
  · simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv; exact hne huv.1
  · rw [pos_jump] at huv
    simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv
    have := congrFun huv.1 j
    rw [Function.update_self, hh1 j le_rfl] at this
    exact absurd this (by decide)
  · simp [localPosition] at huv
  · rw [pos_jump] at huv
    simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv
    have := congrFun huv.1 j
    rw [Function.update_self, hh2 j le_rfl] at this
    exact absurd this.symm (by decide)
  · rw [pos_jump, pos_jump] at huv
    simp only [Sum.inl.injEq, Prod.mk.injEq] at huv
    apply hne
    funext i
    by_cases hi : i = j
    · subst hi; rw [hh1 i le_rfl, hh2 i le_rfl]
    · have := congrFun huv.1 i
      rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
  · simp [localPosition] at huv
  · simp [localPosition] at huv
  · simp [localPosition] at huv
  · simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at huv; exact hne huv.2.1

lemma emb_apply (j : Fin r) (h : History r 1) (w : Total r 1 s E) (u : Sum (LocalPublic 1 s) E) :
    localEmbedding (a := s) (e := E) j h w u = if w = localPosition j h u then 1 else 0 := rfl

lemma embH_apply (j : Fin r) (h : History r 1) (u : Sum (LocalPublic 1 s) E) (w : Total r 1 s E) :
    (localEmbedding (a := s) (e := E) j h)ᴴ u w = if w = localPosition j h u then 1 else 0 := by
  rw [Matrix.conjTranspose_apply, emb_apply]
  split_ifs <;> simp

lemma sum_pos_eq (j : Fin r) (h h0 : History r 1) (hh : active j h) (hh0 : active j h0)
    (u'' : Sum (LocalPublic 1 s) E) (f : Sum (LocalPublic 1 s) E → ℂ) :
    (∑ v, f v * (if localPosition (a := s) (e := E) j h0 u'' = localPosition j h v then 1 else 0)) =
      if h = h0 then f u'' else 0 := by
  by_cases hhh : h = h0
  · subst hhh
    rw [if_pos rfl, Finset.sum_eq_single u'']
    · simp
    · intro v _ hv
      rw [if_neg (fun hc => hv ((pos_inj j h hh0 hc).symm)), mul_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · rw [if_neg hhh]
    refine Finset.sum_eq_zero (fun v _ => ?_)
    rw [if_neg (fun hc => pos_disj j h0 h hh0 hh (Ne.symm hhh) u'' v hc), mul_zero]

lemma lifted_col (R : Op (Sum (LocalPublic 1 s) E)) (j : Fin r) (h0 : History r 1) (hh0 : active j h0)
    (w : Total r 1 s E) (u'' : Sum (LocalPublic 1 s) E) :
    liftedRotation R j w (localPosition j h0 u'') =
      ∑ u, (if w = localPosition j h0 u then R u u'' else 0) := by
  unfold liftedRotation
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply]
  have h1 : ∀ h : History r 1, (if (∀ k : Fin r, j ≤ k → h k = 0) then
      localEmbedding (a := s) (e := E) j h * R * (localEmbedding (a := s) (e := E) j h)ᴴ else 0) w (localPosition j h0 u'') =
      if h = h0 then ∑ u, (if w = localPosition j h0 u then R u u'' else 0) else 0 := by
    intro h
    by_cases hh : ∀ k : Fin r, j ≤ k → h k = 0
    · rw [if_pos hh, Matrix.mul_apply]
      simp only [embH_apply]
      rw [sum_pos_eq j h h0 hh hh0 u'' (fun v => (localEmbedding (a := s) (e := E) j h * R : Matrix _ _ ℂ) w v)]
      by_cases hhh : h = h0
      · subst hhh
        rw [if_pos rfl, if_pos rfl, Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [emb_apply]; split_ifs <;> simp
      · rw [if_neg hhh, if_neg hhh]
    · have hne : h ≠ h0 := fun hc => hh (hc ▸ hh0)
      rw [if_neg hh, if_neg hne]; rfl
  have h2 : ∀ h : History r 1, (if (∀ k : Fin r, j ≤ k → h k = 0) then
      localEmbedding (a := s) (e := E) j h * (localEmbedding (a := s) (e := E) j h)ᴴ else 0) w (localPosition j h0 u'') =
      if h = h0 then (if w = localPosition j h0 u'' then 1 else 0) else 0 := by
    intro h
    by_cases hh : ∀ k : Fin r, j ≤ k → h k = 0
    · rw [if_pos hh, Matrix.mul_apply]
      simp only [embH_apply]
      rw [sum_pos_eq j h h0 hh hh0 u'' (fun v => localEmbedding (a := s) (e := E) j h w v)]
      by_cases hhh : h = h0
      · subst hhh
        rw [if_pos rfl, if_pos rfl, emb_apply]
      · rw [if_neg hhh, if_neg hhh]
    · have hne : h ≠ h0 := fun hc => hh (hc ▸ hh0)
      rw [if_neg hh, if_neg hne]; rfl
  rw [Finset.sum_congr rfl (fun h _ => h1 h), Finset.sum_congr rfl (fun h _ => h2 h)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
  ring

lemma lifted_id (R : Op (Sum (LocalPublic 1 s) E)) (j : Fin r) (w w'' : Total r 1 s E)
    (hw : ∀ h : History r 1, active j h → ∀ u, localPosition (a := s) (e := E) j h u ≠ w'') :
    liftedRotation R j w w'' = if w = w'' then 1 else 0 := by
  unfold liftedRotation
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply]
  have hz : ∀ h : History r 1, ∀ u, (localEmbedding (a := s) (e := E) j h)ᴴ u w'' = 0 ∨ ¬ active j h := by
    intro h u
    by_cases hh : active j h
    · left; rw [embH_apply, if_neg (fun hc => hw h hh u hc.symm)]
    · right; exact hh
  have h1 : ∀ h : History r 1, (if (∀ k : Fin r, j ≤ k → h k = 0) then
      localEmbedding (a := s) (e := E) j h * R * (localEmbedding (a := s) (e := E) j h)ᴴ else 0) w w'' = 0 := by
    intro h
    split_ifs with hh
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      rcases hz h u with h0 | h0
      · rw [h0, mul_zero]
      · exact absurd hh h0
    · rfl
  have h2 : ∀ h : History r 1, (if (∀ k : Fin r, j ≤ k → h k = 0) then
      localEmbedding (a := s) (e := E) j h * (localEmbedding (a := s) (e := E) j h)ᴴ else 0) w w'' = 0 := by
    intro h
    split_ifs with hh
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      rcases hz h u with h0 | h0
      · rw [h0, mul_zero]
      · exact absurd hh h0
    · rfl
  rw [Finset.sum_congr rfl (fun h _ => h1 h), Finset.sum_congr rfl (fun h _ => h2 h)]
  simp [Matrix.one_apply]

section Prod

variable {M : Type*} [Monoid M]

def prodFrom (F : ℕ → M) (j₀ : ℕ) : ℕ → M
  | 0 => 1
  | (k+1) => if j₀ ≤ k then F k * prodFrom F j₀ k else 1

lemma prodFrom_self (F : ℕ → M) (j : ℕ) : prodFrom F j j = 1 := by
  cases j with
  | zero => rfl
  | succ k => simp [prodFrom]

lemma prodFrom_succ (F : ℕ → M) (j₀ k : ℕ) (h : j₀ ≤ k) : prodFrom F j₀ (k+1) = F k * prodFrom F j₀ k := by
  simp [prodFrom, h]

lemma prodFrom_split (F : ℕ → M) (j₀ j : ℕ) (h1 : j₀ ≤ j) : ∀ k, j ≤ k → prodFrom F j₀ k = prodFrom F j k * prodFrom F j₀ j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [prodFrom_self, one_mul]
  | succ k hk ih =>
    rw [prodFrom_succ F j₀ k (le_trans h1 hk), prodFrom_succ F j k hk, ih, mul_assoc]

lemma foldl_eq_prodFrom (F : ℕ → M) : ∀ k : ℕ,
    (List.ofFn (fun i : Fin k => F i.val)).foldl (fun acc U => U * acc) 1 = prodFrom F 0 k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, prodFrom_succ F 0 k (Nat.zero_le _)]

end Prod

section Global

def Fop (R : Op (Sum (LocalPublic 1 s) E)) (j : ℕ) : Op (Total r 1 s E) :=
  if h : j < r then liftedRotation R ⟨j, h⟩ else 1

lemma global_eq (R : Op (Sum (LocalPublic 1 s) E)) :
    globalRotation (r := r) R = prodFrom (Fop (r := r) R) 0 r := by
  unfold globalRotation
  rw [← foldl_eq_prodFrom (Fop (r := r) R) r]
  congr 2
  funext i
  simp [Fop, i.isLt]

lemma Fop_priv (R : Op (Sum (LocalPublic 1 s) E)) (j : ℕ) (t : Fin r) (h : History r 1) (z : E)
    (hj : j ≠ t.val) (w : Total r 1 s E) :
    Fop (r := r) R j w (.inr (t, h, z)) = if w = .inr (t, h, z) then 1 else 0 := by
  unfold Fop
  split_ifs with hjr hw hw
  · rw [lifted_id]; rw [if_pos hw]
    intro h0 _ u hc
    rcases u with u | z'
    · simp [localPosition] at hc
      rcases u with x | ⟨k, x⟩ <;> simp at hc
    · simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at hc
      exact hj (by rw [← hc.1])
  · rw [lifted_id]; rw [if_neg hw]
    intro h0 _ u hc
    rcases u with u | z'
    · simp [localPosition] at hc
      rcases u with x | ⟨k, x⟩ <;> simp at hc
    · simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at hc
      exact hj (by rw [← hc.1])
  · rw [hw, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hw]

lemma prod_priv (R : Op (Sum (LocalPublic 1 s) E)) (j₀ : ℕ) (t : Fin r) (h : History r 1) (z : E) :
    ∀ k, j₀ ≤ k → (∀ i, j₀ ≤ i → i < k → i ≠ t.val) → ∀ w : Total r 1 s E,
      prodFrom (Fop (r := r) R) j₀ k w (.inr (t, h, z)) = if w = .inr (t, h, z) then 1 else 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _ w; rw [prodFrom_self, Matrix.one_apply]
  | succ k hk ih =>
    intro hne w
    rw [prodFrom_succ _ _ _ hk, Matrix.mul_apply]
    rw [Finset.sum_congr rfl (fun w'' _ => by rw [ih (fun i h1 h2 => hne i h1 (by omega)) w''])]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Fop_priv R k t h z (hne k hk (by omega)) w

lemma colR_inl (R : Op (Sum (LocalPublic 1 s) E)) (j : Fin r) (h0 : History r 1) (u'' : Sum (LocalPublic 1 s) E)
    (h : History r 1) (x' : s) :
    (∑ u, (if (.inl (h, x') : Total r 1 s E) = localPosition j h0 u then R u u'' else 0)) =
      (if h = h0 then R (.inl (.inl x')) u'' else 0) +
        (if h = Function.update h0 j one1 then R (.inl (.inr (0, x'))) u'' else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have e3 : ∑ z : E, (if (.inl (h, x') : Total r 1 s E) = localPosition j h0 (.inr z) then R (.inr z) u'' else 0) = 0 := by
    refine Finset.sum_eq_zero (fun z _ => ?_)
    simp [localPosition]
  rw [e3, add_zero]
  congr 1
  · by_cases hh : h = h0
    · subst hh
      rw [if_pos rfl, Finset.sum_eq_single x']
      · simp [localPosition]
      · intro b _ hb; simp [localPosition, Ne.symm hb]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [if_neg hh]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      simp [localPosition, hh]
  · rw [Finset.sum_eq_single (0 : Fin 1)]
    · by_cases hh : h = Function.update h0 j one1
      · rw [if_pos hh, Finset.sum_eq_single x']
        · rw [pos_jump, if_pos (by rw [hh])]
        · intro b _ hb
          rw [pos_jump, if_neg]
          intro hc
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hc
          exact hb hc.2.symm
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · rw [if_neg hh]
        refine Finset.sum_eq_zero (fun b _ => ?_)
        rw [pos_jump, if_neg]
        intro hc
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hc
        exact hh hc.1
    · intro k _ hk; exact absurd (Subsingleton.elim k 0) hk
    · intro hc; exact absurd (Finset.mem_univ _) hc

lemma colR_inr (R : Op (Sum (LocalPublic 1 s) E)) (j : Fin r) (h0 : History r 1) (u'' : Sum (LocalPublic 1 s) E)
    (t : Fin r) (h : History r 1) (z : E) :
    (∑ u, (if (.inr (t, h, z) : Total r 1 s E) = localPosition j h0 u then R u u'' else 0)) =
      if t = j ∧ h = h0 then R (.inr z) u'' else 0 := by
  rw [Fintype.sum_sum_type]
  have e1 : ∑ u : LocalPublic 1 s, (if (.inr (t, h, z) : Total r 1 s E) = localPosition j h0 (.inl u) then R (.inl u) u'' else 0) = 0 := by
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rcases u with x | ⟨k, x⟩
    · simp [localPosition]
    · rw [pos_jump]; simp
  rw [e1, zero_add]
  by_cases hc : t = j ∧ h = h0
  · rw [if_pos hc, Finset.sum_eq_single z]
    · rw [if_pos (by rw [hc.1, hc.2]; rfl)]
    · intro b _ hb
      rw [if_neg]
      intro he
      simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at he
      exact hb he.2.2.symm
    · intro he; exact absurd (Finset.mem_univ _) he
  · rw [if_neg hc]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [if_neg]
    intro he
    simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at he
    exact hc ⟨he.1, he.2.1⟩

def pubCol (R : Op (Sum (LocalPublic 1 s) E)) (c : ℂ) (j₀ k : ℕ) (h0 : History r 1) (x : s) :
    Total r 1 s E → ℂ
  | .inl (h, x') => if h = h0 ∧ x' = x then c ^ (k - j₀) else 0
  | .inr (t, h, z) => if h = h0 ∧ j₀ ≤ t.val ∧ t.val < k then c ^ (t.val - j₀) * R (.inr z) (.inl (.inl x)) else 0

lemma prod_pub (R : Op (Sum (LocalPublic 1 s) E)) (c : ℂ)
    (hRa1 : ∀ x : s, R (.inl (.inl x)) (.inl (.inl x)) = c)
    (hRa2 : ∀ x x' : s, x' ≠ x → R (.inl (.inl x')) (.inl (.inl x)) = 0)
    (hRb : ∀ (k : Fin 1) (x x' : s), R (.inl (.inr (k, x'))) (.inl (.inl x)) = 0)
    (j₀ : ℕ) (h0 : History r 1) (hh0 : ∀ i : Fin r, j₀ ≤ i.val → h0 i = 0) (x : s) :
    ∀ k, j₀ ≤ k → k ≤ r → ∀ w : Total r 1 s E,
      prodFrom (Fop (r := r) R) j₀ k w (.inl (h0, x)) = pubCol R c j₀ k h0 x w := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ w
    rw [prodFrom_self, Matrix.one_apply]
    rcases w with ⟨h, x'⟩ | ⟨t, h, z⟩
    · simp only [pubCol, Sum.inl.injEq, Prod.mk.injEq, Nat.sub_self, pow_zero]
    · simp only [pubCol]
      rw [if_neg (by simp), if_neg (by omega)]
  | succ k hk ih =>
    intro hkr w
    have hkr' : k < r := by omega
    rw [prodFrom_succ _ _ _ hk, Matrix.mul_apply]
    rw [Finset.sum_congr rfl (fun w'' _ => by rw [ih (by omega) w''])]
    rw [Fintype.sum_sum_type]
    have hact : active (⟨k, hkr'⟩ : Fin r) h0 := fun i hi => hh0 i (le_trans hk hi)
    have hF : Fop (r := r) R k = liftedRotation R ⟨k, hkr'⟩ := by simp [Fop, hkr']
    -- public part
    have e1 : ∑ p : History r 1 × s, Fop (r := r) R k w (.inl p) * pubCol R c j₀ k h0 x (.inl p) =
        Fop (r := r) R k w (.inl (h0, x)) * c ^ (k - j₀) := by
      rw [Finset.sum_eq_single (h0, x)]
      · simp [pubCol]
      · intro p _ hp
        rcases p with ⟨h, x'⟩
        simp only [pubCol]
        rw [if_neg (fun hc => hp (by rw [hc.1, hc.2])), mul_zero]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    -- private part
    have e2 : ∑ q : Fin r × History r 1 × E, Fop (r := r) R k w (.inr q) * pubCol R c j₀ k h0 x (.inr q) =
        ∑ q : Fin r × History r 1 × E, (if w = .inr q then pubCol R c j₀ k h0 x (.inr q) else 0) := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rcases q with ⟨t, h, z⟩
      by_cases hq : h = h0 ∧ j₀ ≤ t.val ∧ t.val < k
      · rw [Fop_priv R k t h z (by omega) w]
        split_ifs <;> simp
      · simp only [pubCol]
        rw [if_neg hq, mul_zero]
        split_ifs <;> rfl
    rw [e1, e2]
    clear e1 e2
    have hpos : localPosition (a := s) (e := E) (⟨k, hkr'⟩ : Fin r) h0 (.inl (.inl x)) = .inl (h0, x) := rfl
    rw [hF, ← hpos, lifted_col R _ h0 hact w]
    rcases w with ⟨h, x'⟩ | ⟨t, h, z⟩
    · have e3 : ∑ q : Fin r × History r 1 × E, (if (.inl (h, x') : Total r 1 s E) = .inr q then pubCol R c j₀ k h0 x (.inr q) else 0) = 0 :=
        Finset.sum_eq_zero (fun q _ => by simp)
      rw [e3, add_zero, colR_inl, hRb]
      simp only [pubCol]
      have hsub : k + 1 - j₀ = (k - j₀) + 1 := by omega
      rw [hsub, pow_succ]
      by_cases hh : h = h0
      · by_cases hx : x' = x
        · subst hx; simp [hh, hRa1]; ring
        · simp [hh, hx, hRa2 x x' hx]
      · simp [hh]
    · have e3 : ∑ q : Fin r × History r 1 × E, (if (.inr (t, h, z) : Total r 1 s E) = .inr q then pubCol R c j₀ k h0 x (.inr q) else 0) =
          pubCol R c j₀ k h0 x (.inr (t, h, z)) := by
        rw [Finset.sum_eq_single (t, h, z)]
        · simp
        · intro q _ hq; rw [if_neg (fun hc => hq (Sum.inr.inj hc).symm)]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [e3, colR_inr]
      simp only [pubCol]
      by_cases htk : t.val = k
      · have ht : t = ⟨k, hkr'⟩ := Fin.ext htk
        by_cases hh : h = h0
        · rw [if_pos ⟨ht, hh⟩, if_neg (by omega), if_pos ⟨hh, by omega, by omega⟩, htk]
          ring
        · rw [if_neg (fun hc => hh hc.2), if_neg (fun hc => hh hc.1), if_neg (fun hc => hh hc.1)]
          ring
      · have ht : t ≠ ⟨k, hkr'⟩ := fun hc => htk (by rw [hc])
        rw [if_neg (fun hc => ht hc.1), zero_mul, zero_add]
        by_cases hc : h = h0 ∧ j₀ ≤ t.val ∧ t.val < k
        · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, by omega⟩]
        · rw [if_neg hc, if_neg (fun hc' => hc ⟨hc'.1, hc'.2.1, by omega⟩)]

lemma G_col (R : Op (Sum (LocalPublic 1 s) E)) (t' : Fin r) (h' : History r 1)
    (hy : ∀ k : Fin r, t' ≤ k → h' k = 0) (z' : E) (w : Total r 1 s E) :
    globalRotation (r := r) R w (.inr (t', h', z')) =
      ∑ u, R u (.inr z') * prodFrom (Fop (r := r) R) (t'.val + 1) r w (localPosition t' h' u) := by
  rw [global_eq, prodFrom_split _ 0 (t'.val + 1) (Nat.zero_le _) r (by omega),
    prodFrom_succ _ 0 t'.val (Nat.zero_le _), Matrix.mul_apply]
  have hinner : ∀ w1 : Total r 1 s E, (Fop (r := r) R t'.val * prodFrom (Fop (r := r) R) 0 t'.val) w1 (.inr (t', h', z')) =
      ∑ u, (if w1 = localPosition t' h' u then R u (.inr z') else 0) := by
    intro w1
    rw [Matrix.mul_apply]
    rw [Finset.sum_congr rfl (fun w2 _ => by rw [prod_priv R 0 t' h' z' t'.val (Nat.zero_le _) (fun i _ hi => by omega) w2])]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hF : Fop (r := r) R t'.val = liftedRotation R t' := by simp [Fop, t'.isLt]
    rw [hF]
    exact lifted_col R t' h' hy w1 (.inr z')
  rw [Finset.sum_congr rfl (fun w1 _ => by rw [hinner w1])]
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

lemma G_entry (R : Op (Sum (LocalPublic 1 s) E)) (c : ℂ)
    (hRa1 : ∀ x : s, R (.inl (.inl x)) (.inl (.inl x)) = c)
    (hRa2 : ∀ x x' : s, x' ≠ x → R (.inl (.inl x')) (.inl (.inl x)) = 0)
    (hRb : ∀ (k : Fin 1) (x x' : s), R (.inl (.inr (k, x'))) (.inl (.inl x)) = 0)
    (t' : Fin r) (h' : History r 1) (hy : ∀ k : Fin r, t' ≤ k → h' k = 0) (z' : E)
    (t : Fin r) (h : History r 1) (z : E) :
    globalRotation (r := r) R (.inr (t, h, z)) (.inr (t', h', z')) =
      (if t = t' ∧ h = h' then R (.inr z) (.inr z') else 0) +
      (if h = h' ∧ t'.val < t.val then
        ∑ x, R (.inl (.inl x)) (.inr z') * (c ^ (t.val - (t'.val + 1)) * R (.inr z) (.inl (.inl x))) else 0) +
      (if h = Function.update h' t' one1 ∧ t'.val < t.val then
        ∑ x, R (.inl (.inr (0, x))) (.inr z') * (c ^ (t.val - (t'.val + 1)) * R (.inr z) (.inl (.inl x))) else 0) := by
  rw [G_col R t' h' hy z', Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hh'' : ∀ i : Fin r, t'.val + 1 ≤ i.val → Function.update h' t' one1 i = 0 := by
    intro i hi
    have hne : i ≠ t' := fun hc => by rw [hc] at hi; omega
    rw [Function.update_of_ne hne]
    exact hy i (by rw [Fin.le_def]; omega)
  have hh' : ∀ i : Fin r, t'.val + 1 ≤ i.val → h' i = 0 := fun i hi => hy i (by rw [Fin.le_def]; omega)
  -- private part
  have e3 : ∑ z'' : E, R (.inr z'') (.inr z') * prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z))
      (localPosition t' h' (.inr z'')) = if t = t' ∧ h = h' then R (.inr z) (.inr z') else 0 := by
    have : ∀ z'' : E, prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z)) (localPosition t' h' (.inr z'')) =
        if (.inr (t, h, z) : Total r 1 s E) = .inr (t', h', z'') then 1 else 0 :=
      fun z'' => prod_priv R (t'.val + 1) t' h' z'' r (by omega) (fun i hi _ => by omega) _
    simp only [this, mul_ite, mul_one, mul_zero]
    by_cases hc : t = t' ∧ h = h'
    · rw [if_pos hc, Finset.sum_eq_single z]
      · rw [if_pos (by rw [hc.1, hc.2])]
      · intro b _ hb; rw [if_neg (fun he => hb (by simp at he; exact he.2.2.symm))]
      · intro he; exact absurd (Finset.mem_univ _) he
    · rw [if_neg hc]
      exact Finset.sum_eq_zero (fun b _ => by rw [if_neg (fun he => hc (by simp at he; exact ⟨he.1, he.2.1⟩))])
  -- no-jump part
  have e1 : ∑ x : s, R (.inl (.inl x)) (.inr z') * prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z))
      (localPosition t' h' (.inl (.inl x))) =
      if h = h' ∧ t'.val < t.val then
        ∑ x, R (.inl (.inl x)) (.inr z') * (c ^ (t.val - (t'.val + 1)) * R (.inr z) (.inl (.inl x))) else 0 := by
    have : ∀ x : s, prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z)) (localPosition t' h' (.inl (.inl x))) =
        pubCol R c (t'.val + 1) r h' x (.inr (t, h, z)) :=
      fun x => prod_pub R c hRa1 hRa2 hRb (t'.val + 1) h' hh' x r (by omega) le_rfl _
    simp only [this, pubCol]
    by_cases hc : h = h' ∧ t'.val < t.val
    · rw [if_pos hc]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [if_pos ⟨hc.1, by omega, t.isLt⟩]
    · rw [if_neg hc]
      exact Finset.sum_eq_zero (fun x _ => by rw [if_neg (fun hc' => hc ⟨hc'.1, by omega⟩), mul_zero])
  -- jump part
  have e2 : ∑ k : Fin 1, ∑ x : s, R (.inl (.inr (k, x))) (.inr z') * prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z))
      (localPosition t' h' (.inl (.inr (k, x)))) =
      if h = Function.update h' t' one1 ∧ t'.val < t.val then
        ∑ x, R (.inl (.inr (0, x))) (.inr z') * (c ^ (t.val - (t'.val + 1)) * R (.inr z) (.inl (.inl x))) else 0 := by
    rw [Fin.sum_univ_one]
    have : ∀ x : s, prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z)) (localPosition t' h' (.inl (.inr (0, x)))) =
        pubCol R c (t'.val + 1) r (Function.update h' t' one1) x (.inr (t, h, z)) := by
      intro x
      rw [pos_jump]
      exact prod_pub R c hRa1 hRa2 hRb (t'.val + 1) _ hh'' x r (by omega) le_rfl _
    simp only [this, pubCol]
    by_cases hc : h = Function.update h' t' one1 ∧ t'.val < t.val
    · rw [if_pos hc]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [if_pos ⟨hc.1, by omega, t.isLt⟩]
    · rw [if_neg hc]
      exact Finset.sum_eq_zero (fun x _ => by rw [if_neg (fun hc' => hc ⟨hc'.1, by omega⟩), mul_zero])
  rw [e1, e2, e3]
  ring

end Global

section SingleR

variable {a f : Type} [Fintype a] [Fintype f]

def phi : Sum (Sum a a) (Sum f f) → Sum (LocalPublic 1 a) (Sum f f)
  | .inl (.inl z) => .inl (.inl z)
  | .inl (.inr z) => .inl (.inr (0, z))
  | .inr z => .inr z

lemma phi_inj : Function.Injective (phi (a := a) (f := f)) := by
  intro p q hpq
  rcases p with (x | x) | z <;> rcases q with (y | y) | w <;> simp [phi] at hpq ⊢ <;> exact hpq

lemma sI_apply (x : Sum (LocalPublic 1 a) (Sum f f)) (y : Sum (Sum a a) (Sum f f)) :
    singleIdentification (a := a) (e := Sum f f) x y = if x = phi y then 1 else 0 := by
  unfold singleIdentification
  rcases y with (z | z) | z <;> simp only [phi] <;> split_ifs <;> simp_all

lemma sR_apply (Bin Bout : Matrix f a ℂ) (δ : ℝ) (p q : Sum (Sum a a) (Sum f f)) :
    singleRotation Bin Bout δ (phi p) (phi q) = rotation Bin Bout δ p q := by
  unfold singleRotation
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single q]
  · rw [Matrix.conjTranspose_apply, sI_apply, if_pos rfl, star_one, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single p]
    · rw [sI_apply, if_pos rfl, one_mul]
    · intro b _ hb; rw [sI_apply, if_neg (fun hc => hb (phi_inj hc).symm), zero_mul]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · intro b _ hb
    rw [Matrix.conjTranspose_apply, sI_apply, if_neg (fun hc => hb (phi_inj hc).symm), star_zero, mul_zero]
  · intro hc; exact absurd (Finset.mem_univ _) hc

lemma sR_aa (Bin Bout : Matrix f a ℂ) (δ : ℝ) (x x' : a) :
    singleRotation Bin Bout δ (.inl (.inl x')) (.inl (.inl x)) = if x' = x then (Real.sqrt (1 - δ) : ℂ) else 0 := by
  have := sR_apply Bin Bout δ (.inl (.inl x')) (.inl (.inl x))
  simp only [phi] at this
  rw [this]
  simp [LindbladQueryOptimal.Simulation.rotation, Matrix.fromBlocks, Matrix.one_apply]

lemma sR_ba (Bin Bout : Matrix f a ℂ) (δ : ℝ) (k : Fin 1) (x x' : a) :
    singleRotation Bin Bout δ (.inl (.inr (k, x'))) (.inl (.inl x)) = 0 := by
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  have := sR_apply Bin Bout δ (.inl (.inr x')) (.inl (.inl x))
  simp only [phi] at this
  rw [this]
  simp [LindbladQueryOptimal.Simulation.rotation, Matrix.fromBlocks]

lemma sR_ee (Bin Bout : Matrix f a ℂ) (δ : ℝ) (z z' : Sum f f) :
    singleRotation Bin Bout δ (.inr z) (.inr z') =
      ((Complex.I • ((Real.sqrt (1 - δ) : ℂ) • (V0 Bin * (V0 Bin)ᴴ) + 1 - V0 Bin * (V0 Bin)ᴴ - V1 Bout * (V1 Bout)ᴴ)) :
        Matrix (Sum f f) (Sum f f) ℂ) z z' := by
  have := sR_apply Bin Bout δ (.inr z) (.inr z')
  simp only [phi] at this
  rw [this]
  simp [LindbladQueryOptimal.Simulation.rotation, Matrix.fromBlocks]

lemma sR_ae (Bin Bout : Matrix f a ℂ) (δ : ℝ) (x : a) (z' : Sum f f) :
    singleRotation Bin Bout δ (.inl (.inl x)) (.inr z') = (-Complex.I * (Real.sqrt δ : ℂ)) * star (V0 Bin z' x) := by
  have := sR_apply Bin Bout δ (.inl (.inl x)) (.inr z')
  simp only [phi] at this
  rw [this]
  simp [LindbladQueryOptimal.Simulation.rotation, Matrix.fromBlocks, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply]

lemma sR_je (Bin Bout : Matrix f a ℂ) (δ : ℝ) (x : a) (z' : Sum f f) :
    singleRotation Bin Bout δ (.inl (.inr (0, x))) (.inr z') = -Complex.I * star (V1 Bout z' x) := by
  have := sR_apply Bin Bout δ (.inl (.inr x)) (.inr z')
  simp only [phi] at this
  rw [this]
  simp [LindbladQueryOptimal.Simulation.rotation, Matrix.fromBlocks, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply]

lemma sR_ea (Bin Bout : Matrix f a ℂ) (δ : ℝ) (z : Sum f f) (x : a) :
    singleRotation Bin Bout δ (.inr z) (.inl (.inl x)) = (Real.sqrt δ : ℂ) * V0 Bin z x := by
  have := sR_apply Bin Bout δ (.inr z) (.inl (.inl x))
  simp only [phi] at this
  rw [this]
  simp [LindbladQueryOptimal.Simulation.rotation, Matrix.fromBlocks, Matrix.fromCols]

end SingleR

section Key

variable {a f : Type} [Fintype a] [Fintype f]

lemma upd_ne (r : ℕ) (h' : History r 1) (t' : Fin r) (h0 : h' t' = 0) : Function.update h' t' one1 ≠ h' := by
  intro hc
  have := congrFun hc t'
  rw [Function.update_self, h0] at this
  exact absurd this (by decide)

lemma key_entry (r : ℕ) (Bin Bout : Matrix f a ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (x y : Valid r 1 (Sum f f)) :
    globalRotation (r := r) (singleRotation Bin Bout δ) (.inr x.val) (.inr y.val) =
      Complex.I * ((if x = y then (1 : ℂ) else 0) - jumpProjection (singleP Bout) x y -
        singleDeltaR (r := r) Bin δ x y - singleDeltaJ (r := r) Bin Bout δ x y) := by
  obtain ⟨⟨t, h, z⟩, hx⟩ := x
  obtain ⟨⟨t', h', z'⟩, hy⟩ := y
  have hRa1 : ∀ x : a, singleRotation Bin Bout δ (.inl (.inl x)) (.inl (.inl x)) = (Real.sqrt (1 - δ) : ℂ) := by
    intro x; rw [sR_aa, if_pos rfl]
  have hRa2 : ∀ x x' : a, x' ≠ x → singleRotation Bin Bout δ (.inl (.inl x')) (.inl (.inl x)) = 0 := by
    intro x x' hne; rw [sR_aa, if_neg hne]
  have hRb : ∀ (k : Fin 1) (x x' : a), singleRotation Bin Bout δ (.inl (.inr (k, x'))) (.inl (.inl x)) = 0 :=
    fun k x x' => sR_ba Bin Bout δ k x x'
  have hupd_ne := upd_ne r
  show globalRotation (r := r) (singleRotation Bin Bout δ) (.inr (t, h, z)) (.inr (t', h', z')) = _
  rw [G_entry (singleRotation Bin Bout δ) _ hRa1 hRa2 hRb t' h' hy z' t h z]
  have hy0 : h' t' = 0 := hy t' le_rfl
  set E0 := V0 Bin with hE0
  set E1 := V1 Bout with hE1
  set sq := Real.sqrt (1 - δ) with hsq
  have hJP : jumpProjection (singleP Bout) ⟨(t, h, z), hx⟩ ⟨(t', h', z'), hy⟩ =
      if t = t' ∧ h = h' then (E1 * E1ᴴ) z z' else 0 := by
    unfold jumpProjection; rfl
  have hDR : singleDeltaR (r := r) Bin δ ⟨(t, h, z), hx⟩ ⟨(t', h', z'), hy⟩ =
      if h = h' then (if t = t' then (1 - (sq : ℂ)) * (E0 * E0ᴴ) z z'
        else if t' < t then ((δ * sq ^ (t.val - t'.val - 1) : ℝ) : ℂ) * (E0 * E0ᴴ) z z' else 0) else 0 := by
    unfold singleDeltaR; rfl
  have hDJ : singleDeltaJ (r := r) Bin Bout δ ⟨(t, h, z), hx⟩ ⟨(t', h', z'), hy⟩ =
      if addsJump t t' h h' then ((Real.sqrt δ * sq ^ (t.val - t'.val - 1) : ℝ) : ℂ) * (E0 * E1ᴴ) z z' else 0 := by
    unfold singleDeltaJ; rfl
  have h1 : (if (⟨(t, h, z), hx⟩ : Valid r 1 (Sum f f)) = ⟨(t', h', z'), hy⟩ then (1 : ℂ) else 0) =
      if t = t' ∧ h = h' ∧ z = z' then 1 else 0 := by
    by_cases hc : t = t' ∧ h = h' ∧ z = z'
    · rw [if_pos hc, if_pos]; obtain ⟨rfl, rfl, rfl⟩ := hc; rfl
    · rw [if_neg hc, if_neg]; intro he; apply hc
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at he; exact he
  rw [hJP, hDR, hDJ, h1]
  have eR_ee : singleRotation Bin Bout δ (.inr z) (.inr z') = Complex.I * ((sq : ℂ) * (E0 * E0ᴴ) z z' + (if z = z' then 1 else 0) -
      (E0 * E0ᴴ) z z' - (E1 * E1ᴴ) z z') := by
    rw [sR_ee]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    rfl
  have eR_ae : ∀ x : a, singleRotation Bin Bout δ (.inl (.inl x)) (.inr z') = (-Complex.I * (Real.sqrt δ : ℂ)) * star (E0 z' x) := by
    intro x; rw [sR_ae]
  have eR_je : ∀ x : a, singleRotation Bin Bout δ (.inl (.inr (0, x))) (.inr z') = -Complex.I * star (E1 z' x) := by
    intro x; rw [sR_je]
  have eR_ea : ∀ x : a, singleRotation Bin Bout δ (.inr z) (.inl (.inl x)) = (Real.sqrt δ : ℂ) * E0 z x := by
    intro x; rw [sR_ea]
  have hsqδ : (Real.sqrt δ : ℂ) * (Real.sqrt δ : ℂ) = (δ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hδ]
  have hP0 : (E0 * E0ᴴ) z z' = ∑ x, E0 z x * star (E0 z' x) := by
    rw [Matrix.mul_apply]; rfl
  have hQ : (E0 * E1ᴴ) z z' = ∑ x, E0 z x * star (E1 z' x) := by
    rw [Matrix.mul_apply]; rfl
  by_cases cA : t = t' ∧ h = h'
  · obtain ⟨rfl, rfl⟩ := cA
    have c1 : t = t ∧ h = h := ⟨rfl, rfl⟩
    have nB : ¬ (h = h ∧ t.val < t.val) := fun hc => lt_irrefl _ hc.2
    have nC : ¬ (h = Function.update h t one1 ∧ t.val < t.val) := fun hc => lt_irrefl _ hc.2
    have nJ : ¬ addsJump t t h h := fun hc => lt_irrefl _ hc.1
    simp only [eR_ee, true_and, and_self, lt_self_iff_false, and_false, if_true, if_false, if_neg nJ, if_neg nC]
    split_ifs <;> ring
  have nA3 : ¬ (t = t' ∧ h = h' ∧ z = z') := fun hc => cA ⟨hc.1, hc.2.1⟩
  by_cases cB : h = h' ∧ t'.val < t.val
  · obtain ⟨rfl, hlt⟩ := cB
    have ht : t ≠ t' := fun hc => by rw [hc] at hlt; exact lt_irrefl _ hlt
    have ht' : t' < t := Fin.lt_def.mpr hlt
    have c2 : h = h ∧ t'.val < t.val := ⟨rfl, hlt⟩
    have nC : ¬ (h = Function.update h t' one1 ∧ t'.val < t.val) := fun hc => hupd_ne h t' hy0 hc.1.symm
    have nJ : ¬ addsJump t t' h h := fun hc => hc.2.1 hy0
    have n13 : ¬ (t = t' ∧ z = z') := fun hc => ht hc.1
    simp only [true_and, and_true, if_true, if_false, if_neg ht, if_pos hlt, if_neg nC, if_neg nJ, if_pos ht', if_neg n13,
      eR_ae, eR_ea]
    rw [hP0]
    have hexp : t.val - (t'.val + 1) = t.val - t'.val - 1 := by omega
    rw [hexp]
    push_cast
    simp only [zero_add, add_zero, zero_sub, sub_zero]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    linear_combination (-(Complex.I * (sq : ℂ) ^ (t.val - t'.val - 1) * E0 z x * star (E0 z' x))) * hsqδ
  by_cases cC : h = Function.update h' t' one1 ∧ t'.val < t.val
  · obtain ⟨rfl, hlt⟩ := cC
    have ht : t ≠ t' := fun hc => by rw [hc] at hlt; exact lt_irrefl _ hlt
    have hne : Function.update h' t' one1 ≠ h' := hupd_ne h' t' hy0
    have c3 : Function.update h' t' one1 = Function.update h' t' one1 ∧ t'.val < t.val := ⟨rfl, hlt⟩
    have hJ : addsJump t t' (Function.update h' t' one1) h' := by
      refine ⟨Fin.lt_def.mpr hlt, ?_, ?_⟩
      · rw [Function.update_self]; decide
      · intro k hk; rw [Function.update_of_ne hk]
    simp only [true_and, if_true, if_neg cA, if_neg cB, if_pos hlt, if_neg nA3, if_neg hne, if_pos hJ, eR_je, eR_ea]
    rw [hQ]
    have hexp : t.val - (t'.val + 1) = t.val - t'.val - 1 := by omega
    rw [hexp]
    push_cast
    simp only [zero_add, add_zero, zero_sub, sub_zero]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  -- remaining case: everything vanishes
  have nJ : ¬ addsJump t t' h h' := by
    intro hc
    apply cC
    refine ⟨?_, Fin.lt_def.mp hc.1⟩
    funext k
    by_cases hk : k = t'
    · subst hk
      rw [Function.update_self]
      have h2 := hc.2.1
      apply Fin.ext
      have : (h k).val < 2 := (h k).isLt
      have h3 : (h k).val ≠ 0 := fun h0 => h2 (Fin.ext h0)
      show (h k).val = 1
      omega
    · rw [Function.update_of_ne hk]; exact hc.2.2 k hk
  have nDR : (if h = h' then (if t = t' then (1 - (sq : ℂ)) * (E0 * E0ᴴ) z z'
        else if t' < t then ((δ * sq ^ (t.val - t'.val - 1) : ℝ) : ℂ) * (E0 * E0ᴴ) z z' else 0) else 0) = 0 := by
    by_cases hh : h = h'
    · rw [if_pos hh, if_neg (fun hc => cA ⟨hc, hh⟩), if_neg (fun hc => cB ⟨hh, Fin.lt_def.mp hc⟩)]
    · rw [if_neg hh]
  rw [nDR]
  simp only [if_neg cA, if_neg cB, if_neg cC, if_neg nA3, if_neg nJ]
  ring

end Key

end L14

open L14 in
theorem solution (n a r : ℕ) (hr : 0 < r) (ha : n ≤ a) (L : Op (Bits n)) (α : ℝ) (O : Op (Bits a))
    (hA : exactAccess L α O (padding n a) (padding n a)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :

    let R := singleRotation (padding n a) (padding n a) δ
    let P := singleP (padding n a)
    let U := restrictedOracle (r := r) (m := 1) (oracleLift O)
    let A := privateRotation (r := r) R
    (∀ (x : Private r 1 (Sum (Bits a) (Bits a))) (y : Valid r 1 (Sum (Bits a) (Bits a))),
      ¬ valid x → globalRotation R (.inr x) (.inr y.val) = 0) ∧
    (∀ (x : Private r 1 (Sum (Bits a) (Bits a))) (y : Valid r 1 (Sum (Bits a) (Bits a))),
      ¬ valid x → globalOracle (oracleLift O) x y.val = 0) ∧
    A * U = (Complex.I • (1 - jumpProjection P - singleDeltaR (r := r) (padding n a) δ - singleDeltaJ (r := r) (padding n a) (padding n a) δ)) * U ∧
    A * U = (Complex.I • (1 - jumpProjection P)) * U -
      (Complex.I • (singleDeltaR (r := r) (padding n a) δ + singleDeltaJ (r := r) (padding n a) (padding n a) δ)) * U := by
  intro R P U A
  set Bin := padding n a with hBin
  have hRa1 : ∀ x : Bits n, R (.inl (.inl x)) (.inl (.inl x)) = (Real.sqrt (1 - δ) : ℂ) := by
    intro x; show singleRotation Bin Bin δ _ _ = _; rw [sR_aa, if_pos rfl]
  have hRa2 : ∀ x x' : Bits n, x' ≠ x → R (.inl (.inl x')) (.inl (.inl x)) = 0 := by
    intro x x' hne; show singleRotation Bin Bin δ _ _ = _; rw [sR_aa, if_neg hne]
  have hRb : ∀ (k : Fin 1) (x x' : Bits n), R (.inl (.inr (k, x'))) (.inl (.inl x)) = 0 :=
    fun k x x' => sR_ba Bin Bin δ k x x'
  have hupd_ne : ∀ (h' : History r 1) (t' : Fin r), h' t' = 0 → Function.update h' t' one1 ≠ h' := by
    intro h' t' h0 hc
    have := congrFun hc t'
    rw [Function.update_self, h0] at this
    exact absurd this (by decide)
  -- claim 1
  have claim1 : ∀ (x : Private r 1 (Sum (Bits a) (Bits a))) (y : Valid r 1 (Sum (Bits a) (Bits a))),
      ¬ valid x → globalRotation R (.inr x) (.inr y.val) = 0 := by
    intro x y hx
    obtain ⟨t, h, z⟩ := x
    obtain ⟨⟨t', h', z'⟩, hy⟩ := y
    simp only
    rw [G_entry R _ hRa1 hRa2 hRb t' h' hy z' t h z]
    have c1 : ¬ (t = t' ∧ h = h') := by
      rintro ⟨rfl, rfl⟩; exact hx hy
    have c2 : ¬ (h = h' ∧ t'.val < t.val) := by
      rintro ⟨rfl, hlt⟩
      apply hx
      intro k hk
      exact hy k (le_trans (le_of_lt (Fin.lt_def.mpr hlt)) hk)
    have c3 : ¬ (h = Function.update h' t' one1 ∧ t'.val < t.val) := by
      rintro ⟨rfl, hlt⟩
      apply hx
      intro k hk
      have hne : k ≠ t' := fun hc => by rw [hc] at hk; exact absurd hk (not_le.mpr (Fin.lt_def.mpr hlt))
      show Function.update h' t' one1 k = 0
      rw [Function.update_of_ne hne]
      exact hy k (le_trans (le_of_lt (Fin.lt_def.mpr hlt)) hk)
    rw [if_neg c1, if_neg c2, if_neg c3]; ring
  -- claim 2
  have claim2 : ∀ (x : Private r 1 (Sum (Bits a) (Bits a))) (y : Valid r 1 (Sum (Bits a) (Bits a))),
      ¬ valid x → globalOracle (oracleLift O) x y.val = 0 := by
    intro x y hx
    unfold globalOracle
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hx
    intro k hk
    rw [h2]
    exact y.property k (h1 ▸ hk)
  -- key identity
  have hkey : A = Complex.I • (1 - jumpProjection P - singleDeltaR (r := r) (padding n a) δ -
      singleDeltaJ (r := r) (padding n a) (padding n a) δ) := by
    ext x y
    show globalRotation R (.inr x.val) (.inr y.val) = _
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, smul_eq_mul]
    rw [key_entry r Bin Bin δ hδ x y]
    by_cases hxy : x = y
    · rw [if_pos hxy, hxy, Matrix.one_apply_eq]
    · rw [if_neg hxy, Matrix.one_apply_ne hxy]
  refine ⟨claim1, claim2, by rw [hkey], ?_⟩
  rw [hkey]
  simp only [smul_sub, smul_add, Matrix.sub_mul, Matrix.add_mul]
  abel
