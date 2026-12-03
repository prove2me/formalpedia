-- Prove2me | solution 1 for MPCRO.ka_attack
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T01:27:14.415292+00:00
-- url     : https://prove2.me/submissions/dfb46b6c-e01d-40f8-a667-d31a462404c1

import Theorems.hex_1d.hex_e5.Thm_KAQROM_lemma_5_10

open KAQROM

namespace MPCROKAAux

open Classical

noncomputable def ev {α : Type} (ν : α →₀ ℝ) (F : α → Prop) : ℝ :=
  ν.sum (fun c v => if F c then v else 0)

lemma ev_add {α : Type} (ν ν' : α →₀ ℝ) (F : α → Prop) : ev (ν + ν') F = ev ν F + ev ν' F := by
  unfold ev
  rw [Finsupp.sum_add_index']
  · intro c; simp
  · intro c a b; (try beta_reduce); split_ifs <;> simp

lemma ev_sub {α : Type} (ν ν' : α →₀ ℝ) (F : α → Prop) : ev (ν - ν') F = ev ν F - ev ν' F := by
  unfold ev
  rw [Finsupp.sum_sub_index]
  intro c a b; (try beta_reduce); split_ifs <;> simp

lemma ev_smul {α : Type} (r : ℝ) (ν : α →₀ ℝ) (F : α → Prop) : ev (r • ν) F = r * ev ν F := by
  unfold ev
  rw [Finsupp.sum_smul_index', Finsupp.mul_sum]
  · apply Finset.sum_congr rfl; intro c _; (try beta_reduce); split_ifs <;> simp
  · intro c; simp

lemma ev_zero {α : Type} (F : α → Prop) : ev (0 : α →₀ ℝ) F = 0 := by
  unfold ev; simp

lemma ev_single {α : Type} (a : α) (r : ℝ) (F : α → Prop) :
    ev (Finsupp.single a r) F = if F a then r else 0 := by
  unfold ev
  rw [Finsupp.sum_single_index]; simp

lemma ev_finset_sum {α ι : Type} (s : Finset ι) (f : ι → α →₀ ℝ) (F : α → Prop) :
    ev (∑ i ∈ s, f i) F = ∑ i ∈ s, ev (f i) F := by
  induction s using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ev_add, ih]

lemma ev_map {α β : Type} (ν : α →₀ ℝ) (f : α → β) (F : β → Prop) :
    ev (ν.sum (fun c v => Finsupp.single (f c) v)) F = ev ν (fun c => F (f c)) := by
  show ev (∑ c ∈ ν.support, Finsupp.single (f c) (ν c)) F = _
  rw [ev_finset_sum]
  simp only [ev_single]
  unfold ev Finsupp.sum
  rfl

lemma ev_nonneg {α : Type} (ν : α →₀ ℝ) (hν : ∀ c, 0 ≤ ν c) (F : α → Prop) : 0 ≤ ev ν F := by
  unfold ev Finsupp.sum
  exact Finset.sum_nonneg fun c _ => by (try beta_reduce); split_ifs <;> simp [hν c]

lemma ev_le_mass {α : Type} (ν : α →₀ ℝ) (hν : ∀ c, 0 ≤ ν c) (F : α → Prop) :
    ev ν F ≤ ev ν (fun _ => True) := by
  unfold ev Finsupp.sum
  exact Finset.sum_le_sum fun c _ => by (try beta_reduce); split_ifs <;> simp [hν c]

lemma map_apply_nonneg {α β : Type} (ν : α →₀ ℝ) (hν : ∀ c, 0 ≤ ν c) (f : α → β) (b : β) :
    0 ≤ (ν.sum (fun c v => Finsupp.single (f c) v)) b := by
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  exact Finset.sum_nonneg fun c _ => by
    show 0 ≤ (Finsupp.single (f c) (ν c)) b
    rw [Finsupp.single_apply]; (try beta_reduce); split_ifs <;> simp [hν c]

lemma ev_half {α : Type} (d : α →₀ ℝ) (hd : ev d (fun _ => True) = 0) (F : α → Prop) :
    ev d F ≤ (1 / 2 : ℝ) * d.sum (fun _ v => |v|) := by
  unfold ev Finsupp.sum at *
  simp only [if_true] at hd
  have h1 := Finset.sum_filter_add_sum_filter_not d.support F (fun c => d c)
  have h2 := Finset.sum_filter_add_sum_filter_not d.support F (fun c => |d c|)
  rw [← Finset.sum_filter]
  have h3 : |∑ c ∈ d.support.filter F, d c| ≤ ∑ c ∈ d.support.filter F, |d c| :=
    Finset.abs_sum_le_sum_abs _ _
  have h4 : |∑ c ∈ d.support.filter (fun c => ¬ F c), d c| ≤
      ∑ c ∈ d.support.filter (fun c => ¬ F c), |d c| := Finset.abs_sum_le_sum_abs _ _
  have h5 := neg_abs_le (∑ c ∈ d.support.filter (fun c => ¬ F c), d c)
  have h6 := le_abs_self (∑ c ∈ d.support.filter F, d c)
  linarith

lemma ev_prod {α β : Type} (μ : α →₀ ℝ) (ν : β →₀ ℝ) (F : α × β → Prop) :
    ev (prodDist μ ν) F = μ.sum (fun a x => ν.sum (fun b y => if F (a, b) then x * y else 0)) := by
  unfold prodDist
  conv_lhs => unfold Finsupp.sum
  rw [ev_finset_sum]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl; intro a _
  rw [ev_finset_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [ev_single]

/-- The best guess: Alice's output on the `μA`-support point maximizing Bob's agreement mass. -/
noncomputable def best {α β V : Type} (d : V) (μA : α →₀ ℝ) (μB : β →₀ ℝ) (fA : α → V)
    (fB : β → V) : V :=
  if h : μA.support.Nonempty then
    fA (Classical.choose (Finset.exists_max_image μA.support
      (fun a => ev μB (fun b => fA a = fB b)) h))
  else d

lemma best_spec {α β V : Type} (d : V) (μA : α →₀ ℝ) (μB : β →₀ ℝ) (fA : α → V)
    (fB : β → V) (h : μA.support.Nonempty) (a : α) (ha : a ∈ μA.support) :
    ev μB (fun b => fA a = fB b) ≤ ev μB (fun b => best d μA μB fA fB = fB b) := by
  unfold best
  rw [dif_pos h]
  exact (Classical.choose_spec (Finset.exists_max_image μA.support
      (fun a => ev μB (fun b => fA a = fB b)) h)).2 a ha

/-- The core inequality: guessing Bob's most likely output given the leakage is as good as
Alice's output, up to the distance of the joint view from the product of its marginals. -/
lemma core {α β V : Type} (d : V) (ν : (α × β) →₀ ℝ) (hν : ∀ c, 0 ≤ ν c)
    (hm : ev ν (fun _ => True) = 1) (fA : α → V) (fB : β → V) :
    ev ν (fun c => fA c.1 = fB c.2) -
        ev (ν.sum (fun c v => Finsupp.single c.2 v))
          (fun b => best d (ν.sum (fun c v => Finsupp.single c.1 v))
            (ν.sum (fun c v => Finsupp.single c.2 v)) fA fB = fB b) ≤
      tvDist ν (prodDist (ν.sum (fun c v => Finsupp.single c.1 v))
        (ν.sum (fun c v => Finsupp.single c.2 v))) ∧
    ev ν (fun c => fA c.1 = fB c.2) -
        ev (ν.sum (fun c v => Finsupp.single c.2 v))
          (fun b => best d (ν.sum (fun c v => Finsupp.single c.1 v))
            (ν.sum (fun c v => Finsupp.single c.2 v)) fA fB = fB b) ≤ 1 := by
  set μA := ν.sum (fun c v => Finsupp.single c.1 v) with hμA
  set μB := ν.sum (fun c v => Finsupp.single c.2 v) with hμB
  set v := best d μA μB fA fB
  have hA0 : ∀ a, 0 ≤ μA a := fun a => map_apply_nonneg ν hν _ a
  have hB0 : ∀ b, 0 ≤ μB b := fun b => map_apply_nonneg ν hν _ b
  have hmA : ev μA (fun _ => True) = 1 := by rw [hμA, ev_map]; exact hm
  have hmB : ev μB (fun _ => True) = 1 := by rw [hμB, ev_map]; exact hm
  have hGB : 0 ≤ ev μB (fun b => v = fB b) := ev_nonneg μB hB0 _
  refine ⟨?_, ?_⟩
  swap
  · have := ev_le_mass ν hν (fun c => fA c.1 = fB c.2)
    linarith
  have hsupp : μA.support.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have : ev μA (fun _ => True) = 0 := by unfold ev Finsupp.sum; rw [hc]; simp
    linarith
  -- the product term
  have hprod : ev (prodDist μA μB) (fun c => fA c.1 = fB c.2) ≤ ev μB (fun b => v = fB b) := by
    rw [ev_prod]
    have : ∀ a, μB.sum (fun b y => if fA (a, b).1 = fB (a, b).2 then μA a * y else 0) =
        μA a * ev μB (fun b => fA a = fB b) := by
      intro a; unfold ev; rw [Finsupp.mul_sum]
      apply Finset.sum_congr rfl; intro b _; (try beta_reduce); split_ifs <;> simp
    unfold Finsupp.sum
    simp_rw [Finsupp.sum] at this
    simp_rw [this]
    calc ∑ a ∈ μA.support, μA a * ev μB (fun b => fA a = fB b)
        ≤ ∑ a ∈ μA.support, μA a * ev μB (fun b => v = fB b) :=
          Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (best_spec d μA μB fA fB hsupp a ha) (hA0 a)
      _ = ev μA (fun _ => True) * ev μB (fun b => v = fB b) := by
          unfold ev Finsupp.sum; simp only [if_true]; rw [Finset.sum_mul]
      _ = ev μB (fun b => v = fB b) := by rw [hmA, one_mul]
  have hmP : ev (prodDist μA μB) (fun _ => True) = 1 := by
    have hA1 : ∑ a ∈ μA.support, μA a = 1 := by unfold ev Finsupp.sum at hmA; simpa using hmA
    have hB1 : ∑ b ∈ μB.support, μB b = 1 := by unfold ev Finsupp.sum at hmB; simpa using hmB
    rw [ev_prod]; unfold Finsupp.sum
    simp only [if_true, ← Finset.mul_sum, hB1, mul_one, hA1]
  have hd : ev (ν - prodDist μA μB) (fun _ => True) = 0 := by rw [ev_sub, hm, hmP]; ring
  have := ev_half _ hd (fun c => fA c.1 = fB c.2)
  rw [ev_sub] at this
  unfold tvDist
  linarith

open Classical

lemma tower {Ω K : Type} [Fintype Ω] [DecidableEq K] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (k : Ω → K)
    (F : Ω → Prop) [DecidablePred F] :
    ∑ x, (if F x then w x else 0) =
      ∑ x, w x * ((∑ y, if k y = k x then w y else 0)⁻¹ *
        ∑ y, if k y = k x ∧ F y then w y else 0) := by
  set p : K → ℝ := fun κ => ∑ y, if k y = κ then w y else 0 with hp
  have hpk : ∀ y, w y ≤ p (k y) := by
    intro y
    have := Finset.single_le_sum (f := fun z => if k z = k y then w z else 0)
      (fun z _ => by beta_reduce; split_ifs <;> simp [hw z]) (Finset.mem_univ y)
    simpa [hp] using this
  symm
  calc ∑ x, w x * ((p (k x))⁻¹ * ∑ y, if k y = k x ∧ F y then w y else 0)
      = ∑ x, ∑ y, (if k y = k x ∧ F y then w x * (p (k x))⁻¹ * w y else 0) := by
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        split_ifs <;> ring
    _ = ∑ y, ∑ x, (if k y = k x ∧ F y then w x * (p (k x))⁻¹ * w y else 0) := Finset.sum_comm
    _ = ∑ y, (if F y then w y * (p (k y) * (p (k y))⁻¹) else 0) := by
        apply Finset.sum_congr rfl; intro y _
        by_cases hF : F y
        · simp only [hF, and_true, if_true]
          rw [hp]; beta_reduce
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          by_cases hk : k y = k x
          · rw [if_pos hk, if_pos hk.symm, hk]; ring
          · rw [if_neg hk, if_neg (Ne.symm hk)]; ring
        · simp [hF]
    _ = ∑ y, (if F y then w y else 0) := by
        apply Finset.sum_congr rfl; intro y _
        split_ifs
        · rcases (hw y).lt_or_eq with h | h
          · rw [mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le h (hpk y))), mul_one]
          · rw [← h]; ring
        · rfl

/-! ### Truncating a query tree -/

section Trunc

variable {M X : Type} {ℓ : ℕ}

def runT (L : QueryTree M X ℓ) (n : ℕ) (H : Oracle X ℓ) (m : M) : Transcript X ℓ :=
  ({ depth := n, next := L.next } : QueryTree M X ℓ).learned H m

def stepT (L : QueryTree M X ℓ) (H : Oracle X ℓ) (m : M) (t : Transcript X ℓ) : Transcript X ℓ :=
  match L.next m t with
  | some x => t ++ [(x, H x)]
  | none => t

lemma runT_succ (L : QueryTree M X ℓ) (n : ℕ) (H : Oracle X ℓ) (m : M) :
    runT L (n + 1) H m = stepT L H m (runT L n H m) := by
  unfold runT QueryTree.learned
  rw [List.range_succ, List.foldl_append]
  rfl

lemma runT_zero (L : QueryTree M X ℓ) (H : Oracle X ℓ) (m : M) : runT L 0 H m = [] := rfl

lemma stepT_cases (L : QueryTree M X ℓ) (H : Oracle X ℓ) (m : M) (t : Transcript X ℓ) :
    stepT L H m t = t ∨ (stepT L H m t).length = t.length + 1 := by
  unfold stepT
  cases L.next m t with
  | none => left; rfl
  | some x => right; simp

lemma runT_stuck (L : QueryTree M X ℓ) (H : Oracle X ℓ) (m : M) (n : ℕ)
    (h : stepT L H m (runT L n H m) = runT L n H m) (j : ℕ) :
    runT L (n + j) H m = runT L n H m := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, runT_succ, ih, h]

lemma runT_mono (L : QueryTree M X ℓ) (H : Oracle X ℓ) (m : M) (n j : ℕ) :
    (runT L n H m).length ≤ (runT L (n + j) H m).length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, runT_succ]
    rcases stepT_cases L H m (runT L (n + j) H m) with h | h <;> rw [h] <;> omega

lemma runT_dich (L : QueryTree M X ℓ) (H : Oracle X ℓ) (m : M) (n : ℕ) :
    (runT L n H m).length = n ∨ stepT L H m (runT L n H m) = runT L n H m := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [runT_succ]
    rcases ih with h | h
    · rcases stepT_cases L H m (runT L n H m) with h' | h'
      · right; rw [h']; exact h'
      · left; rw [h', h]
    · right; rw [h, h]

lemma learned_eq_runT (L : QueryTree M X ℓ) (H : Oracle X ℓ) (m : M) :
    L.learned H m = runT L L.depth H m := rfl

lemma trunc_learned (L : QueryTree M X ℓ) (K : ℕ) (H : Oracle X ℓ) (m : M)
    (hK : (L.learned H m).length ≤ K) :
    ({ depth := min K L.depth, next := L.next } : QueryTree M X ℓ).learned H m =
      L.learned H m := by
  change runT L (min K L.depth) H m = runT L L.depth H m
  rw [learned_eq_runT] at hK
  rcases le_total L.depth K with hD | hD
  · rw [min_eq_right hD]
  · rw [min_eq_left hD]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hD
    rw [hj] at hK ⊢
    rcases runT_dich L H m K with h | h
    · rcases stepT_cases L H m (runT L K H m) with h' | h'
      · rw [runT_stuck L H m K h' j]
      · cases j with
        | zero => rfl
        | succ j =>
          exfalso
          have := runT_mono L H m (K + 1) j
          rw [runT_succ, h', h, show K + 1 + j = K + (j + 1) by omega] at this
          omega
    · rw [runT_stuck L H m K h j]

end Trunc
/-! ### Protocol-specific facts -/

section Proto

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}

lemma weight_nonneg (P : ClassicalProtocol X ℓ Msg) (rA : P.RndA) (rB : P.RndB) :
    0 ≤ P.weight rA rB := by
  unfold ClassicalProtocol.weight
  have := P.pA_nonneg rA; have := P.pB_nonneg rB
  positivity

lemma weight_sum (P : ClassicalProtocol X ℓ Msg) :
    ∑ _H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB, P.weight rA rB = 1 := by
  unfold ClassicalProtocol.weight
  have h1 : ∀ rA : P.RndA, ∑ rB : P.RndB,
      (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * P.pA rA * P.pB rB =
        (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * P.pA rA := by
    intro rA; rw [← Finset.mul_sum, P.pB_sum, mul_one]
  simp only [h1]
  rw [← Finset.mul_sum, P.pA_sum, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card (Oracle X ℓ) := by exact_mod_cast Fintype.card_pos
  field_simp

lemma tri (P : ClassicalProtocol X ℓ Msg) (f : Oracle X ℓ → P.RndA → P.RndB → ℝ) :
    ∑ H, ∑ rA, ∑ rB, f H rA rB = ∑ x : Oracle X ℓ × P.RndA × P.RndB, f x.1 x.2.1 x.2.2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro H _
  rw [Fintype.sum_prod_type]

lemma ev_muAB (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ) (m : List Msg)
    (h : PartialOracle X ℓ)
    (F : (P.RndA × Transcript X ℓ) × (P.RndB × Transcript X ℓ) → Prop) :
    ev (P.muAB L m h) F = (P.probMH L m h)⁻¹ * ∑ H, ∑ rA, ∑ rB,
      if (P.exec H rA rB).1 = m ∧ L.output H m = h ∧
          F ((rA, (P.exec H rA rB).2.1), (rB, (P.exec H rA rB).2.2))
      then P.weight rA rB else 0 := by
  unfold ClassicalProtocol.muAB
  rw [ev_smul]
  congr 1
  rw [ev_finset_sum]
  apply Finset.sum_congr rfl; intro H _
  rw [ev_finset_sum]
  apply Finset.sum_congr rfl; intro rA _
  rw [ev_finset_sum]
  apply Finset.sum_congr rfl; intro rB _
  by_cases h1 : (P.exec H rA rB).1 = m ∧ L.output H m = h
  · rw [if_pos h1, ev_single]
    by_cases h2 : F ((rA, (P.exec H rA rB).2.1), (rB, (P.exec H rA rB).2.2))
    · rw [if_pos h2, if_pos ⟨h1.1, h1.2, h2⟩]
    · rw [if_neg h2, if_neg (fun h3 => h2 h3.2.2)]
  · rw [if_neg h1, ev_zero, if_neg (fun h3 => h1 ⟨h3.1, h3.2.1⟩)]

lemma probMH_nonneg (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ)
    (m : List Msg) (h : PartialOracle X ℓ) : 0 ≤ P.probMH L m h := by
  unfold ClassicalProtocol.probMH
  exact Finset.sum_nonneg fun H _ => Finset.sum_nonneg fun rA _ => Finset.sum_nonneg fun rB _ => by
    split_ifs
    · exact weight_nonneg P rA rB
    · rfl

lemma ev_eq_apply {α : Type} (ν : α →₀ ℝ) (c : α) : ν c = ev ν (fun c' => c' = c) := by
  unfold ev Finsupp.sum
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact Finsupp.notMem_support_iff.mp h

lemma muAB_nonneg (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ)
    (m : List Msg) (h : PartialOracle X ℓ) (c) : 0 ≤ P.muAB L m h c := by
  rw [ev_eq_apply, ev_muAB]
  apply mul_nonneg (inv_nonneg.mpr (probMH_nonneg P L m h))
  exact Finset.sum_nonneg fun H _ => Finset.sum_nonneg fun rA _ => Finset.sum_nonneg fun rB _ => by
    split_ifs
    · exact weight_nonneg P rA rB
    · rfl

lemma muAB_mass (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ)
    (m : List Msg) (h : PartialOracle X ℓ) (hp : 0 < P.probMH L m h) :
    ev (P.muAB L m h) (fun _ => True) = 1 := by
  rw [ev_muAB]
  convert inv_mul_cancel₀ hp.ne' using 2
  unfold ClassicalProtocol.probMH
  simp only [and_true]

/-- Sums over a fiber of the key `(M, L^H(M))`. -/
lemma fiber_sum (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ)
    (m : List Msg) (h : PartialOracle X ℓ)
    (Q : List Msg → PartialOracle X ℓ → Oracle X ℓ → P.RndA → P.RndB → Prop) :
    (∑ y : Oracle X ℓ × P.RndA × P.RndB,
      if ((P.exec y.1 y.2.1 y.2.2).1, L.output y.1 (P.exec y.1 y.2.1 y.2.2).1) = (m, h) ∧
          Q (P.exec y.1 y.2.1 y.2.2).1 (L.output y.1 (P.exec y.1 y.2.1 y.2.2).1) y.1 y.2.1 y.2.2
      then P.weight y.2.1 y.2.2 else 0) =
    ∑ H, ∑ rA, ∑ rB, if (P.exec H rA rB).1 = m ∧ L.output H m = h ∧ Q m h H rA rB
      then P.weight rA rB else 0 := by
  rw [tri]
  apply Finset.sum_congr rfl; intro y _
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    rw [Prod.mk.injEq] at h1
    obtain ⟨h1a, h1b⟩ := h1
    rw [h1a] at h1b h2
    rw [h1b] at h2
    exact ⟨h1a, h1b, h2⟩
  · rintro ⟨h1, h2, h3⟩
    rw [Prod.mk.injEq, h1]
    exact ⟨⟨rfl, h2⟩, by rw [h2]; exact h3⟩

/-- The sample space `(H, r_A, r_B)`. -/
abbrev Sp (P : ClassicalProtocol X ℓ Msg) := Oracle X ℓ × P.RndA × P.RndB

/-- The key `(M, L^H(M))` of a sample point. -/
def keyF (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ) (y : Sp P) :
    List Msg × PartialOracle X ℓ :=
  ((P.exec y.1 y.2.1 y.2.2).1, L.output y.1 (P.exec y.1 y.2.1 y.2.2).1)

lemma probMH_fiber (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ)
    (m : List Msg) (h : PartialOracle X ℓ) :
    (∑ z : Sp P, if keyF P L z = (m, h) then P.weight z.2.1 z.2.2 else 0) = P.probMH L m h := by
  have := fiber_sum P L m h (fun _ _ _ _ _ => True)
  simp only [and_true] at this
  unfold keyF
  rw [this]
  unfold ClassicalProtocol.probMH
  rfl

lemma fiber_form (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ)
    (Q : List Msg → PartialOracle X ℓ → Oracle X ℓ → P.RndA → P.RndB → Prop) :
    (∑ y : Sp P, if Q (keyF P L y).1 (keyF P L y).2 y.1 y.2.1 y.2.2
        then P.weight y.2.1 y.2.2 else 0) =
      ∑ y : Sp P, P.weight y.2.1 y.2.2 * ((P.probMH L (keyF P L y).1 (keyF P L y).2)⁻¹ *
        ∑ H, ∑ rA, ∑ rB, if (P.exec H rA rB).1 = (keyF P L y).1 ∧
            L.output H (keyF P L y).1 = (keyF P L y).2 ∧ Q (keyF P L y).1 (keyF P L y).2 H rA rB
          then P.weight rA rB else 0) := by
  rw [tower (fun y : Sp P => P.weight y.2.1 y.2.2) (fun y => weight_nonneg P _ _) (keyF P L)
    (fun y => Q (keyF P L y).1 (keyF P L y).2 y.1 y.2.1 y.2.2)]
  apply Finset.sum_congr rfl; intro y _
  congr 2
  · rw [← probMH_fiber P L (keyF P L y).1 (keyF P L y).2]
  · exact fiber_sum P L (keyF P L y).1 (keyF P L y).2 Q

/-- The attacker's guess given the key `(m, h)`. -/
noncomputable def attG {V : Type} (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ)
    (outA : P.RndA → List Msg → Transcript X ℓ → V)
    (outB : P.RndB → List Msg → Transcript X ℓ → V) (d : V) (m : List Msg)
    (h : PartialOracle X ℓ) : V :=
  best d (P.muA L m h) (P.muB L m h) (fun a => outA a.1 m a.2) (fun b => outB b.1 m b.2)

lemma per_key {V : Type} (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ)
    (outA : P.RndA → List Msg → Transcript X ℓ → V)
    (outB : P.RndB → List Msg → Transcript X ℓ → V) (d : V) (m : List Msg)
    (h : PartialOracle X ℓ) (hpos : 0 < P.probMH L m h) :
    (P.probMH L m h)⁻¹ * (∑ H, ∑ rA, ∑ rB, if (P.exec H rA rB).1 = m ∧ L.output H m = h ∧
        outA rA m (P.exec H rA rB).2.1 = outB rB m (P.exec H rA rB).2.2
        then P.weight rA rB else 0) -
      (P.probMH L m h)⁻¹ * (∑ H, ∑ rA, ∑ rB, if (P.exec H rA rB).1 = m ∧ L.output H m = h ∧
        attG P L outA outB d m h = outB rB m (P.exec H rA rB).2.2
        then P.weight rA rB else 0) ≤
      min 1 (tvDist (P.muAB L m h) (prodDist (P.muA L m h) (P.muB L m h))) := by
  have e1 := ev_muAB P L m h (fun c => (fun a => outA a.1 m a.2) c.1 = (fun b => outB b.1 m b.2) c.2)
  have e2 : ev (P.muB L m h) (fun b => attG P L outA outB d m h = outB b.1 m b.2) =
      (P.probMH L m h)⁻¹ * (∑ H, ∑ rA, ∑ rB, if (P.exec H rA rB).1 = m ∧ L.output H m = h ∧
        attG P L outA outB d m h = outB rB m (P.exec H rA rB).2.2
        then P.weight rA rB else 0) := by
    unfold ClassicalProtocol.muB
    rw [ev_map]
    exact ev_muAB P L m h (fun c => attG P L outA outB d m h = outB c.2.1 m c.2.2)
  rw [← e1, ← e2]
  obtain ⟨c1, c2⟩ := core d (P.muAB L m h) (muAB_nonneg P L m h) (muAB_mass P L m h hpos)
    (fun a => outA a.1 m a.2) (fun b => outB b.1 m b.2)
  exact le_min c2 c1

lemma attack_bound {V : Type} (P : ClassicalProtocol X ℓ Msg) (L : QueryTree (List Msg) X ℓ)
    (outA : P.RndA → List Msg → Transcript X ℓ → V)
    (outB : P.RndB → List Msg → Transcript X ℓ → V) (d : V) (α β : ℝ) (hβ : 0 ≤ β)
    (hTV : (∑ y : Sp P, if β < tvDist (P.muAB L (keyF P L y).1 (keyF P L y).2)
        (prodDist (P.muA L (keyF P L y).1 (keyF P L y).2) (P.muB L (keyF P L y).1 (keyF P L y).2))
        then P.weight y.2.1 y.2.2 else 0) ≤ α) :
    (∑ y : Sp P, if outA y.2.1 (keyF P L y).1 (P.exec y.1 y.2.1 y.2.2).2.1 =
          outB y.2.2 (keyF P L y).1 (P.exec y.1 y.2.1 y.2.2).2.2
        then P.weight y.2.1 y.2.2 else 0) -
      (∑ y : Sp P, if attG P L outA outB d (keyF P L y).1 (keyF P L y).2 =
          outB y.2.2 (keyF P L y).1 (P.exec y.1 y.2.1 y.2.2).2.2
        then P.weight y.2.1 y.2.2 else 0) ≤ α + β := by
  have f1 := fiber_form P L (fun m _ H rA rB =>
    outA rA m (P.exec H rA rB).2.1 = outB rB m (P.exec H rA rB).2.2)
  have f2 := fiber_form P L (fun m h H rA rB => attG P L outA outB d m h = outB rB m
    (P.exec H rA rB).2.2)
  rw [f1, f2, ← Finset.sum_sub_distrib]
  have hw1 : ∑ y : Sp P, P.weight y.2.1 y.2.2 = 1 := by rw [← weight_sum P, tri]
  calc _ ≤ ∑ y : Sp P, ((if β < tvDist (P.muAB L (keyF P L y).1 (keyF P L y).2)
        (prodDist (P.muA L (keyF P L y).1 (keyF P L y).2) (P.muB L (keyF P L y).1 (keyF P L y).2))
        then P.weight y.2.1 y.2.2 else 0) + β * P.weight y.2.1 y.2.2) := by
        apply Finset.sum_le_sum; intro y _
        rcases (weight_nonneg P y.2.1 y.2.2).lt_or_eq with hwy | hwy
        swap
        · rw [← hwy]; simp
        have hpos : 0 < P.probMH L (keyF P L y).1 (keyF P L y).2 := by
          rw [← probMH_fiber]
          refine lt_of_lt_of_le hwy ?_
          have := Finset.single_le_sum
            (f := fun z : Sp P => if keyF P L z = ((keyF P L y).1, (keyF P L y).2)
              then P.weight z.2.1 z.2.2 else 0)
            (fun z _ => by beta_reduce; split_ifs <;> simp [weight_nonneg P z.2.1 z.2.2])
            (Finset.mem_univ y)
          simpa using this
        have hk := per_key P L outA outB d (keyF P L y).1 (keyF P L y).2 hpos
        rw [← mul_sub]
        by_cases hbad : β < tvDist (P.muAB L (keyF P L y).1 (keyF P L y).2)
            (prodDist (P.muA L (keyF P L y).1 (keyF P L y).2) (P.muB L (keyF P L y).1 (keyF P L y).2))
        · rw [if_pos hbad]
          have := mul_le_mul_of_nonneg_left (hk.trans (min_le_left _ _)) hwy.le
          have := mul_nonneg hβ hwy.le
          linarith
        · rw [if_neg hbad]
          have := mul_le_mul_of_nonneg_left ((hk.trans (min_le_right _ _)).trans (not_lt.mp hbad))
            hwy.le
          linarith
    _ = (∑ y : Sp P, if β < tvDist (P.muAB L (keyF P L y).1 (keyF P L y).2)
        (prodDist (P.muA L (keyF P L y).1 (keyF P L y).2) (P.muB L (keyF P L y).1 (keyF P L y).2))
        then P.weight y.2.1 y.2.2 else 0) + β * ∑ y : Sp P, P.weight y.2.1 y.2.2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ α + β := by rw [hw1, mul_one]; linarith

end Proto

end MPCROKAAux

open MPCROKAAux in
theorem solution {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg V : Type} [DecidableEq V]
    (P : ClassicalProtocol X ℓ Msg)
    (outA : P.RndA → List Msg → Transcript X ℓ → V)
    (outB : P.RndB → List Msg → Transcript X ℓ → V)
    (nA nB : ℕ) (hnA : 1 ≤ nA) (hnB : 1 ≤ nB)
    (hq : ∀ (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB), 0 < P.pA rA → 0 < P.pB rB →
      (P.exec H rA rB).2.1.length ≤ nA ∧ (P.exec H rA rB).2.2.length ≤ nB)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∃ (L : QueryTree (List Msg) X ℓ) (g : List Msg → Transcript X ℓ → V),
      (L.depth : ℝ) ≤ 20000 * nA * nB / γ ^ 3 ∧
      (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          if outA rA (P.exec H rA rB).1 (P.exec H rA rB).2.1 =
              outB rB (P.exec H rA rB).1 (P.exec H rA rB).2.2
          then P.weight rA rB else 0) - γ ≤
        ∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          if g (P.exec H rA rB).1 (L.learned H (P.exec H rA rB).1) =
              outB rB (P.exec H rA rB).1 (P.exec H rA rB).2.2
          then P.weight rA rB else 0 := by
  classical
  -- parameters: ε₁ = ε₂ = ε = γ²/1600, α₀ = β₀ = γ/40
  have hγ2 : γ ^ 2 < 1 := by nlinarith
  have hεpos : 0 < γ ^ 2 / 1600 := by positivity
  obtain ⟨L, hL⟩ := KAQROM.lemma_5_10 P nA nB hnA hnB hq (γ ^ 2 / 1600) (γ ^ 2 / 1600) hεpos
    le_rfl (by linarith)
  obtain ⟨hE, hTV, -⟩ := hL (γ / 40) (γ / 40) (by positivity) (by linarith) (by positivity)
    (by linarith) (le_of_eq (by ring))
  have hnAB : (1 : ℝ) ≤ (nA : ℝ) * nB := by
    have : (1 : ℝ) ≤ nA := by exact_mod_cast hnA
    have : (1 : ℝ) ≤ nB := by exact_mod_cast hnB
    nlinarith
  have hγ3 : γ ^ 3 ≤ 1 := pow_le_one₀ hγ.le hγ1.le
  have hγ3pos : 0 < γ ^ 3 := by positivity
  have hx1 : 1 ≤ (nA : ℝ) * nB / γ ^ 3 := by rw [le_div_iff₀ hγ3pos]; linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌊20000 * ((nA : ℝ) * nB / γ ^ 3)⌋₊ := ⟨_, rfl⟩
  have hKlb : 19000 * ((nA : ℝ) * nB / γ ^ 3) ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one (20000 * ((nA : ℝ) * nB / γ ^ 3))
    rw [← hKdef] at this
    linarith
  have hKub : (K : ℝ) ≤ 20000 * ((nA : ℝ) * nB / γ ^ 3) := by
    rw [hKdef]; exact Nat.floor_le (by positivity)
  have hKpos : (0 : ℝ) < K := by linarith
  -- a default value of `V`
  have hBne : Nonempty P.RndB := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have := P.pB_sum
    simp at this
  obtain ⟨rB0⟩ := hBne
  refine ⟨{ depth := min K L.depth, next := L.next },
    fun m τ => attG P L outA outB (outB rB0 [] []) m τ.toPartial, ?_, ?_⟩
  · show ((min K L.depth : ℕ) : ℝ) ≤ 20000 * nA * nB / γ ^ 3
    calc ((min K L.depth : ℕ) : ℝ) ≤ K := by exact_mod_cast min_le_left _ _
      _ ≤ 20000 * ((nA : ℝ) * nB / γ ^ 3) := hKub
      _ = 20000 * nA * nB / γ ^ 3 := by ring
  -- the attack on the untruncated learner
  have hTV' : (∑ y : Sp P, if 9 * (γ / 40) < tvDist (P.muAB L (keyF P L y).1 (keyF P L y).2)
      (prodDist (P.muA L (keyF P L y).1 (keyF P L y).2) (P.muB L (keyF P L y).1 (keyF P L y).2))
      then P.weight y.2.1 y.2.2 else 0) ≤ 9 * (γ / 40) := by
    refine le_trans (le_of_eq ?_) hTV
    refine Eq.trans ?_ (tri P _).symm
    exact Finset.sum_congr rfl fun y _ => if_congr Iff.rfl rfl rfl
  have hAB := attack_bound P L outA outB (outB rB0 [] []) (9 * (γ / 40)) (9 * (γ / 40))
    (by positivity) hTV'
  have eA : (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
      if outA rA (P.exec H rA rB).1 (P.exec H rA rB).2.1 =
          outB rB (P.exec H rA rB).1 (P.exec H rA rB).2.2
      then P.weight rA rB else 0) =
      ∑ y : Sp P, if outA y.2.1 (keyF P L y).1 (P.exec y.1 y.2.1 y.2.2).2.1 =
          outB y.2.2 (keyF P L y).1 (P.exec y.1 y.2.1 y.2.2).2.2
        then P.weight y.2.1 y.2.2 else 0 := by
    refine (tri P _).trans ?_
    exact Finset.sum_congr rfl fun y _ => if_congr Iff.rfl rfl rfl
  have eG : (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
      if attG P L outA outB (outB rB0 [] []) (P.exec H rA rB).1
          ((({ depth := min K L.depth, next := L.next } : QueryTree (List Msg) X ℓ).learned H
            (P.exec H rA rB).1).toPartial) =
          outB rB (P.exec H rA rB).1 (P.exec H rA rB).2.2
      then P.weight rA rB else 0) =
      ∑ y : Sp P, if attG P L outA outB (outB rB0 [] []) (P.exec y.1 y.2.1 y.2.2).1
          ((({ depth := min K L.depth, next := L.next } : QueryTree (List Msg) X ℓ).learned y.1
            (P.exec y.1 y.2.1 y.2.2).1).toPartial) =
          outB y.2.2 (P.exec y.1 y.2.1 y.2.2).1 (P.exec y.1 y.2.1 y.2.2).2.2
        then P.weight y.2.1 y.2.2 else 0 := tri P _
  -- truncation costs at most the probability of a long run
  have hS4 : (∑ y : Sp P, if attG P L outA outB (outB rB0 [] []) (keyF P L y).1 (keyF P L y).2 =
          outB y.2.2 (keyF P L y).1 (P.exec y.1 y.2.1 y.2.2).2.2
        then P.weight y.2.1 y.2.2 else 0) ≤
      (∑ y : Sp P, if attG P L outA outB (outB rB0 [] []) (P.exec y.1 y.2.1 y.2.2).1
          ((({ depth := min K L.depth, next := L.next } : QueryTree (List Msg) X ℓ).learned y.1
            (P.exec y.1 y.2.1 y.2.2).1).toPartial) =
          outB y.2.2 (P.exec y.1 y.2.1 y.2.2).1 (P.exec y.1 y.2.1 y.2.2).2.2
        then P.weight y.2.1 y.2.2 else 0) +
      ∑ y : Sp P, if K < (L.learned y.1 (P.exec y.1 y.2.1 y.2.2).1).length
        then P.weight y.2.1 y.2.2 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro y _
    have hw := weight_nonneg P y.2.1 y.2.2
    by_cases hl : K < (L.learned y.1 (P.exec y.1 y.2.1 y.2.2).1).length
    · rw [if_pos hl]
      split_ifs <;> linarith
    · rw [if_neg hl, add_zero]
      rw [not_lt] at hl
      rw [trunc_learned L K y.1 _ hl]
      exact le_of_eq (if_congr Iff.rfl rfl rfl)
  -- Markov
  have hS5 : (∑ y : Sp P, if K < (L.learned y.1 (P.exec y.1 y.2.1 y.2.2).1).length
        then P.weight y.2.1 y.2.2 else 0) ≤ (4 * nA * nB / (γ ^ 2 / 1600)) / K := by
    rw [le_div_iff₀ hKpos, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (le_trans (le_of_eq (tri P _).symm) hE)
    by_cases hl : K < (L.learned y.1 (P.exec y.1 y.2.1 y.2.2).1).length
    · rw [if_pos hl]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg P _ _)
      exact_mod_cast hl.le
    · rw [if_neg hl, zero_mul]
      exact mul_nonneg (weight_nonneg P _ _) (Nat.cast_nonneg _)
  have hfin : (4 * nA * nB / (γ ^ 2 / 1600)) / K ≤ 4 * γ / 10 := by
    have h1 : (19000 : ℝ) * (nA * nB) ≤ K * γ ^ 3 := by
      have := hKlb
      rw [mul_div_assoc', div_le_iff₀ hγ3pos] at this
      linarith
    rw [div_le_iff₀ hKpos, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hAB' : (∑ y : Sp P, if outA y.2.1 (keyF P L y).1 (P.exec y.1 y.2.1 y.2.2).2.1 =
          outB y.2.2 (keyF P L y).1 (P.exec y.1 y.2.1 y.2.2).2.2
        then P.weight y.2.1 y.2.2 else 0) -
      (∑ y : Sp P, if attG P L outA outB (outB rB0 [] []) (keyF P L y).1 (keyF P L y).2 =
          outB y.2.2 (keyF P L y).1 (P.exec y.1 y.2.1 y.2.2).2.2
        then P.weight y.2.1 y.2.2 else 0) ≤ 9 * (γ / 40) + 9 * (γ / 40) := by
    refine le_trans (le_of_eq ?_) hAB
    congr 1 <;> exact Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
  rw [eA, eG]
  linarith
