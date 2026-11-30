-- Prove2me | solution 1 for FakeUserRanking.FORC.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:42:00.594264+00:00
-- url     : https://prove2.me/submissions/d77a498b-8da3-42be-9cf5-6218ad1ccc62

import Mathlib
import Definitions.hex_e6.hex_ed.Def_FakeUserRanking_FORC_Model
import Definitions.hex_fa.hex_77.Def_FakeUserRanking_FORC_Algorithm
import Definitions.hex_b3.hex_d1.Def_FakeUserRanking_FORC_Supplement_FAR

open FakeUserRanking
open FakeUserRanking.FORC
open FakeUserRanking.FORC.Supplement
set_option maxHeartbeats 0

/-- Theorem 2 (Known Fakeness Budget: Regret of FAR Algorithm), p. 18: there is an absolute
constant `C` such that for every instance, every fakeness budget `F` (known to FAR), every
fake-user policy within budget `F` and every resolution of FAR's unspecified choices,
`Reg_T ≤ C (n²F + ∑_{j<i} log(nT)/Δ_{j,i})`. -/
theorem solution :
    ∃ C : ℝ, ∀ (n T F : ℕ), 1 ≤ n → 1 ≤ T →
      ∀ (inst : Instance n), StrictAnti inst.μ →
      ∀ (P : Adversary n), WithinBudget F P →
      ∀ (tb : List (Fin 1 × Obs n) → Finset (Fin n) → Fin n),
        (∀ h S, S.Nonempty → tb h S ∈ S) →
      ∀ (fb : List (Fin 1 × Obs n) → Equiv.Perm (Fin n)),
        regret inst P (far n T F tb fb) T ≤
          C * ((n : ℝ) ^ 2 * F +
            ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, Real.log ((n : ℝ) * T) / gap inst j i) := by
              all_goals
              classical
              have hpeel (m : ℕ) (choose : Finset (Fin m) → Fin m)
                  (hc : ∀ S, S.Nonempty → choose S ∈ S)
                  (η : Fin m → ℕ) (G : Finset (Fin m × Fin m))
                  (hG : ∀ a b, (a, b) ∈ G → b < a) :
                  ∀ k (S : Finset (Fin m)), S.card = k →
                  ∃ l : List (Fin m), peel choose η G k S = some l ∧
                    l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.length = k ∧
                    (∀ pre x post, l = pre ++ x :: post →
                      (∀ y ∈ x :: post, (x, y) ∉ G) ∧
                      (∀ y ∈ x :: post, (∀ z ∈ x :: post, (y, z) ∉ G) → η x ≤ η y)) := by
                intro k
                induction k with
                | zero =>
                  intro S hS
                  have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
                  subst S
                  refine ⟨[], rfl, by simp, by simp, rfl, ?_⟩
                  intro pre x post h
                  simp at h
                | succ k ih =>
                  intro S hS
                  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
                  let cands := S.filter (fun i => ∀ j ∈ S, (i, j) ∉ G)
                  have hcn : cands.Nonempty := by
                    refine ⟨S.min' hSne, Finset.mem_filter.mpr ⟨Finset.min'_mem S hSne, ?_⟩⟩
                    intro j hj hedge
                    exact (not_lt_of_ge (Finset.min'_le S j hj)) (hG _ _ hedge)
                  let best := cands.filter (fun i => ∀ j ∈ cands, η i ≤ η j)
                  have hbn : best.Nonempty := by
                    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image cands η hcn
                    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hmin⟩⟩
                  let a := choose best
                  have hab : a ∈ best := hc best hbn
                  have hac : a ∈ cands := (Finset.mem_filter.mp hab).1
                  have haS : a ∈ S := (Finset.mem_filter.mp hac).1
                  have hasink : ∀ y ∈ S, (a, y) ∉ G := (Finset.mem_filter.mp hac).2
                  have hamin : ∀ y ∈ cands, η a ≤ η y := (Finset.mem_filter.mp hab).2
                  obtain ⟨l, hl, hnd, hmem, hlen, hprop⟩ :=
                    ih (S.erase a) (by rw [Finset.card_erase_of_mem haS]; omega)
                  refine ⟨a :: l, ?_, ?_, ?_, by simp [hlen], ?_⟩
                  · simp only [peel]
                    change (if choose best ∈ best then
                      (peel choose η G k (S.erase a)).map (List.cons a) else none) = _
                    rw [if_pos hab, hl]
                    rfl
                  · simp only [List.nodup_cons]
                    exact ⟨fun ha => (Finset.mem_erase.mp ((hmem a).mp ha)).1 rfl, hnd⟩
                  · intro x
                    simp only [List.mem_cons, hmem, Finset.mem_erase]
                    constructor
                    · rintro (rfl | ⟨_, hx⟩)
                      · exact haS
                      · exact hx
                    · intro hx
                      by_cases he : x = a
                      · exact Or.inl he
                      · exact Or.inr ⟨he, hx⟩
                  · intro pre x post heq
                    cases pre with
                    | nil =>
                      simp only [List.nil_append, List.cons.injEq] at heq
                      rcases heq with ⟨rfl, rfl⟩
                      have hfull : ∀ y, y ∈ a :: l ↔ y ∈ S := by
                        intro y
                        simp only [List.mem_cons, hmem, Finset.mem_erase]
                        constructor
                        · rintro (rfl | ⟨_, hy⟩)
                          · exact haS
                          · exact hy
                        · intro hy
                          by_cases he : y = a
                          · exact Or.inl he
                          · exact Or.inr ⟨he, hy⟩
                      refine ⟨fun y hy => hasink y ((hfull y).mp hy), ?_⟩
                      intro y hy hsink
                      apply hamin
                      exact Finset.mem_filter.mpr ⟨(hfull y).mp hy,
                        fun z hz => hsink z ((hfull z).mpr hz)⟩
                    | cons b pre =>
                      simp only [List.cons_append, List.cons.injEq] at heq
                      exact hprop pre x post heq.2
              have hgrs (m : ℕ) (choose : Finset (Fin m) → Fin m)
                  (hc : ∀ S, S.Nonempty → choose S ∈ S)
                  (fallback : Equiv.Perm (Fin m))
                  (η : Fin m → ℕ) (G : Finset (Fin m × Fin m))
                  (hG : ∀ a b, (a, b) ∈ G → b < a) (j : Fin m) :
                  ∃ k : Fin m, k ≤ j ∧
                    η (graphRankSelect choose fallback η G j) ≤ η k ∧
                    (graphRankSelect choose fallback η G j, k) ∉ G := by
                have htrans : ∀ a b, Relation.TransGen (fun a b => (a, b) ∈ G) a b → b < a := by
                  intro a b hab
                  induction hab with
                  | single h => exact hG _ _ h
                  | tail h h' ih => exact lt_trans (hG _ _ h') ih
                have hnc : ¬ HasCycle G := by
                  rintro ⟨a, ha⟩
                  exact lt_irrefl a (htrans a a ha)
                obtain ⟨l, hl, hnd, hmem, hlen, hprop⟩ :=
                  hpeel m choose hc η G hG m Finset.univ (by simp)
                have hall : ∀ x, x ∈ l := fun x => (hmem x).mpr (Finset.mem_univ x)
                have hp : graphRankSelect choose fallback η G = listPerm l hnd hall hlen := by
                  simp [graphRankSelect, hnc, hl, hnd, hall, hlen]
                rw [hp]
                have hj : (j : ℕ) < l.length := by omega
                have hx : listPerm l hnd hall hlen j = l[j] := rfl
                rw [hx]
                let R := (l.drop j).toFinset
                have hdrop : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
                have hRn : R.Nonempty := by
                  refine ⟨l[j], List.mem_toFinset.mpr ?_⟩
                  rw [hdrop]
                  exact List.mem_cons_self
                let k := R.min' hRn
                have hkR : k ∈ R := Finset.min'_mem R hRn
                have hkmin : ∀ z ∈ R, k ≤ z := fun z hz => Finset.min'_le R z hz
                have hkj : k ≤ j := by
                  by_contra h
                  have hjk : j < k := lt_of_not_ge h
                  have hsub : Finset.Iic j ⊆ (l.take j).toFinset := by
                    intro a ha
                    have haj : a ≤ j := Finset.mem_Iic.mp ha
                    have hla : a ∈ l.take j ∨ a ∈ l.drop j := by
                      rw [← List.mem_append, List.take_append_drop]
                      exact hall a
                    rcases hla with ha | ha
                    · exact List.mem_toFinset.mpr ha
                    · have : k ≤ a := hkmin a (List.mem_toFinset.mpr ha)
                      exact False.elim (not_lt_of_ge (le_trans this haj) hjk)
                  have hcard := Finset.card_le_card hsub
                  have hlen' := List.toFinset_card_le (l.take j)
                  rw [Fin.card_Iic] at hcard
                  have htake : (l.take j).length ≤ (j : ℕ) := List.length_take_le _ _
                  omega
                have heq : l = l.take j ++ l[j] :: l.drop (j + 1) := by
                  rw [← hdrop]
                  exact (List.take_append_drop _ _).symm
                obtain ⟨hsink, hmin⟩ := hprop _ _ _ heq
                have hkmem : k ∈ l[j] :: l.drop (j + 1) := by
                  rw [← hdrop]
                  exact List.mem_toFinset.mp hkR
                refine ⟨k, hkj, hmin k hkmem ?_, hsink k hkmem⟩
                intro z hz hedge
                have hzR : z ∈ R := by
                  apply List.mem_toFinset.mpr
                  rwa [hdrop]
                exact (not_lt_of_ge (hkmin z hzR)) (hG _ _ hedge)
              have hrad (B f d c : ℝ) (hB : 0 < B) (hf : 0 ≤ f) (hd : 0 < d)
                  (hc : 64 * B / d ^ 2 + 8 * f / d ≤ c) :
                  Real.sqrt (B / c) + f / c ≤ d / 4 := by
                have hcp : 0 < c := lt_of_lt_of_le (by positivity) hc
                have h1 : 64 * B ≤ c * d ^ 2 := by
                  apply (div_le_iff₀ (sq_pos_of_pos hd)).mp
                  exact le_trans (le_add_of_nonneg_right (by positivity)) hc
                have h2 : 8 * f ≤ c * d := by
                  apply (div_le_iff₀ hd).mp
                  exact le_trans (le_add_of_nonneg_left (by positivity)) hc
                have hs : Real.sqrt (B / c) ≤ d / 8 := by
                  apply (Real.sqrt_le_left (by positivity)).mpr
                  apply (div_le_iff₀ hcp).mpr
                  nlinarith
                have hfc : f / c ≤ d / 8 := by
                  apply (div_le_iff₀ hcp).mpr
                  nlinarith
                linarith
              have hfar_step (m H f : ℕ)
                  (choose : List (Fin 1 × Obs m) → Finset (Fin m) → Fin m)
                  (fallback : List (Fin 1 × Obs m) → Equiv.Perm (Fin m))
                  (h : List (Fin 1 × Obs m)) (x : Fin 1 × Obs m) :
                  farState m H f choose fallback (h ++ [x]) =
                    (farState m H f choose fallback h).update m H f
                      (farRank choose fallback h (farState m H f choose fallback h)) x.2 := by
                let step := fun (acc : List (Fin 1 × Obs m) × FarState m) (x : Fin 1 × Obs m) =>
                  (acc.1 ++ [x], acc.2.update m H f (farRank choose fallback acc.1 acc.2) x.2)
                have hfst : ∀ (l : List (Fin 1 × Obs m)) (acc),
                    (l.foldl step acc).1 = acc.1 ++ l := by
                  intro l
                  induction l with
                  | nil => intro acc; simp
                  | cons a l ih =>
                    intro acc
                    simpa [List.foldl_cons, step, List.append_assoc] using ih (step acc a)
                have hfst' : (h.foldl step ([], FarState.init)).1 = h := by
                  simpa using hfst h ([], FarState.init)
                unfold farState
                change ((h ++ [x]).foldl step ([], FarState.init)).2 = _
                rw [List.foldl_append]
                simp only [List.foldl_cons, List.foldl_nil, step]
                rw [hfst']
              have hchain {α : Type} [Fintype α] (K : List α → α → ℝ)
                  (h : List α) (t : ℕ) (g : List α → ℝ) :
                  (∑ τ : Fin (t + 1) → α,
                    (∏ s : Fin (t + 1), K (h ++ (List.ofFn τ).take s) (τ s)) * g (h ++ List.ofFn τ)) =
                  ∑ a : α, K h a * (∑ τ : Fin t → α,
                    (∏ s : Fin t, K ((h ++ [a]) ++ (List.ofFn τ).take s) (τ s)) *
                      g ((h ++ [a]) ++ List.ofFn τ)) := by
                rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => α)).sum_comp]
                rw [Fintype.sum_prod_type]
                apply Finset.sum_congr rfl
                intro a _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro τ _
                simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
                  Fin.prod_univ_succ, Fin.val_zero, List.take_zero, List.append_nil,
                  Fin.val_succ, List.take_succ_cons]
                simp only [List.append_assoc, List.singleton_append]
                ring
              have htree_bound {α : Type} [Fintype α] (K : List α → α → ℝ)
                  (hK : ∀ h a, 0 ≤ K h a) (V : List α → ℝ)
                  (hV : ∀ h, ∑ a, K h a * V (h ++ [a]) ≤ V h) :
                  ∀ t h, (∑ τ : Fin t → α,
                    (∏ s : Fin t, K (h ++ (List.ofFn τ).take s) (τ s)) * V (h ++ List.ofFn τ)) ≤ V h := by
                intro t
                induction t with
                | zero => intro h; simp
                | succ t ih =>
                  intro h
                  rw [hchain]
                  calc
                    _ ≤ ∑ a, K h a * V (h ++ [a]) := by
                      apply Finset.sum_le_sum
                      intro a _
                      exact mul_le_mul_of_nonneg_left (ih (h ++ [a])) (hK h a)
                    _ ≤ V h := hV h
              have htree_norm {α : Type} [Fintype α] (K : List α → α → ℝ)
                  (hK : ∀ h, ∑ a, K h a = 1) :
                  ∀ t h, (∑ τ : Fin t → α,
                    ∏ s : Fin t, K (h ++ (List.ofFn τ).take s) (τ s)) = 1 := by
                intro t
                induction t with
                | zero => intro h; simp
                | succ t ih =>
                  intro h
                  have hh := hchain K h t (fun _ => 1)
                  simpa only [mul_one, ih, hK] using hh
              let accum (α β : Type) (update : List α → β → α → β) (z : β) (h : List α) : β :=
                (h.foldl (fun (acc : List α × β) x => (acc.1 ++ [x], update acc.1 acc.2 x)) ([], z)).2
              have hacc_step (α β : Type) (update : List α → β → α → β) (z : β)
                  (h : List α) (x : α) :
                  accum α β update z (h ++ [x]) = update h (accum α β update z h) x := by
                let step := fun (acc : List α × β) x => (acc.1 ++ [x], update acc.1 acc.2 x)
                have hfst : ∀ (l : List α) (acc), (l.foldl step acc).1 = acc.1 ++ l := by
                  intro l
                  induction l with
                  | nil => intro acc; simp
                  | cons a l ih =>
                    intro acc
                    simpa [List.foldl_cons, step, List.append_assoc] using ih (step acc a)
                have hfst' : (h.foldl step ([], z)).1 = h := by simpa using hfst h ([], z)
                change ((h ++ [x]).foldl step ([], z)).2 = _
                rw [List.foldl_append]
                simp only [List.foldl_cons, List.foldl_nil, step]
                rw [hfst']
              have htree_drift {α : Type} [Fintype α] (K : List α → α → ℝ)
                  (hK : ∀ h a, 0 ≤ K h a) (hKs : ∀ h, ∑ a, K h a = 1)
                  (V : List α → ℝ) (b : ℝ)
                  (hV : ∀ h, ∑ a, K h a * V (h ++ [a]) ≤ V h + b) (t : ℕ) (h : List α) :
                  (∑ τ : Fin t → α, (∏ s : Fin t, K (h ++ (List.ofFn τ).take s) (τ s)) *
                    V (h ++ List.ofFn τ)) ≤ V h + t * b := by
                have hv : ∀ h, ∑ a, K h a *
                    (V (h ++ [a]) - ((h ++ [a]).length : ℝ) * b) ≤ V h - (h.length : ℝ) * b := by
                  intro h
                  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
                    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hKs, one_mul]
                  linarith [hV h]
                have hh := htree_bound K hK (fun h => V h - (h.length : ℝ) * b) hv t h
                simp only [List.length_append, List.length_ofFn, Nat.cast_add, mul_sub,
                  Finset.sum_sub_distrib, ← Finset.sum_mul, htree_norm K hKs, one_mul] at hh
                linarith
              have hprod_succ (m : ℕ) (f : Fin (m + 1) → ℝ) (j : Fin m) :
                  (∏ r ∈ Finset.Iio j.succ, f r) = f 0 * ∏ r ∈ Finset.Iio j, f r.succ := by
                have hs : Finset.Iio j.succ = insert 0 ((Finset.Iio j).map (Fin.succEmb m)) := by
                  ext r
                  refine Fin.cases ?_ (fun k => ?_) r
                  · simp
                  · simp only [Finset.mem_Iio, Finset.mem_insert, Fin.succ_ne_zero, false_or,
                      Finset.mem_map, Fin.coe_succEmb, Fin.succ_lt_succ_iff, Fin.succ_inj,
                      exists_eq_right]
                rw [hs, Finset.prod_insert]
                · rw [Finset.prod_map]
                  rfl
                · simp only [Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero, and_false,
                    exists_false, not_false_eq_true]
              let sv (m : ℕ) (a q : Fin m → ℝ) (j : Fin m) : ℝ :=
                ∏ r ∈ Finset.Iio j, (1 - q r) * (1 - a r)
              let law (m : ℕ) (a q : Fin m → ℝ) (o : Obs m) : ℝ :=
                sv m a q o.1 * if o.2 then a o.1 else
                  (1 - a o.1) * (if (o.1 : ℕ) + 1 < m then q o.1 else 1)
              let value (m : ℕ) (a q : Fin m → ℝ) : ℝ :=
                ∑ j, sv m a q j * a j
              have hsv0 (m : ℕ) (a q : Fin (m + 1) → ℝ) : sv (m + 1) a q 0 = 1 := by
                change (∏ r ∈ Finset.Iio (0 : Fin (m + 1)), (1 - q r) * (1 - a r)) = 1
                apply Finset.prod_eq_one
                intro r hr
                have h := Finset.mem_Iio.mp hr
                change (r : ℕ) < 0 at h
                omega
              have hsvs (m : ℕ) (a q : Fin (m + 1) → ℝ) (j : Fin m) :
                  sv (m + 1) a q j.succ =
                    ((1 - q 0) * (1 - a 0)) * sv m (fun i => a i.succ) (fun i => q i.succ) j := by
                exact hprod_succ m (fun r => (1 - q r) * (1 - a r)) j
              have hlaws (m : ℕ) (a q : Fin (m + 1) → ℝ) (j : Fin m) (b : Bool) :
                  law (m + 1) a q (j.succ, b) =
                    ((1 - q 0) * (1 - a 0)) *
                      law m (fun i => a i.succ) (fun i => q i.succ) (j, b) := by
                have ht : (j.succ : ℕ) + 1 < m + 1 ↔ (j : ℕ) + 1 < m := by
                  simp only [Fin.val_succ]; omega
                cases b <;> simp only [law, hsvs, Bool.false_eq_true, ↓reduceIte, ht] <;> ring
              have hlaw_nonneg (m : ℕ) (a q : Fin m → ℝ)
                  (ha : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
                  (o : Obs m) : 0 ≤ law m a q o := by
                have hsurv : 0 ≤ sv m a q o.1 := by
                  apply Finset.prod_nonneg
                  intro j _
                  exact mul_nonneg (sub_nonneg.mpr (hq j).2) (sub_nonneg.mpr (ha j).2)
                apply mul_nonneg hsurv
                split
                · exact (ha _).1
                · apply mul_nonneg (sub_nonneg.mpr (ha _).2)
                  split
                  · exact (hq _).1
                  · norm_num
              have hlaw_norm : ∀ m (a q : Fin (m + 1) → ℝ),
                  ∑ o : Obs (m + 1), law (m + 1) a q o = 1 := by
                intro m
                induction m with
                | zero =>
                  intro a q
                  simp [Fintype.sum_prod_type, law, hsv0, Fintype.sum_bool, Fin.sum_univ_one]
                  <;> ring
                | succ m ih =>
                  intro a q
                  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
                  have hhead : (∑ b : Bool, law (m + 1 + 1) a q (0, b)) =
                      a 0 + (1 - a 0) * q 0 := by
                    simp [Fintype.sum_bool, law, hsv0]
                    <;> ring
                  rw [hhead]
                  have htail : (∑ j : Fin (m + 1), ∑ b : Bool, law (m + 1 + 1) a q (j.succ, b)) =
                      ((1 - q 0) * (1 - a 0)) *
                        (∑ o : Obs (m + 1), law (m + 1) (fun i => a i.succ) (fun i => q i.succ) o) := by
                    simp only [hlaws, Fintype.sum_prod_type, Finset.mul_sum]
                  rw [htail, ih]
                  ring
              have hvalue_succ (m : ℕ) (a q : Fin (m + 1) → ℝ) :
                  value (m + 1) a q = a 0 + ((1 - q 0) * (1 - a 0)) *
                    value m (fun i => a i.succ) (fun i => q i.succ) := by
                simp only [value, Fin.sum_univ_succ, hsv0, one_mul, hsvs, Finset.mul_sum]
                congr 1
                apply Finset.sum_congr rfl
                intro j _
                ring
              have hvalue_bounds : ∀ m (a q : Fin m → ℝ),
                  (∀ j, a j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) →
                  value m a q ∈ Set.Icc (0 : ℝ) 1 := by
                intro m
                induction m with
                | zero => intro a q ha hq; simp [value]
                | succ m ih =>
                  intro a q ha hq
                  obtain ⟨hl, hu⟩ := ih (fun i => a i.succ) (fun i => q i.succ)
                    (fun i => ha i.succ) (fun i => hq i.succ)
                  rw [hvalue_succ]
                  have ha0 := ha 0
                  have hq0 := hq 0
                  have hc : 0 ≤ (1 - q 0) * (1 - a 0) :=
                    mul_nonneg (sub_nonneg.mpr hq0.2) (sub_nonneg.mpr ha0.2)
                  have hc' : (1 - q 0) * (1 - a 0) ≤ 1 - a 0 := by nlinarith [hq0.1, ha0.2]
                  constructor
                  · exact add_nonneg ha0.1 (mul_nonneg hc hl)
                  · nlinarith [mul_le_mul_of_nonneg_left hu hc]
              have hvalue_lip : ∀ m (a b q : Fin m → ℝ),
                  (∀ j, a j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, b j ∈ Set.Icc (0 : ℝ) 1) →
                  (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) →
                  value m a q - value m b q ≤
                    ∑ j, sv m b q j * max (a j - b j) 0 := by
                intro m
                induction m with
                | zero => intro a b q ha hb hq; simp [value]
                | succ m ih =>
                  intro a b q ha hb hq
                  have hit := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => q i.succ)
                    (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hq i.succ)
                  have hva := hvalue_bounds m (fun i => a i.succ) (fun i => q i.succ)
                    (fun i => ha i.succ) (fun i => hq i.succ)
                  have hc : 0 ≤ (1 - q 0) * (1 - b 0) := by
                    exact mul_nonneg (sub_nonneg.mpr (hq 0).2) (sub_nonneg.mpr (hb 0).2)
                  have hD : 0 ≤ 1 - (1 - q 0) * value m (fun i => a i.succ) (fun i => q i.succ) ∧
                      1 - (1 - q 0) * value m (fun i => a i.succ) (fun i => q i.succ) ≤ 1 := by
                    have h1 := mul_nonneg (sub_nonneg.mpr (hq 0).2) hva.1
                    have h2 := mul_le_mul_of_nonneg_left hva.2 (sub_nonneg.mpr (hq 0).2)
                    constructor <;> nlinarith [(hq 0).1]
                  have hfirst : (a 0 - b 0) *
                      (1 - (1 - q 0) * value m (fun i => a i.succ) (fun i => q i.succ)) ≤
                      max (a 0 - b 0) 0 := by
                    by_cases h : 0 ≤ a 0 - b 0
                    · rw [max_eq_left h]
                      nlinarith [mul_le_mul_of_nonneg_left hD.2 h]
                    · rw [max_eq_right (le_of_not_ge h)]
                      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hD.1
                  have htail := mul_le_mul_of_nonneg_left hit hc
                  rw [hvalue_succ, hvalue_succ, Fin.sum_univ_succ, hsv0, one_mul]
                  have hsum : (∑ j : Fin m, sv (m + 1) b q j.succ * max (a j.succ - b j.succ) 0) =
                      ((1 - q 0) * (1 - b 0)) *
                        (∑ j : Fin m, sv m (fun i => b i.succ) (fun i => q i.succ) j *
                          max (a j.succ - b j.succ) 0) := by
                    simp only [hsvs, Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro j _
                    ring
                  rw [hsum]
                  nlinarith
              have hlaw_feedback : ∀ m (a q : Fin m → ℝ) (p : Fin m),
                  (∑ o : Obs m, law m a q o * (if p ≤ o.1 then 1 else 0)) = sv m a q p := by
                intro m
                induction m with
                | zero => intro a q p; exact Fin.elim0 p
                | succ m ih =>
                  intro a q p
                  refine Fin.cases ?_ (fun p => ?_) p
                  · simp only [Fin.zero_le, ↓reduceIte, mul_one, hsv0]
                    exact hlaw_norm m a q
                  · have hp0 : ¬ p.succ ≤ (0 : Fin (m + 1)) := by
                      change ¬ (p : ℕ) + 1 ≤ 0
                      omega
                    rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
                    simp only [hp0, ↓reduceIte, mul_zero, Finset.sum_const_zero,
                      zero_add, Fin.succ_le_succ_iff, hlaws]
                    have hh := ih (fun i => a i.succ) (fun i => q i.succ) p
                    rw [Fintype.sum_prod_type] at hh
                    rw [hsvs, ← hh]
                    simp only [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro j _
                    apply Finset.sum_congr rfl
                    intro b _
                    ring
              have hlaw_click (m : ℕ) (a q : Fin m → ℝ) (p : Fin m) :
                  (∑ o : Obs m, law m a q o * (if o = (p, true) then 1 else 0)) = sv m a q p * a p := by
                simp [mul_ite, law]
              have hreal_law (m : ℕ) (inst : Instance m) (π : Equiv.Perm (Fin m)) (o : Obs m) :
                  realW inst π o = law m (fun j => inst.μ (π j)) inst.q o := by
                rcases o with ⟨j, b⟩
                cases b <;> simp only [realW, law, Bool.false_eq_true, ↓reduceIte, sv, reach,
                  Finset.prod_mul_distrib] <;> ring
              have hbern (u θ : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
                  u * Real.exp (θ * (1 - u)) + (1 - u) * Real.exp (-θ * u) ≤
                    Real.exp (θ ^ 2 / 8) := by
                let ν := ProbabilityTheory.bernoulliMeasure true false ⟨u, hu⟩
                let X : Bool → ℝ := fun b => (if b then 1 else 0) - u
                have hm : AEMeasurable X ν :=
                  (measurable_of_countable X).aemeasurable
                have hb : ∀ᵐ b ∂ν, X b ∈ Set.Icc (-u) (1 - u) := by
                  apply Filter.Eventually.of_forall
                  intro b
                  cases b <;> simp [X] <;> linarith
                have he : (∫ b, X b ∂ν) = 0 := by
                  rw [ProbabilityTheory.integral_bernoulliMeasure]
                  simp [X]
                  ring
                have hh := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb he).mgf_le θ
                have hw : (1 - u) - -u = 1 := by ring
                simp only [ProbabilityTheory.mgf, ν, ProbabilityTheory.integral_bernoulliMeasure,
                  smul_eq_mul, X, Bool.true_eq, ↓reduceIte, zero_sub, hw] at hh
                norm_num at hh
                have ht : (1 / 4 : ℝ) * θ ^ 2 / 2 = θ ^ 2 / 8 := by ring
                simpa only [neg_mul, ht] using hh
              have hlaw_mgf (m : ℕ) (a q : Fin (m + 1) → ℝ)
                  (ha : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
                  (p : Fin (m + 1)) (θ : ℝ) :
                  (∑ o : Obs (m + 1), law (m + 1) a q o *
                    Real.exp (θ * ((if o = (p, true) then 1 else 0) -
                      a p * (if p ≤ o.1 then 1 else 0)) - θ ^ 2 / 8 * (if p ≤ o.1 then 1 else 0))) ≤ 1 := by
                let E0 := Real.exp (-θ * a p - θ ^ 2 / 8)
                let E1 := Real.exp (θ * (1 - a p) - θ ^ 2 / 8)
                have he (o : Obs (m + 1)) :
                    Real.exp (θ * ((if o = (p, true) then 1 else 0) -
                      a p * (if p ≤ o.1 then 1 else 0)) - θ ^ 2 / 8 * (if p ≤ o.1 then 1 else 0)) =
                      1 + (if p ≤ o.1 then 1 else 0) * (E0 - 1) +
                        (if o = (p, true) then 1 else 0) * (E1 - E0) := by
                  by_cases hc : o = (p, true)
                  · subst o
                    simp [E0, E1]
                  · by_cases hf : p ≤ o.1
                    · simp [hc, hf, E0, E1]
                    · simp [hc, hf]
                simp_rw [he, mul_add, Finset.sum_add_distrib]
                simp only [← mul_assoc, ← Finset.sum_mul]
                rw [hlaw_norm, mul_one, hlaw_feedback, hlaw_click]
                have hB := hbern (a p) θ (ha p)
                have hB' : a p * E1 + (1 - a p) * E0 ≤ 1 := by
                  have hh := mul_le_mul_of_nonneg_right hB (Real.exp_nonneg (-θ ^ 2 / 8))
                  have heq : Real.exp (θ ^ 2 / 8) * Real.exp (-θ ^ 2 / 8) = 1 := by
                    rw [← Real.exp_add]
                    convert Real.exp_zero using 1 <;> ring
                  rw [heq] at hh
                  have he0 : E0 = Real.exp (-θ * a p) * Real.exp (-θ ^ 2 / 8) := by
                    dsimp [E0]
                    rw [← Real.exp_add]
                    congr 1
                    ring
                  have he1 : E1 = Real.exp (θ * (1 - a p)) * Real.exp (-θ ^ 2 / 8) := by
                    dsimp [E1]
                    rw [← Real.exp_add]
                    congr 1
                    ring
                  rw [he0, he1]
                  nlinarith [hh]
                have hs : 0 ≤ sv (m + 1) a q p := by
                  apply Finset.prod_nonneg
                  intro j _
                  exact mul_nonneg (sub_nonneg.mpr (hq j).2) (sub_nonneg.mpr (ha j).2)
                nlinarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hB')]
              refine ⟨10000, ?_⟩
              intro n T F hn hT inst hμ P hP tb htb fb
              have hsum_nonneg : 0 ≤ ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, Real.log ((n : ℝ) * T) / gap inst j i := by
                apply Finset.sum_nonneg
                intro j _
                apply Finset.sum_nonneg
                intro i hi
                have hji : j < i := Finset.mem_Ioi.mp hi
                have hg : 0 < gap inst j i := by unfold gap; linarith [hμ hji]
                have hl : 0 ≤ Real.log ((n : ℝ) * T) := by
                  apply Real.log_nonneg
                  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                  have : (1 : ℝ) ≤ T := by exact_mod_cast hT
                  nlinarith
                positivity
              rcases Nat.lt_or_ge n 2 with h1 | h2
              · have hn1 : n = 1 := by omega
                subst hn1
                have hA : far 1 T F tb fb = optAlg 1 := by
                  unfold far optAlg
                  congr 1
                  funext h l
                  exact Subsingleton.elim _ _
                rw [hA]
                unfold regret
                simp only [sub_self]
                positivity
              · let B : ℝ := Real.log (2 * n * T / farDelta n T)
                have hnR : (2 : ℝ) ≤ n := by exact_mod_cast h2
                have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
                have hnpos : (0 : ℝ) < n := by linarith
                have hTpos : (0 : ℝ) < T := by linarith
                have hBform : B = Real.log (2 * ((n : ℝ) * T) ^ 2) := by
                  dsimp [B, farDelta]
                  congr 1
                  field_simp
                  <;> ring
                have hBpos : 0 < B := by
                  rw [hBform]
                  apply Real.log_pos
                  have : (2 : ℝ) ≤ n * T := by nlinarith
                  nlinarith
                let γ (j i : Fin n) : ℝ := 64 * B / gap inst j i ^ 2 + 8 * (F : ℝ) / gap inst j i
                let AH (h : List (Step n 1)) := h.map (fun s => (s.1, s.2.2))
                let st (h : List (Step n 1)) := farState n T F tb fb (AH h)
                let rnk (h : List (Step n 1)) := farRank tb fb (AH h) (st h)
                let PH (r : List (Step n 1) → Equiv.Perm (Fin n)) (h : List (Step n 1)) : List (PubStep n) :=
                  h.mapIdx (fun t s => (r (h.take t), s.2.1.isSome, s.2.2))
                let K (r : List (Step n 1) → Equiv.Perm (Fin n)) (h : List (Step n 1)) (s : Step n 1) : ℝ :=
                  (P (PH r h) s.2.1).toReal * obsW inst (r h) s.2.1 s.2.2
                let N (i : Fin n) (h : List (Step n 1)) : ℕ := (st h).cnt i
                let CL (i : Fin n) (h : List (Step n 1)) : ℕ := (st h).clk i
                let seen (i : Fin n) (h : List (Step n 1)) (s : Step n 1) : Prop := (rnk h).symm i ≤ s.2.2.1
                let clicked (i : Fin n) (h : List (Step n 1)) (s : Step n 1) : Prop :=
                  s.2.2.2 = true ∧ i = rnk h s.2.2.1
                let D (i : Fin n) : List (Step n 1) → ℝ :=
                  accum (Step n 1) ℝ (fun h d s => d + if s.2.1 = none then
                    (if clicked i h s then 1 else 0) - inst.μ i * (if seen i h s then 1 else 0) else 0) 0
                let fakes (h : List (Step n 1)) : ℕ := (h.filter (fun s => s.2.1.isSome)).length
                have hststep (h : List (Step n 1)) (s : Step n 1) :
                    st (h ++ [s]) = (st h).update n T F (rnk h) s.2.2 := by
                  dsimp [st, AH]
                  rw [List.map_append, List.map_singleton, hfar_step]
                have hNstep (i : Fin n) (h : List (Step n 1)) (s : Step n 1) :
                    N i (h ++ [s]) = N i h + if seen i h s then 1 else 0 := by
                  dsimp [N]
                  rw [hststep]
                  dsimp [FarState.update, seen]
                  split <;> rename_i hs <;> simp only [hs, ↓reduceIte, Nat.add_zero]
                have hCLstep (i : Fin n) (h : List (Step n 1)) (s : Step n 1) :
                    CL i (h ++ [s]) = CL i h + if clicked i h s then 1 else 0 := by
                  dsimp [CL]
                  rw [hststep]
                  dsimp [FarState.update, clicked]
                  split <;> rename_i hs <;> simp only [hs, ↓reduceIte, Nat.add_zero]
                have hDstep (i : Fin n) (h : List (Step n 1)) (s : Step n 1) :
                    D i (h ++ [s]) = D i h + if s.2.1 = none then
                      (if clicked i h s then 1 else 0) - inst.μ i * (if seen i h s then 1 else 0) else 0 :=
                  hacc_step (Step n 1) ℝ (fun h d s => d + if s.2.1 = none then
                    (if clicked i h s then 1 else 0) - inst.μ i * (if seen i h s then 1 else 0) else 0) 0 h s
                have hfstep (h : List (Step n 1)) (s : Step n 1) :
                    fakes (h ++ [s]) = fakes h + if s.2.1.isSome then 1 else 0 := by
                  by_cases hs : s.2.1.isSome = true <;> simp [fakes, List.filter_append, hs]
                have hgraphstep (h : List (Step n 1)) (s : Step n 1) :
                    (st (h ++ [s])).graph = (st h).graph ∪ Finset.univ.filter
                      (fun e : Fin n × Fin n => farEdgeCond n T F (st (h ++ [s])) e.1 e.2) := by
                  rw [hststep]
                  rfl
                let Good (h : List (Step n 1)) : Prop :=
                  ∀ p : List (Step n 1), p.IsPrefix h → ∀ i : Fin n, 0 < N i p →
                    |(st p).avg i - inst.μ i| ≤ farRadius n T F (st p) i
                have hGoodpre (h p : List (Step n 1)) (hg : Good h) (hp : p.IsPrefix h) : Good p := by
                  intro q hq
                  exact hg q (hq.trans hp)
                have hedge_right (v : FarState n)
                    (hv : ∀ i, 0 < v.cnt i → |v.avg i - inst.μ i| ≤ farRadius n T F v i)
                    (a b : Fin n) (he : farEdgeCond n T F v a b) : b < a := by
                  obtain ⟨hca, hcb, hedge⟩ := he
                  have hva := abs_le.mp (hv a hca)
                  have hvb := abs_le.mp (hv b hcb)
                  have hμle : inst.μ a ≤ inst.μ b := by linarith
                  rcases lt_trichotomy b a with hba | hab | hab
                  · exact hba
                  · subst b
                    have hcap : (0 : ℝ) < v.cnt a := by exact_mod_cast hca
                    have hrp : 0 < farRadius n T F v a := by
                      change 0 < Real.sqrt (B / (v.cnt a : ℝ)) + (F : ℝ) / v.cnt a
                      exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (div_pos hBpos hcap)) (by positivity)
                    linarith
                  · have hh := hμ hab
                    linarith
                have hcondgraph : ∀ (h : List (Step n 1)) (a b : Fin n),
                    farEdgeCond n T F (st h) a b → (a, b) ∈ (st h).graph := by
                  intro h
                  induction h using List.reverseRecOn with
                  | nil =>
                    intro a b he
                    have hh := he.1
                    simpa [st, AH, farState, FarState.init] using hh
                  | append_singleton h s ih =>
                    intro a b he
                    rw [hgraphstep]
                    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
                have hcorrect : ∀ (h : List (Step n 1)), Good h →
                    ∀ a b, (a, b) ∈ (st h).graph → b < a := by
                  intro h
                  induction h using List.reverseRecOn with
                  | nil => intro hg a b he; simpa [st, AH, farState, FarState.init] using he
                  | append_singleton h s ih =>
                    intro hg a b he
                    rw [hgraphstep] at he
                    rcases Finset.mem_union.mp he with he | he
                    · exact ih (hGoodpre _ _ hg ⟨[s], rfl⟩) a b he
                    · exact hedge_right (st (h ++ [s])) (fun i hi => hg _ ⟨[], by simp⟩ i hi)
                        a b (Finset.mem_filter.mp he).2
                have hgap_pos (j i : Fin n) (hji : j < i) : 0 < gap inst j i := by
                  dsimp [gap]
                  linarith [hμ hji]
                have hγpos (j i : Fin n) (hji : j < i) : 0 < γ j i := by
                  dsimp [γ]
                  have hh := hgap_pos j i hji
                  positivity
                have hγmono (k j i : Fin n) (hkj : k ≤ j) (hji : j < i) : γ k i ≤ γ j i := by
                  have hd := hgap_pos j i hji
                  have hd' := hgap_pos k i (lt_of_le_of_lt hkj hji)
                  have hdd : gap inst j i ≤ gap inst k i := by
                    dsimp [gap]
                    linarith [hμ.antitone hkj]
                  have hds : gap inst j i ^ 2 ≤ gap inst k i ^ 2 := by nlinarith
                  exact add_le_add
                    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hd) hds)
                    (div_le_div_of_nonneg_left (by positivity) hd hdd)
                have hmature (h : List (Step n 1)) (hg : Good h) (k i : Fin n) (hki : k < i)
                    (hi : γ k i ≤ (N i h : ℝ)) (hk : γ k i ≤ (N k h : ℝ)) :
                    (i, k) ∈ (st h).graph := by
                  have hd := hgap_pos k i hki
                  have hp := hγpos k i hki
                  have hic : 0 < N i h := by exact_mod_cast (lt_of_lt_of_le hp hi)
                  have hkc : 0 < N k h := by exact_mod_cast (lt_of_lt_of_le hp hk)
                  have hri : farRadius n T F (st h) i ≤ gap inst k i / 4 :=
                    hrad B F (gap inst k i) (N i h) hBpos (by positivity) hd hi
                  have hrk : farRadius n T F (st h) k ≤ gap inst k i / 4 :=
                    hrad B F (gap inst k i) (N k h) hBpos (by positivity) hd hk
                  have hwi := abs_le.mp (hg h ⟨[], by simp⟩ i hic)
                  have hwk := abs_le.mp (hg h ⟨[], by simp⟩ k hkc)
                  apply hcondgraph
                  refine ⟨hic, hkc, ?_⟩
                  dsimp [gap] at hri hrk
                  linarith
                have hwrong (h : List (Step n 1)) (hg : Good h) (j i : Fin n) (hji : j < i)
                    (hr : rnk h j = i) : (N i h : ℝ) < γ j i := by
                  obtain ⟨k, hkj, hc, he⟩ := hgrs n (tb (AH h)) (htb (AH h)) (fb (AH h))
                    (st h).cnt (st h).graph (hcorrect h hg) j
                  change N (rnk h j) h ≤ N k h at hc
                  change (rnk h j, k) ∉ (st h).graph at he
                  rw [hr] at hc he
                  by_contra hi
                  have hγ := hγmono k j i hkj hji
                  have hci : γ k i ≤ (N i h : ℝ) := le_trans hγ (le_of_not_gt hi)
                  have hck : γ k i ≤ (N k h : ℝ) := le_trans hci (by exact_mod_cast hc)
                  exact he (hmature h hg k i (lt_of_le_of_lt hkj hji) hci hck)
                have hobs_nonneg (π : Equiv.Perm (Fin n)) (a : Action n) (o : Obs n) :
                    0 ≤ obsW inst π a o := by
                  cases a with
                  | none =>
                    rw [obsW, hreal_law]
                    exact hlaw_nonneg n _ _ (fun j => inst.μ_mem (π j)) inst.q_mem o
                  | some a => simp only [obsW]; split <;> norm_num
                have hobs_norm (π : Equiv.Perm (Fin n)) (a : Action n) :
                    ∑ o : Obs n, obsW inst π a o = 1 := by
                  cases a with
                  | none =>
                    simp only [obsW, hreal_law]
                    cases n with
                    | zero => omega
                    | succ m => exact hlaw_norm m _ _
                  | some a => simp [obsW]
                have hpmf_sum (p : PMF (Action n)) : ∑ a : Action n, (p a).toReal = 1 := by
                  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
                  have hh := p.tsum_coe
                  rw [tsum_fintype] at hh
                  rw [hh]
                  rfl
                have hKnonneg (r : List (Step n 1) → Equiv.Perm (Fin n)) (h : List (Step n 1))
                    (s : Step n 1) : 0 ≤ K r h s :=
                  mul_nonneg ENNReal.toReal_nonneg (hobs_nonneg _ _ _)
                have hKnorm (r : List (Step n 1) → Equiv.Perm (Fin n)) (h : List (Step n 1)) :
                    ∑ s : Step n 1, K r h s = 1 := by
                  rw [Fintype.sum_prod_type]
                  simp only [Fin.sum_univ_one]
                  rw [Fintype.sum_prod_type]
                  simp only [K, ← Finset.mul_sum, hobs_norm, mul_one]
                  exact hpmf_sum _
                have hclickseen (i : Fin n) (h : List (Step n 1)) (s : Step n 1) :
                    clicked i h s → seen i h s := by
                  rintro ⟨hb, hi⟩
                  dsimp [seen]
                  rw [hi, Equiv.symm_apply_apply]
                have hclicked_eq (i : Fin n) (h : List (Step n 1)) (s : Step n 1) :
                    clicked i h s ↔ s.2.2 = ((rnk h).symm i, true) := by
                  constructor
                  · rintro ⟨hb, hi⟩
                    apply Prod.ext
                    · exact (Equiv.symm_apply_eq (rnk h)).2 hi |>.symm
                    · exact hb
                  · intro he
                    change s.2.2.2 = true ∧ i = rnk h s.2.2.1
                    rw [he]
                    exact ⟨rfl, (Equiv.apply_symm_apply _ _).symm⟩
                have hNle : ∀ (h : List (Step n 1)) (i : Fin n), N i h ≤ h.length := by
                  intro h
                  induction h using List.reverseRecOn with
                  | nil => intro i; simp [N, st, AH, farState, FarState.init]
                  | append_singleton h s ih =>
                    intro i
                    rw [hNstep, List.length_append, List.length_singleton]
                    have hh := ih i
                    split <;> omega
                have hDapprox : ∀ (h : List (Step n 1)) (i : Fin n),
                    |(CL i h : ℝ) - inst.μ i * N i h - D i h| ≤ fakes h := by
                  intro h
                  induction h using List.reverseRecOn with
                  | nil => intro i; simp [N, CL, st, AH, farState, FarState.init, D, accum, fakes]
                  | append_singleton h s ih =>
                    intro i
                    rw [hNstep, hCLstep, hDstep, hfstep]
                    push_cast
                    have hm := inst.μ_mem i
                    have hcs := hclickseen i h s
                    have hh := abs_le.mp (ih i)
                    apply abs_le.mpr
                    cases ha : s.2.1 with
                    | none =>
                      simp only [ha, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
                      by_cases hc : clicked i h s <;> by_cases hs : seen i h s <;>
                        simp only [hc, hs, ↓reduceIte, Nat.cast_zero, Nat.cast_one] <;>
                        constructor <;> nlinarith
                    | some a =>
                      simp only [ha, Option.some_ne_none, ↓reduceIte, Option.isSome_some, Bool.true_eq]
                      by_cases hc : clicked i h s <;> by_cases hs : seen i h s <;>
                        simp only [hc, hs, ↓reduceIte, Nat.cast_zero, Nat.cast_one] <;>
                        constructor <;> nlinarith [hm.1, hm.2]
                have hPHtake (r : List (Step n 1) → Equiv.Perm (Fin n)) (h : List (Step n 1)) (t : ℕ) :
                    PH r (h.take t) = (PH r h).take t := by
                  apply List.ext_getElem
                  · simp [PH]
                  · intro j hj hj'
                    have hjt : j ≤ t := by
                      simp only [PH, List.length_mapIdx, List.length_take] at hj
                      omega
                    simp only [PH, List.getElem_mapIdx, List.getElem_take, List.take_take,
                      Nat.min_eq_left hjt]
                have hPHfake (r : List (Step n 1) → Equiv.Perm (Fin n)) (h : List (Step n 1)) :
                    ((PH r h).filter (fun s => s.2.1)).length = fakes h := by
                  dsimp [PH, fakes]
                  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
                    List.mapIdx_eq_zipIdx_map, List.countP_map]
                  have hh := congrArg (List.countP (fun s : Step n 1 => s.2.1.isSome)) (List.zipIdx_map_fst 0 h)
                  simpa only [List.countP_map, Function.comp_def] using hh
                have hPHmodel (A : Alg n 1) (r : List (Step n 1) → Equiv.Perm (Fin n))
                    (hr : ∀ h, r h = A.rank (AH h) 0) (τ : Fin T → Step n 1) (t : ℕ) :
                    PH r ((List.ofFn τ).take t) = pubHist A τ t := by
                  have hh : PH r (List.ofFn τ) =
                      List.ofFn (fun s : Fin T => (ranking A τ s, (τ s).2.1.isSome, (τ s).2.2)) := by
                    simp only [PH, List.mapIdx_eq_ofFn, List.length_ofFn, List.get_eq_getElem,
                      List.getElem_ofFn]
                    apply congrArg List.ofFn
                    funext s
                    simp only [hr, ranking, algHist, AH]
                    rw [Subsingleton.elim (τ s).1 (0 : Fin 1)]
                    simp
                  rw [hPHtake, hh]
                  rfl
                have hmodel (A : Alg n 1) (hw : ∀ h l, A.w h l = 1)
                    (r : List (Step n 1) → Equiv.Perm (Fin n)) (hr : ∀ h, r h = A.rank (AH h) 0)
                    (τ : Fin T → Step n 1) :
                    trajW inst P A T τ = ∏ s : Fin T, K r ((List.ofFn τ).take s) (τ s) := by
                  apply Finset.prod_congr rfl
                  intro s _
                  simp only [stepW, hw, one_mul, K, hPHmodel A r hr τ]
                  have hh : r ((List.ofFn τ).take s) = ranking A τ s := by
                    simp only [hr, ranking, algHist, AH]
                    rw [Subsingleton.elim (τ s).1 (0 : Fin 1)]
                  rw [hh]
                have hbudget : ∀ (h : List (Step n 1)),
                    (∀ pre s post, h = pre ++ s :: post → K rnk pre s ≠ 0) → fakes h ≤ F := by
                  intro h
                  induction h using List.reverseRecOn with
                  | nil => intro hs; simp [fakes]
                  | append_singleton h s ih =>
                    intro hs
                    have hsp : ∀ pre a post, h = pre ++ a :: post → K rnk pre a ≠ 0 := by
                      intro pre a post he
                      apply hs pre a (post ++ [s])
                      simp only [he, List.append_assoc, List.cons_append]
                    have hb := ih hsp
                    have hlast : K rnk h s ≠ 0 := hs h s [] (by simp)
                    rw [hfstep]
                    cases ha : s.2.1 with
                    | none => simp only [ha, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hb
                    | some a =>
                      have hh : fakes h < F := by
                        by_contra hh
                        have hp : P (PH rnk h) = PMF.pure none := hP _ (by rw [hPHfake]; omega)
                        apply hlast
                        simp [K, hp, ha, PMF.pure_apply]
                      simp only [ha, Option.isSome_some, ↓reduceIte]
                      omega
                have hsupport (τ : Fin T → Step n 1)
                    (hw : (∏ s : Fin T, K rnk ((List.ofFn τ).take s) (τ s)) ≠ 0) :
                    ∀ pre s post, List.ofFn τ = pre ++ s :: post → K rnk pre s ≠ 0 := by
                  intro pre s post he
                  have hlen := congrArg List.length he
                  simp only [List.length_ofFn, List.length_append, List.length_cons] at hlen
                  have ht : pre.length < T := by omega
                  have hf := (Finset.prod_ne_zero_iff.mp hw) ⟨pre.length, ht⟩ (Finset.mem_univ _)
                  have hget : τ ⟨pre.length, ht⟩ = s := by
                    have hh : (List.ofFn τ)[pre.length]'(by simpa using ht) = s := by simp [he]
                    simpa only [List.getElem_ofFn] using hh
                  simpa only [Fin.val_mk, he, List.take_left, hget] using hf
                have hrealmgf (π : Equiv.Perm (Fin n)) (i : Fin n) (θ : ℝ) :
                    (∑ o : Obs n, realW inst π o * Real.exp
                      (θ * ((if o = (π.symm i, true) then 1 else 0) - inst.μ i *
                        (if π.symm i ≤ o.1 then 1 else 0)) - θ ^ 2 / 8 * (if π.symm i ≤ o.1 then 1 else 0))) ≤ 1 := by
                  cases n with
                  | zero => omega
                  | succ m =>
                    have hh := hlaw_mgf m (fun j => inst.μ (π j)) inst.q
                      (fun j => inst.μ_mem (π j)) inst.q_mem (π.symm i) θ
                    simpa only [hreal_law, Equiv.apply_symm_apply] using hh
                have hKmgf (i : Fin n) (h : List (Step n 1)) (θ : ℝ) :
                    (∑ s : Step n 1, K rnk h s * Real.exp
                      (θ * (if s.2.1 = none then (if clicked i h s then 1 else 0) -
                          inst.μ i * (if seen i h s then 1 else 0) else 0) -
                        θ ^ 2 / 8 * (if seen i h s then 1 else 0))) ≤ 1 := by
                  have hinner (a : Action n) :
                      (∑ o : Obs n, obsW inst (rnk h) a o * Real.exp
                        (θ * (if a = none then (if clicked i h (0, a, o) then 1 else 0) -
                            inst.μ i * (if seen i h (0, a, o) then 1 else 0) else 0) -
                          θ ^ 2 / 8 * (if seen i h (0, a, o) then 1 else 0))) ≤ 1 := by
                    cases a with
                    | none =>
                      simpa only [obsW, hclicked_eq, seen, ↓reduceIte] using hrealmgf (rnk h) i θ
                    | some a =>
                      calc
                        _ ≤ ∑ o : Obs n, obsW inst (rnk h) (some a) o * 1 := by
                          apply Finset.sum_le_sum
                          intro o _
                          apply mul_le_mul_of_nonneg_left _ (hobs_nonneg _ _ _)
                          apply Real.exp_le_one_iff.mpr
                          simp only [Option.some_ne_none, ↓reduceIte, mul_zero, zero_sub]
                          split <;> nlinarith [sq_nonneg θ]
                        _ = 1 := by simp only [mul_one, hobs_norm]
                  rw [Fintype.sum_prod_type]
                  simp only [Fin.sum_univ_one]
                  rw [Fintype.sum_prod_type]
                  simp only [K, mul_assoc, ← Finset.mul_sum]
                  calc
                    _ ≤ ∑ a : Action n, (P (PH rnk h) a).toReal * 1 := by
                      apply Finset.sum_le_sum
                      intro a _
                      exact mul_le_mul_of_nonneg_left (hinner a) ENNReal.toReal_nonneg
                    _ = 1 := by simp only [mul_one, hpmf_sum]
                let V (i : Fin n) (θ : ℝ) (t : ℕ) (h : List (Step n 1)) : ℝ :=
                  Real.exp (θ * D i (h.take t) - θ ^ 2 / 8 * N i (h.take t))
                have hVstep (i : Fin n) (θ : ℝ) (t : ℕ) (h : List (Step n 1)) :
                    ∑ s : Step n 1, K rnk h s * V i θ t (h ++ [s]) ≤ V i θ t h := by
                  by_cases ht : t ≤ h.length
                  · have he (s : Step n 1) : V i θ t (h ++ [s]) = V i θ t h := by
                      dsimp only [V]
                      rw [List.take_append_of_le_length ht]
                    simp only [he, ← Finset.sum_mul, hKnorm, one_mul, le_refl]
                  · have htl : h.length + 1 ≤ t := by omega
                    have he (s : Step n 1) : V i θ t (h ++ [s]) = V i θ t h * Real.exp
                        (θ * (if s.2.1 = none then (if clicked i h s then 1 else 0) -
                            inst.μ i * (if seen i h s then 1 else 0) else 0) -
                          θ ^ 2 / 8 * (if seen i h s then 1 else 0)) := by
                      dsimp only [V]
                      rw [List.take_of_length_le (by simpa using htl),
                        List.take_of_length_le (by omega : h.length ≤ t), hDstep, hNstep]
                      push_cast
                      rw [← Real.exp_add]
                      congr 1
                      ring
                    simp only [he]
                    calc
                      _ = V i θ t h * (∑ s : Step n 1, K rnk h s * Real.exp
                          (θ * (if s.2.1 = none then (if clicked i h s then 1 else 0) -
                              inst.μ i * (if seen i h s then 1 else 0) else 0) -
                            θ ^ 2 / 8 * (if seen i h s then 1 else 0))) := by
                        rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro s _
                        ring
                      _ ≤ V i θ t h * 1 := mul_le_mul_of_nonneg_left (hKmgf i h θ) (Real.exp_nonneg _)
                      _ = _ := mul_one _
                let W (τ : Fin T → Step n 1) : ℝ := ∏ s : Fin T, K rnk ((List.ofFn τ).take s) (τ s)
                let E (g : List (Step n 1) → ℝ) : ℝ := ∑ τ : Fin T → Step n 1, W τ * g (List.ofFn τ)
                have hWnonneg (τ : Fin T → Step n 1) : 0 ≤ W τ :=
                  Finset.prod_nonneg (fun s _ => hKnonneg _ _ _)
                have hWnorm : ∑ τ : Fin T → Step n 1, W τ = 1 := by
                  simpa only [List.nil_append] using htree_norm (K rnk) (hKnorm rnk) T []
                have hEV (i : Fin n) (θ : ℝ) (t : ℕ) : E (V i θ t) ≤ 1 := by
                  have hz : V i θ t [] = 1 := by
                    simp [V, D, accum, N, st, AH, farState, FarState.init]
                  simpa only [List.nil_append, hz] using
                    htree_bound (K rnk) (hKnonneg rnk) (V i θ t) (hVstep i θ t) T []
                have hEconst (c : ℝ) : E (fun _ => c) = c := by
                  dsimp [E]
                  rw [← Finset.sum_mul, hWnorm, one_mul]
                have hEscale (c : ℝ) (g : List (Step n 1) → ℝ) : E (fun h => c * g h) = c * E g := by
                  dsimp [E]
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro τ _
                  ring
                have hEsum {β : Type} [Fintype β] (g : β → List (Step n 1) → ℝ) :
                    E (fun h => ∑ b : β, g b h) = ∑ b : β, E (g b) := by
                  dsimp [E]
                  simp only [Finset.mul_sum]
                  exact Finset.sum_comm
                let theta (k : Fin (T + 1)) (b : Bool) : ℝ :=
                  if b then 4 * Real.sqrt (B / (k : ℝ)) else -(4 * Real.sqrt (B / (k : ℝ)))
                let H (h : List (Step n 1)) : ℝ :=
                  ∑ t : Fin (T + 1), ∑ i : Fin n, ∑ k : Fin (T + 1), ∑ b : Bool,
                    Real.exp (-2 * B) * V i (theta k b) t h
                have hHnonneg (h : List (Step n 1)) : 0 ≤ H h := by
                  apply Finset.sum_nonneg
                  intro t _
                  apply Finset.sum_nonneg
                  intro i _
                  apply Finset.sum_nonneg
                  intro k _
                  apply Finset.sum_nonneg
                  intro b _
                  exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
                have hEH : E H ≤ 2 * (n : ℝ) * ((T : ℝ) + 1) ^ 2 * Real.exp (-2 * B) := by
                  change E (fun h => ∑ t : Fin (T + 1), ∑ i : Fin n, ∑ k : Fin (T + 1), ∑ b : Bool,
                    Real.exp (-2 * B) * V i (theta k b) t h) ≤ _
                  simp only [hEsum, hEscale]
                  calc
                    _ ≤ ∑ t : Fin (T + 1), ∑ i : Fin n, ∑ k : Fin (T + 1), ∑ b : Bool,
                        Real.exp (-2 * B) * 1 := by
                      apply Finset.sum_le_sum
                      intro t _
                      apply Finset.sum_le_sum
                      intro i _
                      apply Finset.sum_le_sum
                      intro k _
                      apply Finset.sum_le_sum
                      intro b _
                      exact mul_le_mul_of_nonneg_left (hEV i (theta k b) t) (Real.exp_nonneg _)
                    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
                have hHsingle (t : Fin (T + 1)) (i : Fin n) (k : Fin (T + 1)) (b : Bool)
                    (h : List (Step n 1)) : Real.exp (-2 * B) * V i (theta k b) t h ≤ H h := by
                  have hn (t : Fin (T + 1)) (i : Fin n) (k : Fin (T + 1)) (b : Bool) :
                      0 ≤ Real.exp (-2 * B) * V i (theta k b) t h :=
                    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
                  calc
                    _ ≤ ∑ b : Bool, Real.exp (-2 * B) * V i (theta k b) t h :=
                      Finset.single_le_sum (fun b _ => hn t i k b) (Finset.mem_univ b)
                    _ ≤ ∑ k : Fin (T + 1), ∑ b : Bool, Real.exp (-2 * B) * V i (theta k b) t h :=
                      Finset.single_le_sum (f := fun k : Fin (T + 1) => ∑ b : Bool,
                        Real.exp (-2 * B) * V i (theta k b) t h)
                        (fun k _ => Finset.sum_nonneg (fun b _ => hn t i k b)) (Finset.mem_univ k)
                    _ ≤ ∑ i : Fin n, ∑ k : Fin (T + 1), ∑ b : Bool, Real.exp (-2 * B) * V i (theta k b) t h :=
                      Finset.single_le_sum (f := fun i : Fin n => ∑ k : Fin (T + 1), ∑ b : Bool,
                        Real.exp (-2 * B) * V i (theta k b) t h)
                        (fun i _ => Finset.sum_nonneg (fun k _ =>
                          Finset.sum_nonneg (fun b _ => hn t i k b))) (Finset.mem_univ i)
                    _ ≤ H h := Finset.single_le_sum
                      (f := fun t : Fin (T + 1) => ∑ i : Fin n, ∑ k : Fin (T + 1), ∑ b : Bool,
                        Real.exp (-2 * B) * V i (theta k b) t h)
                      (fun t _ => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ =>
                        Finset.sum_nonneg (fun b _ => hn t i k b)))) (Finset.mem_univ t)
                have hEHsmall : E H ≤ 2 / (T : ℝ) := by
                  have heB : Real.exp B = 2 * ((n : ℝ) * T) ^ 2 := by
                    rw [hBform, Real.exp_log (by positivity)]
                  have he : Real.exp (-2 * B) = 1 / (4 * (n : ℝ) ^ 4 * (T : ℝ) ^ 4) := by
                    rw [show -2 * B = -(B + B) by ring, Real.exp_neg, Real.exp_add, heB]
                    field_simp
                    <;> ring
                  have hn1 : (1 : ℝ) ≤ n := by linarith
                  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
                  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
                    nlinarith [mul_le_mul_of_nonneg_left hn2 (le_of_lt hnpos)]
                  have hden : (T : ℝ) ≤ (n : ℝ) ^ 3 * (T : ℝ) ^ 2 := by
                    nlinarith [mul_le_mul_of_nonneg_right hn3 (sq_nonneg (T : ℝ))]
                  calc
                    E H ≤ 2 * (n : ℝ) * ((T : ℝ) + 1) ^ 2 * Real.exp (-2 * B) := hEH
                    _ ≤ 8 * (n : ℝ) * (T : ℝ) ^ 2 * Real.exp (-2 * B) := by
                      have hh : ((T : ℝ) + 1) ^ 2 ≤ 4 * (T : ℝ) ^ 2 := by nlinarith
                      exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_nonneg _)
                    _ = 2 / ((n : ℝ) ^ 3 * (T : ℝ) ^ 2) := by
                      rw [he]
                      field_simp
                      <;> ring
                    _ ≤ 2 / (T : ℝ) := div_le_div_of_nonneg_left (by norm_num) hTpos hden
                have hbadpoint (h : List (Step n 1)) (hL : h.length ≤ T) (hf : fakes h ≤ F)
                    (hg : ¬ Good h) : 1 ≤ H h := by
                  change ¬ (∀ p : List (Step n 1), p.IsPrefix h → ∀ i : Fin n, 0 < N i p →
                    |(st p).avg i - inst.μ i| ≤ farRadius n T F (st p) i) at hg
                  push_neg at hg
                  obtain ⟨p, hp, i, hNi, hfail⟩ := hg
                  have hpL : p.length ≤ h.length := hp.length_le
                  have hpt : p.length < T + 1 := by omega
                  have hNk : N i p < T + 1 := lt_of_le_of_lt (hNle p i) hpt
                  have hNp : (0 : ℝ) < N i p := by exact_mod_cast hNi
                  obtain ⟨q, hq⟩ := hp
                  have htake : h.take p.length = p := by rw [← hq, List.take_left]
                  have hFp : fakes p ≤ F := by
                    dsimp [fakes] at hf ⊢
                    rw [← hq, List.filter_append, List.length_append] at hf
                    omega
                  have havg : |(st p).avg i - inst.μ i| =
                      |(CL i p : ℝ) - inst.μ i * N i p| / (N i p : ℝ) := by
                    change |(if N i p = 0 then 0 else (CL i p : ℝ) / N i p) - inst.μ i| = _
                    rw [if_neg (Nat.ne_of_gt hNi)]
                    have hh : (CL i p : ℝ) / N i p - inst.μ i =
                        ((CL i p : ℝ) - inst.μ i * N i p) / N i p := by
                      field_simp
                      <;> ring
                    rw [hh, abs_div, abs_of_pos hNp]
                  change Real.sqrt (B / (N i p : ℝ)) + (F : ℝ) / N i p <
                    |(st p).avg i - inst.μ i| at hfail
                  rw [havg] at hfail
                  have hfailmul := (lt_div_iff₀ hNp).mp hfail
                  have hcancel : (F : ℝ) / N i p * N i p = F := div_mul_cancel₀ _ hNp.ne'
                  have htri := abs_add_le ((CL i p : ℝ) - inst.μ i * N i p - D i p) (D i p)
                  have hadd : (CL i p : ℝ) - inst.μ i * N i p - D i p + D i p =
                      (CL i p : ℝ) - inst.μ i * N i p := by ring
                  rw [hadd] at htri
                  have happ := hDapprox p i
                  have hFpR : (fakes p : ℝ) ≤ F := by exact_mod_cast hFp
                  let u := Real.sqrt (B / (N i p : ℝ))
                  have hu : 0 < u := Real.sqrt_pos.2 (div_pos hBpos hNp)
                  have hu2 : u ^ 2 * N i p = B := by
                    rw [Real.sq_sqrt (le_of_lt (div_pos hBpos hNp))]
                    exact div_mul_cancel₀ _ hNp.ne'
                  have hlarge : u * N i p < |D i p| := by
                    dsimp [u]
                    nlinarith only [hfailmul, hcancel, htri, happ, hFpR]
                  let kk : Fin (T + 1) := ⟨N i p, hNk⟩
                  obtain ⟨b, hb1, hb2⟩ : ∃ b : Bool,
                      theta kk b * D i p = 4 * u * |D i p| ∧ (theta kk b) ^ 2 = (4 * u) ^ 2 := by
                    by_cases hd : 0 ≤ D i p
                    · refine ⟨true, ?_, ?_⟩ <;> simp [theta, kk, u, abs_of_nonneg hd]
                    · refine ⟨false, ?_, ?_⟩ <;> simp [theta, kk, u, abs_of_neg (lt_of_not_ge hd)] <;> ring
                  have hpower : 2 * B ≤ theta kk b * D i p - (theta kk b) ^ 2 / 8 * N i p := by
                    rw [hb1, hb2]
                    have hmul := mul_lt_mul_of_pos_left hlarge (by positivity : 0 < 4 * u)
                    nlinarith only [hu2, hmul]
                  have hpot : 1 ≤ Real.exp (-2 * B) * V i (theta kk b) p.length h := by
                    dsimp only [V]
                    rw [htake, ← Real.exp_add]
                    apply Real.one_le_exp_iff.mpr
                    linarith
                  exact le_trans hpot (hHsingle ⟨p.length, hpt⟩ i kk b h)
                let wrong (j i : Fin n) (h : List (Step n 1)) (s : Step n 1) : Prop :=
                  s.2.1 = none ∧ rnk h j = i ∧ j ≤ s.2.2.1
                let count (j i : Fin n) : List (Step n 1) → ℕ :=
                  accum (Step n 1) ℕ (fun h c s => c + if wrong j i h s then 1 else 0) 0
                have hcountstep (j i : Fin n) (h : List (Step n 1)) (s : Step n 1) :
                    count j i (h ++ [s]) = count j i h + if wrong j i h s then 1 else 0 :=
                  hacc_step (Step n 1) ℕ (fun h c s => c + if wrong j i h s then 1 else 0) 0 h s
                have hwrongseen (j i : Fin n) (h : List (Step n 1)) (s : Step n 1)
                    (hw : wrong j i h s) : seen i h s := by
                  dsimp [seen]
                  rw [← hw.2.1, Equiv.symm_apply_apply]
                  exact hw.2.2
                have hcountN : ∀ (h : List (Step n 1)) (j i : Fin n), count j i h ≤ N i h := by
                  intro h
                  induction h using List.reverseRecOn with
                  | nil => intro j i; simp [count, accum, N, st, AH, farState, FarState.init]
                  | append_singleton h s ih =>
                    intro j i
                    rw [hcountstep, hNstep]
                    have hh := ih j i
                    by_cases hw : wrong j i h s
                    · rw [if_pos hw, if_pos (hwrongseen j i h s hw)]
                      omega
                    · rw [if_neg hw]
                      split <;> omega
                have hcountgood : ∀ (h : List (Step n 1)), Good h → ∀ j i : Fin n, j < i →
                    (count j i h : ℝ) ≤ γ j i + 1 := by
                  intro h
                  induction h using List.reverseRecOn with
                  | nil =>
                    intro hg j i hji
                    have hp := hγpos j i hji
                    simp only [count, accum, List.foldl_nil, Nat.cast_zero]
                    linarith
                  | append_singleton h s ih =>
                    intro hg j i hji
                    have hgp := hGoodpre _ _ hg ⟨[s], rfl⟩
                    rw [hcountstep]
                    push_cast
                    by_cases hw : wrong j i h s
                    · rw [if_pos hw]
                      have hcount : (count j i h : ℝ) ≤ N i h := by exact_mod_cast hcountN h j i
                      have hh := hwrong h hgp j i hji hw.2.1
                      linarith
                    · rw [if_neg hw, add_zero]
                      exact ih hgp j i hji
                have hEadd (g f : List (Step n 1) → ℝ) : E (fun h => g h + f h) = E g + E f := by
                  simp only [E, mul_add, Finset.sum_add_distrib]
                have hEcount (j i : Fin n) (hji : j < i) :
                    E (fun h => (count j i h : ℝ)) ≤ γ j i + 3 := by
                  have hp := hγpos j i hji
                  have hpath (τ : Fin T → Step n 1) (hw : W τ ≠ 0) :
                      (count j i (List.ofFn τ) : ℝ) ≤ γ j i + 1 + T * H (List.ofFn τ) := by
                    by_cases hg : Good (List.ofFn τ)
                    · have hh := hcountgood _ hg j i hji
                      have hn := hHnonneg (List.ofFn τ)
                      nlinarith
                    · have hh := hbadpoint (List.ofFn τ) (by simp) (hbudget _ (hsupport τ hw)) hg
                      have hc : (count j i (List.ofFn τ) : ℝ) ≤ T := by
                        exact_mod_cast le_trans (hcountN _ j i) (by simpa using hNle (List.ofFn τ) i)
                      nlinarith
                  have hh : E (fun h => (count j i h : ℝ)) ≤ E (fun h => γ j i + 1 + T * H h) := by
                    apply Finset.sum_le_sum
                    intro τ _
                    by_cases hw : W τ = 0
                    · simp only [hw, zero_mul, le_refl]
                    · exact mul_le_mul_of_nonneg_left (hpath τ hw) (hWnonneg τ)
                  rw [hEadd (fun _ => γ j i + 1) (fun h => (T : ℝ) * H h), hEconst, hEscale (T : ℝ) H] at hh
                  have he := mul_le_mul_of_nonneg_left hEHsmall (le_of_lt hTpos)
                  have heq : (T : ℝ) * (2 / (T : ℝ)) = 2 := by field_simp
                  rw [heq] at he
                  linarith
                have hEfakes : E (fun h => (fakes h : ℝ)) ≤ F := by
                  rw [← hEconst (F : ℝ)]
                  apply Finset.sum_le_sum
                  intro τ _
                  by_cases hw : W τ = 0
                  · simp only [hw, zero_mul, le_refl]
                  · apply mul_le_mul_of_nonneg_left _ (hWnonneg τ)
                    change (fakes (List.ofFn τ) : ℝ) ≤ (F : ℝ)
                    exact_mod_cast hbudget (List.ofFn τ) (hsupport τ hw)
                let M (r : List (Step n 1) → Equiv.Perm (Fin n)) (h : List (Step n 1))
                    (g : Step n 1 → ℝ) : ℝ := ∑ s : Step n 1, K r h s * g s
                have hMadd (r) (h) (g f : Step n 1 → ℝ) :
                    M r h (fun s => g s + f s) = M r h g + M r h f := by
                  simp only [M, mul_add, Finset.sum_add_distrib]
                have hMsub (r) (h) (g f : Step n 1 → ℝ) :
                    M r h (fun s => g s - f s) = M r h g - M r h f := by
                  simp only [M, mul_sub, Finset.sum_sub_distrib]
                have hMscale (r) (h) (c : ℝ) (g : Step n 1 → ℝ) :
                    M r h (fun s => c * g s) = c * M r h g := by
                  dsimp [M]
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro s _
                  ring
                have hMsum {β : Type} (r) (h) (S : Finset β) (g : β → Step n 1 → ℝ) :
                    M r h (fun s => ∑ b ∈ S, g b s) = ∑ b ∈ S, M r h (g b) := by
                  dsimp [M]
                  simp only [Finset.mul_sum]
                  exact Finset.sum_comm
                have hMconst (r) (h) (c : ℝ) : M r h (fun _ => c) = c := by
                  dsimp [M]
                  rw [← Finset.sum_mul, hKnorm, one_mul]
                have hMreal (r) (h) (g : Obs n → ℝ) :
                    M r h (fun s => if s.2.1 = none then g s.2.2 else 0) =
                      (P (PH r h) none).toReal * (∑ o : Obs n, realW inst (r h) o * g o) := by
                  dsimp only [M]
                  rw [Fintype.sum_prod_type]
                  simp only [Fin.sum_univ_one]
                  rw [Fintype.sum_prod_type, Fintype.sum_option]
                  simp only [K, Option.some_ne_none, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
                  simp only [obsW, mul_assoc, ← Finset.mul_sum]
                have hMclick (r) (h) : M r h realClick = (P (PH r h) none).toReal *
                    value n (fun j => inst.μ (r h j)) inst.q := by
                  have he (s : Step n 1) : realClick s = if s.2.1 = none then
                      (if s.2.2.2 = true then 1 else 0) else 0 := by
                    by_cases ha : s.2.1 = none <;> simp [realClick, ha]
                  rw [funext he, hMreal r h (fun o => if o.2 = true then 1 else 0)]
                  congr 1
                  simp only [hreal_law, Fintype.sum_prod_type, Fintype.sum_bool, law,
                    Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
                  rfl
                have hMfake (r) (h) : M r h (fun s => if s.2.1.isSome then 1 else 0) =
                    1 - (P (PH r h) none).toReal := by
                  have he (s : Step n 1) : (if s.2.1.isSome then (1 : ℝ) else 0) =
                      1 - (if s.2.1 = none then 1 else 0) := by
                    cases ha : s.2.1 <;> simp [ha]
                  simp_rw [he]
                  rw [hMsub, hMconst, hMreal r h (fun _ => 1)]
                  have hh : ∑ o : Obs n, realW inst (r h) o = 1 := hobs_norm (r h) none
                  simp only [mul_one, hh]
                have hmass (r) (h) : (P (PH r h) none).toReal ∈ Set.Icc (0 : ℝ) 1 := by
                  refine ⟨ENNReal.toReal_nonneg, ?_⟩
                  have hh := Finset.single_le_sum (f := fun a : Action n => (P (PH r h) a).toReal)
                    (fun a _ => ENNReal.toReal_nonneg) (Finset.mem_univ none)
                  simpa only [hpmf_sum] using hh
                have hMwrong (h) (j i : Fin n) : M rnk h (fun s => if wrong j i h s then 1 else 0) =
                    (P (PH rnk h) none).toReal *
                      (if rnk h j = i then sv n (fun j => inst.μ (rnk h j)) inst.q j else 0) := by
                  have he (s : Step n 1) : (if wrong j i h s then (1 : ℝ) else 0) =
                      if s.2.1 = none then (if rnk h j = i then (if j ≤ s.2.2.1 then 1 else 0) else 0) else 0 := by
                    by_cases ha : s.2.1 = none <;> by_cases hr : rnk h j = i <;>
                      by_cases ho : j ≤ s.2.2.1 <;> simp [wrong, ha, hr, ho]
                  simp_rw [he]
                  rw [hMreal rnk h (fun o => if rnk h j = i then (if j ≤ o.1 then 1 else 0) else 0)]
                  by_cases hr : rnk h j = i
                  · simp only [hr, ↓reduceIte, hreal_law, hlaw_feedback]
                  · simp only [hr, ↓reduceIte, mul_zero, Finset.sum_const_zero]
                let R0 : ℝ := value n inst.μ inst.q
                let RR (h : List (Step n 1)) : ℝ := value n (fun j => inst.μ (rnk h j)) inst.q
                let S (h : List (Step n 1)) : ℝ := ∑ j : Fin n, ∑ i ∈ Finset.Ioi j,
                  gap inst j i * (if rnk h j = i then sv n (fun j => inst.μ (rnk h j)) inst.q j else 0)
                have hR0 : R0 ∈ Set.Icc (0 : ℝ) 1 := hvalue_bounds n inst.μ inst.q inst.μ_mem inst.q_mem
                have hpair (h : List (Step n 1)) (j : Fin n) :
                    (∑ i ∈ Finset.Ioi j, gap inst j i *
                      (if rnk h j = i then sv n (fun j => inst.μ (rnk h j)) inst.q j else 0)) =
                    sv n (fun j => inst.μ (rnk h j)) inst.q j * max (inst.μ j - inst.μ (rnk h j)) 0 := by
                  by_cases hj : j < rnk h j
                  · rw [Finset.sum_eq_single (rnk h j)]
                    · have hd := hgap_pos j (rnk h j) hj
                      dsimp [gap] at hd
                      rw [if_pos rfl, max_eq_left (le_of_lt hd)]
                      dsimp [gap]
                      ring
                    · intro i hi hne
                      rw [if_neg (Ne.symm hne), mul_zero]
                    · intro hne
                      exact False.elim (hne (Finset.mem_Ioi.mpr hj))
                  · have hsum : (∑ i ∈ Finset.Ioi j, gap inst j i *
                        (if rnk h j = i then sv n (fun j => inst.μ (rnk h j)) inst.q j else 0)) = 0 := by
                      apply Finset.sum_eq_zero
                      intro i hi
                      have hne : rnk h j ≠ i := by
                        intro he
                        rw [he] at hj
                        exact hj (Finset.mem_Ioi.mp hi)
                      simp only [hne, ↓reduceIte, mul_zero]
                    have hμj : inst.μ j ≤ inst.μ (rnk h j) := hμ.antitone (le_of_not_gt hj)
                    rw [hsum, max_eq_right (sub_nonpos.mpr hμj), mul_zero]
                have hvalue_gap (h : List (Step n 1)) : R0 - RR h ≤ S h := by
                  have hh := hvalue_lip n inst.μ (fun j => inst.μ (rnk h j)) inst.q
                    inst.μ_mem (fun j => inst.μ_mem (rnk h j)) inst.q_mem
                  have he : S h = ∑ j : Fin n,
                      sv n (fun j => inst.μ (rnk h j)) inst.q j * max (inst.μ j - inst.μ (rnk h j)) 0 := by
                    apply Finset.sum_congr rfl
                    intro j _
                    exact hpair h j
                  rwa [← he] at hh
                let roundcost (h : List (Step n 1)) (s : Step n 1) : ℝ :=
                  realClick s + (if s.2.1.isSome then 1 else 0) +
                    ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, gap inst j i * (if wrong j i h s then 1 else 0)
                have hroundmean (h : List (Step n 1)) : M rnk h (roundcost h) =
                    (P (PH rnk h) none).toReal * RR h + (1 - (P (PH rnk h) none).toReal) +
                      (P (PH rnk h) none).toReal * S h := by
                  dsimp only [roundcost]
                  simp only [hMadd, hMsum, hMscale, hMclick, hMfake, hMwrong]
                  congr 1
                  dsimp only [S]
                  simp only [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
                have hroundlower (h : List (Step n 1)) : R0 ≤ M rnk h (roundcost h) := by
                  rw [hroundmean]
                  have hh := hvalue_gap h
                  have hp := hmass rnk h
                  have h1 := mul_nonneg hp.1 (show 0 ≤ RR h + S h - R0 by linarith)
                  have h2 := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hR0.2)
                  nlinarith only [h1, h2]
                let rewardL (h : List (Step n 1)) : ℝ := (h.map realClick).sum
                have hrewstep (h : List (Step n 1)) (s : Step n 1) :
                    rewardL (h ++ [s]) = rewardL h + realClick s := by
                  simp [rewardL, List.map_append, List.sum_append]
                have hrewzero : rewardL [] = 0 := rfl
                have hrewFn (τ : Fin T → Step n 1) : rewardL (List.ofFn τ) = reward τ := by
                  simp [rewardL, List.map_ofFn, List.sum_ofFn, reward]
                let Z (h : List (Step n 1)) : ℝ := -(rewardL h + (fakes h : ℝ) +
                  ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, gap inst j i * (count j i h : ℝ))
                have hZapp (h : List (Step n 1)) (s : Step n 1) :
                    Z (h ++ [s]) = Z h - roundcost h s := by
                  dsimp only [Z, roundcost]
                  rw [hrewstep, hfstep]
                  simp only [hcountstep]
                  push_cast
                  simp only [mul_add, Finset.sum_add_distrib]
                  ring
                have hZzero : Z [] = 0 := by simp [Z, rewardL, fakes, count, accum]
                have hZdrift (h : List (Step n 1)) :
                    ∑ s : Step n 1, K rnk h s * Z (h ++ [s]) ≤ Z h + -R0 := by
                  simp only [hZapp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hKnorm, one_mul]
                  change Z h - M rnk h (roundcost h) ≤ Z h + -R0
                  linarith [hroundlower h]
                have hEZbound : E Z ≤ -(T * R0) := by
                  have hh := htree_drift (K rnk) (hKnonneg rnk) (hKnorm rnk) Z (-R0) hZdrift T []
                  simpa only [List.nil_append, hZzero, zero_add, mul_neg] using hh
                have hEneg (g : List (Step n 1) → ℝ) : E (fun h => -g h) = -E g := by
                  simp only [E, mul_neg, Finset.sum_neg_distrib]
                have hEsum_finset {β : Type} (S : Finset β) (g : β → List (Step n 1) → ℝ) :
                    E (fun h => ∑ b ∈ S, g b h) = ∑ b ∈ S, E (g b) := by
                  dsimp [E]
                  simp only [Finset.mul_sum]
                  exact Finset.sum_comm
                have hEZ : E Z = -(E rewardL + E (fun h => (fakes h : ℝ)) +
                    ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, gap inst j i * E (fun h => (count j i h : ℝ))) := by
                  simp only [Z, hEneg, hEadd, hEsum_finset, hEscale]
                have htotal : (T : ℝ) * R0 ≤ E rewardL + F +
                    ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, gap inst j i * (γ j i + 3) := by
                  rw [hEZ] at hEZbound
                  have hsum : (∑ j : Fin n, ∑ i ∈ Finset.Ioi j, gap inst j i *
                      E (fun h => (count j i h : ℝ))) ≤
                      ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, gap inst j i * (γ j i + 3) := by
                    apply Finset.sum_le_sum
                    intro j _
                    apply Finset.sum_le_sum
                    intro i hi
                    exact mul_le_mul_of_nonneg_left (hEcount j i (Finset.mem_Ioi.mp hi))
                      (le_of_lt (hgap_pos j i (Finset.mem_Ioi.mp hi)))
                  linarith
                let r0 : List (Step n 1) → Equiv.Perm (Fin n) := fun _ => 1
                have hoptstep (h : List (Step n 1)) :
                    ∑ s : Step n 1, K r0 h s * rewardL (h ++ [s]) ≤ rewardL h + R0 := by
                  simp only [hrewstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hKnorm, one_mul]
                  have hc : M r0 h realClick = (P (PH r0 h) none).toReal * R0 := hMclick r0 h
                  change rewardL h + M r0 h realClick ≤ _
                  rw [hc]
                  have hh := mul_le_mul_of_nonneg_right (hmass r0 h).2 hR0.1
                  linarith only [hh]
                have hopt : expect inst P (optAlg n) T reward ≤ (T : ℝ) * R0 := by
                  have hh := htree_drift (K r0) (hKnonneg r0) (hKnorm r0) rewardL R0 hoptstep T []
                  unfold expect
                  simp_rw [hmodel (optAlg n) (by intro h l; rfl) r0 (by intro h; rfl)]
                  simpa only [List.nil_append, hrewFn, hrewzero, zero_add] using hh
                have hfarE : expect inst P (far n T F tb fb) T reward = E rewardL := by
                  unfold expect
                  change (∑ τ : Fin T → Step n 1, trajW inst P (far n T F tb fb) T τ * reward τ) =
                    ∑ τ : Fin T → Step n 1, W τ * rewardL (List.ofFn τ)
                  apply Finset.sum_congr rfl
                  intro τ _
                  rw [hmodel (far n T F tb fb) (by intro h l; rfl) rnk (by intro h; rfl), hrewFn]
                have hreg : regret inst P (far n T F tb fb) T ≤
                    F + ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, gap inst j i * (γ j i + 3) := by
                  unfold regret
                  rw [hfarE]
                  linarith
                let L : ℝ := Real.log ((n : ℝ) * T)
                have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
                  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
                  rw [Real.log_inv] at hh
                  norm_num at hh
                  linarith
                have hlogL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
                have hLhalf : (1 / 2 : ℝ) ≤ L := le_trans hlog2 hlogL
                have hBL : B ≤ 3 * L := by
                  rw [hBform, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
                  change Real.log 2 + 2 * L ≤ 3 * L
                  linarith
                have hper (j i : Fin n) (hji : j < i) :
                    gap inst j i * (γ j i + 3) ≤ 200 * L / gap inst j i + 8 * (F : ℝ) := by
                  have hd := hgap_pos j i hji
                  have hd1 : gap inst j i ≤ 1 := by
                    dsimp [gap]
                    linarith [(inst.μ_mem j).2, (inst.μ_mem i).1]
                  have he : gap inst j i * (γ j i + 3) = 64 * B / gap inst j i + 8 * (F : ℝ) + 3 * gap inst j i := by
                    dsimp [γ]
                    field_simp
                    <;> ring
                  rw [he]
                  have h1 : 64 * B / gap inst j i ≤ 192 * L / gap inst j i :=
                    div_le_div_of_nonneg_right (by linarith) (le_of_lt hd)
                  have h2 : 3 * gap inst j i ≤ 8 * L / gap inst j i := by
                    apply (le_div_iff₀ hd).mpr
                    nlinarith [mul_nonneg (le_of_lt hd) (sub_nonneg.mpr hd1)]
                  have h3 : 192 * L / gap inst j i + 8 * L / gap inst j i = 200 * L / gap inst j i := by ring
                  linarith
                have hfakesum : (∑ j : Fin n, ∑ i ∈ Finset.Ioi j, (8 : ℝ) * F) ≤
                    8 * (n : ℝ) ^ 2 * F := by
                  calc
                    _ ≤ ∑ j : Fin n, ∑ i : Fin n, (8 : ℝ) * F := by
                      apply Finset.sum_le_sum
                      intro j _
                      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                        (fun i _ _ => by positivity)
                    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
                have hsum : (∑ j : Fin n, ∑ i ∈ Finset.Ioi j, gap inst j i * (γ j i + 3)) ≤
                    200 * (∑ j : Fin n, ∑ i ∈ Finset.Ioi j, L / gap inst j i) + 8 * (n : ℝ) ^ 2 * F := by
                  calc
                    _ ≤ ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, (200 * L / gap inst j i + 8 * (F : ℝ)) := by
                      apply Finset.sum_le_sum
                      intro j _
                      apply Finset.sum_le_sum
                      intro i hi
                      exact hper j i (Finset.mem_Ioi.mp hi)
                    _ ≤ _ := by
                      simp only [Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum]
                      simp only [← Finset.mul_sum] at hfakesum
                      linarith only [hfakesum]
                have hnF : (F : ℝ) ≤ (n : ℝ) ^ 2 * F := by
                  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
                  exact le_mul_of_one_le_left (by positivity) hn2
                have hnF0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * F := by positivity
                change regret inst P (far n T F tb fb) T ≤
                  10000 * ((n : ℝ) ^ 2 * F + ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, L / gap inst j i)
                nlinarith only [hreg, hsum, hnF, hnF0, hsum_nonneg]
