-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:04:32.786817+00:00
-- url     : https://prove2.me/submissions/6541b86f-67be-4c82-96d4-f3e79dac6527

import Mathlib
import Definitions.hex_f7.hex_1b.Def_BatchedFacilityLocation_Nonuniform_Batched
import Theorems.hex_46.hex_9d.Thm_BatchedFacilityLocation_Nonuniform_observation_2_2
import Theorems.hex_8a.hex_4a.Thm_BatchedFacilityLocation_Nonuniform_theorem_4_1_first_assertion
universe u
open MeasureTheory
open scoped ENNReal
namespace BFLBridge
open List
section Generic
variable {α : Type*} [DecidableEq α]
def ilv : List α → List α → List (List α)
  | [], Q => [Q]
  | a :: A, [] => [a :: A]
  | a :: A, b :: Q => (ilv A (b :: Q)).map (a :: ·) ++ (ilv (a :: A) Q).map (b :: ·)
termination_by A Q => A.length + Q.length
theorem length_ilv : ∀ (A Q : List α), (ilv A Q).length = (A.length + Q.length).choose A.length
  | [], Q => by simp [ilv]
  | a :: A, [] => by simp [ilv]
  | a :: A, b :: Q => by
    rw [ilv, length_append, length_map, length_map, length_ilv A (b :: Q), length_ilv (a :: A) Q]
    simp only [length_cons]
    rw [show A.length + 1 + (Q.length + 1) = (A.length + Q.length + 1) + 1 by omega,
      Nat.choose_succ_succ]
    congr 2 <;> omega
termination_by A Q => A.length + Q.length
theorem mem_ilv (q : α → Bool) : ∀ (A Q : List α), (∀ a ∈ A, q a = true) → (∀ b ∈ Q, q b = false) →
    ∀ P, P ∈ ilv A Q ↔ P.filter q = A ∧ P.filter (fun x => !q x) = Q
  | [], Q, _, hQ, P => by
    simp only [ilv, mem_singleton]
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [filter_eq_nil_iff]; intro x hx; simp [hQ x hx]
      · rw [filter_eq_self]; intro x hx; simp [hQ x hx]
    · rintro ⟨h1, h2⟩
      rw [← h2, eq_comm, filter_eq_self]
      intro x hx
      rw [filter_eq_nil_iff] at h1
      simpa using h1 x hx
  | a :: A, [], hA, _, P => by
    simp only [ilv, mem_singleton]
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [filter_eq_self]; intro x hx; simp [hA x hx]
      · rw [filter_eq_nil_iff]; intro x hx; simp [hA x hx]
    · rintro ⟨h1, h2⟩
      rw [← h1, eq_comm, filter_eq_self]
      intro x hx
      rw [filter_eq_nil_iff] at h2
      simpa using h2 x hx
  | a :: A, b :: Q, hA, hQ, P => by
    have ha : q a = true := hA a mem_cons_self
    have hb : q b = false := hQ b mem_cons_self
    have IH1 := mem_ilv q A (b :: Q) (fun x hx => hA x (mem_cons_of_mem _ hx)) hQ
    have IH2 := mem_ilv q (a :: A) Q hA (fun x hx => hQ x (mem_cons_of_mem _ hx))
    rw [ilv, mem_append, mem_map, mem_map]
    constructor
    · rintro (⟨P', hP', rfl⟩ | ⟨P', hP', rfl⟩)
      · rw [IH1] at hP'
        simp [filter_cons, ha, hP'.1, hP'.2]
      · rw [IH2] at hP'
        simp [filter_cons, hb, hP'.1, hP'.2]
    · rintro ⟨h1, h2⟩
      cases P with
      | nil => simp at h1
      | cons x P' =>
        by_cases hx : q x = true
        · left
          simp only [filter_cons, hx, if_true, Bool.not_true, Bool.false_eq_true, if_false,
            cons.injEq] at h1 h2
          refine ⟨P', ?_, by rw [h1.1]⟩
          rw [IH1]; exact ⟨h1.2, h2⟩
        · right
          have hx' : q x = false := by simpa using hx
          simp only [filter_cons, hx', Bool.false_eq_true, if_false, Bool.not_false, if_true,
            cons.injEq] at h1 h2
          refine ⟨P', ?_, by rw [h2.1]⟩
          rw [IH2]; exact ⟨h1, h2.2⟩
termination_by A Q => A.length + Q.length
theorem nodup_ilv (q : α → Bool) : ∀ (A Q : List α), (∀ a ∈ A, q a = true) →
    (∀ b ∈ Q, q b = false) → (ilv A Q).Nodup
  | [], Q, _, _ => by simp [ilv]
  | a :: A, [], _, _ => by simp [ilv]
  | a :: A, b :: Q, hA, hQ => by
    have ha : q a = true := hA a mem_cons_self
    have hb : q b = false := hQ b mem_cons_self
    have IH1 := nodup_ilv q A (b :: Q) (fun x hx => hA x (mem_cons_of_mem _ hx)) hQ
    have IH2 := nodup_ilv q (a :: A) Q hA (fun x hx => hQ x (mem_cons_of_mem _ hx))
    rw [ilv, nodup_append]
    refine ⟨IH1.map (fun _ _ h => (cons.inj h).2), IH2.map (fun _ _ h => (cons.inj h).2), ?_⟩
    intro x hx y hy hxy
    rw [mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    have := (cons.inj hxy).1
    subst this
    simp [ha] at hb
termination_by A Q => A.length + Q.length
theorem sum_map_flatMap {β γ : Type*} (l : List β) (F : β → List γ) (g : γ → ℝ≥0∞) :
    ((l.flatMap F).map g).sum = (l.map (fun x => ((F x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [flatMap_cons, sum_append, ih]
theorem sum_perms_filter (L : List α) (hL : L.Nodup) (q : α → Bool)
    (H : List α → List α → ℝ≥0∞) :
    ((permutations L).map (fun P => H (P.filter q) (P.filter (fun x => !q x)))).sum =
      ((L.length.choose (L.filter q).length : ℕ) : ℝ≥0∞) *
        ((permutations (L.filter q)).map (fun A =>
          ((permutations (L.filter (fun x => !q x))).map (fun Q => H A Q)).sum)).sum := by
  set L₁ := L.filter q
  set L₂ := L.filter (fun x => !q x)
  have hA : ∀ A ∈ permutations L₁, ∀ a ∈ A, q a = true := by
    intro A hA a ha
    rw [mem_permutations] at hA
    have := hA.subset ha
    simp [L₁, mem_filter] at this
    exact this.2
  have hQ : ∀ Q ∈ permutations L₂, ∀ b ∈ Q, q b = false := by
    intro Q hQ b hb
    rw [mem_permutations] at hQ
    have := hQ.subset hb
    simp [L₂, mem_filter] at this
    exact this.2
  set R := (permutations L₁).flatMap (fun A => (permutations L₂).flatMap (fun Q => ilv A Q))
  have hmemR : ∀ P, P ∈ R ↔ P.filter q ~ L₁ ∧ P.filter (fun x => !q x) ~ L₂ := by
    intro P
    simp only [R, mem_flatMap]
    constructor
    · rintro ⟨A, hA', Q, hQ', hP⟩
      rw [mem_ilv q A Q (hA A hA') (hQ Q hQ')] at hP
      rw [hP.1, hP.2]
      exact ⟨(mem_permutations.1 hA'), (mem_permutations.1 hQ')⟩
    · rintro ⟨h1, h2⟩
      refine ⟨_, mem_permutations.2 h1, _, mem_permutations.2 h2, ?_⟩
      rw [mem_ilv q _ _ (hA _ (mem_permutations.2 h1)) (hQ _ (mem_permutations.2 h2))]
      exact ⟨rfl, rfl⟩
  have hnd1 : L₁.Nodup := hL.filter _
  have hnd2 : L₂.Nodup := hL.filter _
  have hRnd : R.Nodup := by
    rw [nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro A hA'
      rw [nodup_flatMap]
      refine ⟨fun Q hQ' => nodup_ilv q A Q (hA A hA') (hQ Q hQ'), ?_⟩
      refine (nodup_permutations _ hnd2).imp_of_mem ?_
      intro Q Q' hQ1 hQ2 hne P hP hP'
      rw [mem_ilv q A Q (hA A hA') (hQ Q hQ1)] at hP
      rw [mem_ilv q A Q' (hA A hA') (hQ Q' hQ2)] at hP'
      exact hne (hP.2.symm.trans hP'.2)
    · refine (nodup_permutations _ hnd1).imp_of_mem ?_
      intro A A' hA1 hA2 hne P hP hP'
      simp only [mem_flatMap] at hP hP'
      obtain ⟨Q, hQ1, hP⟩ := hP
      obtain ⟨Q', hQ2, hP'⟩ := hP'
      rw [mem_ilv q A Q (hA A hA1) (hQ Q hQ1)] at hP
      rw [mem_ilv q A' Q' (hA A' hA2) (hQ Q' hQ2)] at hP'
      exact hne (hP.1.symm.trans hP'.1)
  have hperm : permutations L ~ R := by
    rw [perm_ext_iff_of_nodup (nodup_permutations _ hL) hRnd]
    intro P
    rw [mem_permutations, hmemR]
    constructor
    · intro h; exact ⟨h.filter _, h.filter _⟩
    · rintro ⟨h1, h2⟩
      exact ((filter_append_perm q P).symm.trans (h1.append h2)).trans (filter_append_perm q L)
  have hlen : L.length = L₁.length + L₂.length := length_eq_length_filter_add q
  rw [(hperm.map _).sum_eq, sum_map_flatMap, ← sum_map_mul_left]
  congr 1
  apply map_congr_left
  intro A hA'
  rw [sum_map_flatMap, ← sum_map_mul_left]
  congr 1
  apply map_congr_left
  intro Q hQ'
  have hc : ∀ P ∈ ilv A Q, H (P.filter q) (P.filter (fun x => !q x)) = H A Q := by
    intro P hP
    rw [mem_ilv q A Q (hA A hA') (hQ Q hQ')] at hP
    rw [hP.1, hP.2]
  rw [map_congr_left hc, map_const', sum_replicate, length_ilv, nsmul_eq_mul,
    (mem_permutations.1 hA').length_eq, (mem_permutations.1 hQ').length_eq, ← hlen]
noncomputable def sAvg {β : Type*} : List (List β) → (List β → ℝ≥0∞) → ℝ≥0∞
  | [], g => g []
  | l :: Ls, g =>
      ((l.permutations.map (fun p => sAvg Ls (fun r => g (p ++ r)))).sum) /
        (l.length.factorial : ℝ≥0∞)
theorem sAvg_map {β γ : Type*} (h : β → γ) :
    ∀ (Ls : List (List β)) (g : List γ → ℝ≥0∞),
      sAvg (Ls.map (map h)) g = sAvg Ls (fun r => g (r.map h))
  | [], g => by simp [sAvg]
  | l :: Ls, g => by
    simp only [List.map_cons, sAvg, length_map]
    congr 1
    rw [← map_permutations, map_map]
    congr 1
    apply map_congr_left
    intro p _
    simp only [Function.comp, sAvg_map h Ls, map_append]
theorem sAvg_singletons {β : Type*} : ∀ (xs : List β) (g : List β → ℝ≥0∞),
    sAvg (xs.map (fun x => [x])) g = g xs
  | [], g => by simp [sAvg]
  | x :: xs, g => by
    have hp : permutations [x] = [[x]] := by simp [List.permutations]
    simp only [List.map_cons, sAvg, hp, map_cons, map_nil, sum_cons, sum_nil, add_zero,
      length_singleton, Nat.factorial_one, Nat.cast_one, div_one]
    rw [sAvg_singletons xs]
    rfl
theorem sum_perms_blocks : ∀ (qs : List (α → Bool)) (L : List α), L.Nodup →
    qs.Pairwise (fun q q' => ∀ x ∈ L, q x = true → q' x = false) →
    ∀ (G : List α → ℝ≥0∞),
    ((permutations L).map (fun P => G (qs.flatMap (fun q => P.filter q)))).sum =
      (L.length.factorial : ℝ≥0∞) * sAvg (qs.map (fun q => L.filter q)) G
  | [], L, _, _, G => by
    simp [sAvg, map_const', sum_replicate, length_permutations, nsmul_eq_mul]
  | q :: qs, L, hL, hd, G => by
    rw [pairwise_cons] at hd
    obtain ⟨hq, hd⟩ := hd
    have hfl : ∀ M : List α, (∀ x ∈ M, x ∈ L) → ∀ q' ∈ qs,
        (M.filter (fun x => !q x)).filter q' = M.filter q' := by
      intro M hM q' hq'
      rw [filter_filter]
      apply filter_congr
      intro x hx
      by_cases h' : q' x = true
      · have := hq q' hq' x (hM x hx)
        cases hqx : q x
        · simp [h']
        · simp [hqx] at this; simp [this] at h'
      · simp at h'; simp [h']
    have step1 : ((permutations L).map (fun P => G ((q :: qs).flatMap (fun q => P.filter q)))) =
        (permutations L).map (fun P => (fun A Q => G (A ++ qs.flatMap (fun q' => Q.filter q')))
          (P.filter q) (P.filter (fun x => !q x))) := by
      apply map_congr_left
      intro P hP
      have hPL : ∀ x ∈ P, x ∈ L := fun x hx => (mem_permutations.1 hP).subset hx
      simp only [flatMap_cons]
      congr 2
      apply flatMap_congr
      intro q' hq'
      exact (hfl P hPL q' hq').symm
    rw [step1, sum_perms_filter L hL q (fun A Q => G (A ++ qs.flatMap (fun q' => Q.filter q')))]
    have hL2 : (L.filter (fun x => !q x)).Nodup := hL.filter _
    have hd2 : qs.Pairwise (fun r r' => ∀ x ∈ (L.filter (fun x => !q x)), r x = true → r' x = false) :=
      hd.imp (fun h x hx => h x (mem_of_mem_filter hx))
    have hIH : ∀ A, ((permutations (L.filter (fun x => !q x))).map (fun Q => G (A ++ qs.flatMap (fun q' => Q.filter q')))).sum
        = ((L.filter (fun x => !q x)).length.factorial : ℝ≥0∞) * sAvg (qs.map (fun q => L.filter q)) (fun r => G (A ++ r)) := by
      intro A
      rw [sum_perms_blocks qs (L.filter (fun x => !q x)) hL2 hd2 (fun r => G (A ++ r))]
      congr 2
      apply map_congr_left
      intro q' hq'
      exact hfl L (fun x hx => hx) q' hq'
    simp only [hIH]
    rw [sum_map_mul_left]
    simp only [List.map_cons, sAvg]
    have hlen : L.length = (L.filter q).length + (L.filter (fun x => !q x)).length := length_eq_length_filter_add q
    have hfac : (L.length.factorial : ℝ≥0∞) =
        ((L.filter q).length.factorial : ℝ≥0∞) * ((L.length.choose (L.filter q).length : ℕ) : ℝ≥0∞) *
          ((L.filter (fun x => !q x)).length.factorial : ℝ≥0∞) := by
      have := Nat.choose_mul_factorial_mul_factorial (n := L.length) (k := (L.filter q).length) (by omega)
      rw [show L.length - (L.filter q).length = (L.filter (fun x => !q x)).length by omega] at this
      rw [← this]; push_cast; ring
    set Y := (map (fun p => sAvg (map (fun q => filter q L) qs) fun r => G (p ++ r))
      (permutations (L.filter q))).sum
    have h0 : ((L.filter q).length.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have ht : ((L.filter q).length.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hY : ((L.filter q).length.factorial : ℝ≥0∞) * (Y / ((L.filter q).length.factorial : ℝ≥0∞)) = Y :=
      ENNReal.mul_div_cancel h0 ht
    rw [hfac, show ∀ a b c d : ℝ≥0∞, a * b * c * d = b * c * (a * d) by intros; ring, hY]
    ring
end Generic
section Model
open BatchedFacilityLocation.Nonuniform MeasureTheory
variable {S : Type*} [Fintype S] [MetricSpace S]
theorem shuffleAvg_eq_sAvg : ∀ (Ls : List (List S)) (g : List S → ℝ≥0∞),
    shuffleAvg Ls g = sAvg Ls g
  | [], g => by simp [shuffleAvg, sAvg]
  | l :: Ls, g => by
    simp only [shuffleAvg, sAvg]
    congr 2
    apply map_congr_left
    intro p _
    exact shuffleAvg_eq_sAvg Ls _
theorem sum_perm_ofFn {n : ℕ} (φ : List (Fin n) → ℝ≥0∞) :
    ∑ τ : Equiv.Perm (Fin n), φ (List.ofFn τ.symm) =
      ((permutations (finRange n)).map φ).sum := by
  rw [← List.sum_toFinset _ (nodup_permutations _ (nodup_finRange n))]
  apply Finset.sum_bij (fun τ _ => List.ofFn τ.symm)
  · intro τ _
    rw [List.mem_toFinset, mem_permutations,
      perm_ext_iff_of_nodup (nodup_ofFn.2 τ.symm.injective) (nodup_finRange n)]
    intro k
    simp only [mem_ofFn, mem_finRange, iff_true]
    exact ⟨τ k, by simp⟩
  · intro τ _ τ' _ h
    have h' := List.ofFn_injective h
    apply Equiv.symm_bijective.injective
    ext k
    exact congrArg Fin.val (congrFun h' k)
  · intro P hP
    rw [List.mem_toFinset, mem_permutations] at hP
    have hlen : P.length = n := by simpa using hP.length_eq
    have hnd : P.Nodup := hP.nodup_iff.2 (nodup_finRange n)
    let g : Fin n → Fin n := fun k => P.get (Fin.cast hlen.symm k)
    have hg : Function.Injective g := by
      intro a b hab
      have := (nodup_iff_injective_get.1 hnd) hab
      exact Fin.cast_injective _ this
    refine ⟨(Equiv.ofBijective g hg.bijective_of_finite).symm, Finset.mem_univ _, ?_⟩
    simp only [Equiv.symm_symm]
    apply List.ext_get (by simp [hlen])
    intro i h1 h2
    simp [g]
  · intro τ _; rfl
theorem arrivalKey_lt_of_lt (I : Instance S) (σ : Equiv.Perm (Fin I.B))
    (τ : Equiv.Perm (Fin I.n)) {i j : Fin I.n} (h : σ (I.batch i) < σ (I.batch j)) :
    arrivalKey I σ τ i < arrivalKey I σ τ j := by
  unfold arrivalKey
  have h1 : (σ (I.batch i)).val + 1 ≤ (σ (I.batch j)).val := h
  have h2 : ((σ (I.batch i)).val + 1) * I.n ≤ (σ (I.batch j)).val * I.n :=
    Nat.mul_le_mul_right _ h1
  have h3 := (τ i).isLt
  rw [Nat.add_mul, one_mul] at h2
  omega
theorem arrivalKey_inj (I : Instance S) (σ : Equiv.Perm (Fin I.B))
    (τ : Equiv.Perm (Fin I.n)) {i j : Fin I.n} (h : arrivalKey I σ τ i = arrivalKey I σ τ j) :
    i = j := by
  rcases lt_trichotomy (σ (I.batch i)) (σ (I.batch j)) with h' | h' | h'
  · exact absurd h (arrivalKey_lt_of_lt I σ τ h').ne
  · unfold arrivalKey at h
    rw [h'] at h
    exact τ.injective (Fin.ext (by omega))
  · exact absurd h (arrivalKey_lt_of_lt I σ τ h').ne'
theorem order_eq (I : Instance S) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) :
    order I σ τ = ((finRange I.B).map (fun k => fun i => decide (I.batch i = σ.symm k))).flatMap
      (fun q => (List.ofFn τ.symm).filter q) := by
  set P := List.ofFn τ.symm
  have hPnd : P.Nodup := nodup_ofFn.2 τ.symm.injective
  have hPmem : ∀ x, x ∈ P := fun x => mem_ofFn.2 ⟨τ x, by simp⟩
  have hPsort : P.Pairwise (fun x y => τ x < τ y) := by
    rw [pairwise_ofFn]; intro a b hab; simpa using hab
  apply List.Perm.eq_of_pairwise (le := fun a b => arrivalKey I σ τ a ≤ arrivalKey I σ τ b)
  · intro a b _ _ h1 h2
    exact arrivalKey_inj I σ τ (le_antisymm h1 h2)
  · unfold order
    refine (pairwise_mergeSort (le := fun i j => decide (arrivalKey I σ τ i ≤ arrivalKey I σ τ j))
      ?_ ?_ _).imp ?_
    · intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
    · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    · intro a b h; simpa using h
  · rw [pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [mem_map] at hq
      obtain ⟨k, _, rfl⟩ := hq
      refine (hPsort.filter _).imp_of_mem ?_
      intro x y hx hy hxy
      simp only [mem_filter, decide_eq_true_eq] at hx hy
      unfold arrivalKey
      rw [hx.2, hy.2]
      have : (τ x).val < (τ y).val := hxy
      omega
    · rw [pairwise_map]
      refine (pairwise_lt_finRange I.B).imp ?_
      intro k k' hkk x hx y hy
      simp only [mem_filter, decide_eq_true_eq] at hx hy
      apply le_of_lt
      apply arrivalKey_lt_of_lt
      rw [hx.2, hy.2]; simpa using hkk
  · refine ((List.mergeSort_perm _ _).trans ?_)
    rw [perm_ext_iff_of_nodup (nodup_finRange _)]
    · intro x
      simp only [mem_finRange, true_iff, mem_flatMap, mem_map, mem_filter]
      exact ⟨_, ⟨σ (I.batch x), by simp, rfl⟩, hPmem x, by simp⟩
    · rw [nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro q _; exact hPnd.filter _
      · rw [pairwise_map]
        refine (nodup_finRange I.B).imp ?_
        intro k k' hkk x hx hx'
        simp only [mem_filter, decide_eq_true_eq] at hx hx'
        exact hkk (σ.symm.injective (hx.2.symm.trans hx'.2))
theorem runFrom_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (tb : TieBreak S) (f : S → ℝ)
    (site : ι → S) (lot : ι → Lev f → ℝ) (e : κ → ι) (he : Function.Injective e) :
    ∀ (L : List κ) (st : RunState ι S) (st' : RunState κ S), st.F = st'.F →
      (∀ k, st.cost (e k) = st'.cost k) →
      (runFrom tb f site lot (L.map e) st).F = (runFrom tb f (site ∘ e) (lot ∘ e) L st').F ∧
      ∀ k, (runFrom tb f site lot (L.map e) st).cost (e k) =
        (runFrom tb f (site ∘ e) (lot ∘ e) L st').cost k
  | [], st, st', hF, hc => ⟨hF, hc⟩
  | k0 :: L, st, st', hF, hc => by
    simp only [List.map_cons, runFrom]
    apply runFrom_map tb f site lot e he L
    · simp [hF]
    · intro k
      simp only [Function.update_apply]
      by_cases h : k = k0
      · subst h; simp [hF]
      · have : e k ≠ e k0 := he.ne h
        simp [h, this, hc]
theorem lintegral_run_eq_seqCost (tb : TieBreak S) (f : S → ℝ) {n : ℕ} (loc : Fin n → S)
    (ord : List (Fin n)) (hnd : ord.Nodup) (hmem : ∀ i, i ∈ ord) :
    ∫⁻ U, ∑ i, (run tb f loc U ord).cost i ∂(lotteryLaw f (Fin n)) =
      seqCost tb f (ord.map loc) := by
  have hperm : ord ~ finRange n :=
    (perm_ext_iff_of_nodup hnd (nodup_finRange n)).2 (fun x => by simp [hmem x])
  have hlo : ord.length = n := by simpa using hperm.length_eq
  have hlm : (ord.map loc).length = ord.length := length_map _
  let e : Fin (ord.map loc).length → Fin n := fun k => ord.get (Fin.cast hlm k)
  have he : Function.Injective e := by
    intro a b hab
    exact Fin.cast_injective _ ((nodup_iff_injective_get.1 hnd) hab)
  let E : Fin (ord.map loc).length ≃ Fin n :=
    Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2 ⟨he, by simp [hlo]⟩)
  have hord : ord = (finRange (ord.map loc).length).map E := by
    apply List.ext_get (by simp)
    intro i h1 h2
    simp [E, e]
  have hsite : loc ∘ E = fun k => (ord.map loc).get k := by
    funext k; simp [E, e]
  have hrun : ∀ U : Fin n → Lev f → ℝ, ∑ i, (run tb f loc U ord).cost i =
      ∑ k : Fin (ord.map loc).length,
        (run tb f (fun k => (ord.map loc).get k) (U ∘ E) (finRange (ord.map loc).length)).cost k := by
    intro U
    rw [← Equiv.sum_comp E]
    apply Finset.sum_congr rfl
    intro k _
    have := (runFrom_map tb f loc U E E.injective (finRange (ord.map loc).length)
      ⟨∅, fun _ => ∅, fun _ => 0⟩ ⟨∅, fun _ => ∅, fun _ => 0⟩ rfl (fun _ => rfl)).2 k
    rw [← hsite]
    unfold run
    rw [← this, ← hord]
  simp_rw [hrun]
  unfold seqCost
  haveI : IsFiniteMeasure unif01 := ⟨by simp [unif01]⟩
  haveI : SigmaFinite (stepLaw f) := by unfold stepLaw; infer_instance
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => stepLaw f) E
  unfold lotteryLaw
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  apply lintegral_congr
  intro V
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  funext k'
  simp only [Function.comp, MeasurableEquiv.coe_piCongrLeft]
  exact Equiv.piCongrLeft_apply_apply _ _ _ _
theorem sum_tau_ALG (tb : TieBreak S) (f : S → ℝ) (J : Instance S) (σ : Equiv.Perm (Fin J.B)) :
    ∑ τ : Equiv.Perm (Fin J.n), ∫⁻ U, ALG tb f J σ τ U ∂(lotteryLaw f (Fin J.n)) =
      (J.n.factorial : ℝ≥0∞) * mmAlg tb f (arrivalSeq J σ) := by
  set qs := (finRange J.B).map (fun k => fun i => decide (J.batch i = σ.symm k)) with hqs
  have h1 : ∀ τ, ∫⁻ U, ALG tb f J σ τ U ∂(lotteryLaw f (Fin J.n)) =
      seqCost tb f ((qs.flatMap (fun q => (List.ofFn τ.symm).filter q)).map J.loc) := by
    intro τ
    have hp := List.mergeSort_perm (List.finRange J.n)
      (fun i j => decide (arrivalKey J σ τ i ≤ arrivalKey J σ τ j))
    rw [← order_eq]
    unfold ALG cost runI
    exact lintegral_run_eq_seqCost tb f J.loc _ (hp.nodup_iff.2 (nodup_finRange _))
      (fun i => hp.mem_iff.2 (mem_finRange i))
  simp_rw [h1]
  rw [sum_perm_ofFn (fun P => seqCost tb f ((qs.flatMap (fun q => P.filter q)).map J.loc))]
  have hdisj : qs.Pairwise (fun q q' => ∀ x ∈ finRange J.n, q x = true → q' x = false) := by
    rw [hqs, pairwise_map]
    refine (nodup_finRange J.B).imp ?_
    intro k k' hkk x _ hx
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hx ⊢
    intro hx'
    exact hkk (σ.symm.injective (hx.symm.trans hx'))
  rw [sum_perms_blocks qs (finRange J.n) (nodup_finRange _) hdisj
    (fun r => seqCost tb f (r.map J.loc)), length_finRange]
  congr 1
  unfold mmAlg
  rw [shuffleAvg_eq_sAvg]
  have : arrivalSeq J σ = (qs.map (fun q => (finRange J.n).filter q)).map (map J.loc) := by
    simp only [arrivalSeq, batchList, hqs, map_map]
    rfl
  rw [this, sAvg_map]
theorem bridge_indexed (tb : TieBreak S) (f : S → ℝ) (J : Instance S) :
    brExp (mmAlg tb f) J = Ex f J (ALG tb f J) := by
  unfold brExp Ex
  simp_rw [sum_tau_ALG]
  rw [← Finset.mul_sum]
  have h0 : (J.n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have ht : (J.n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h0' : (J.B.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [ENNReal.mul_inv (Or.inl h0') (Or.inr h0), mul_assoc, ← mul_assoc _ (J.n.factorial : ℝ≥0∞),
    ENNReal.inv_mul_cancel h0 ht, one_mul]
theorem bridge_ro (tb : TieBreak S) (f : S → ℝ) {n : ℕ} (loc : Fin n → S) :
    brExp (mmAlg tb f) (roInstance loc) =
      brExp (mmAlg tb f) (⟨n, 1, loc, fun _ => 0⟩ : Instance S) := by
  have hfilt : ∀ b : Fin n, (finRange n).filter (fun i => decide (i = b)) = [b] := by
    intro b
    rw [List.filter_eq b, List.count_eq_one_of_mem (nodup_finRange n) (mem_finRange b)]
    rfl
  have hL : ∀ σ : Equiv.Perm (Fin n), mmAlg tb f (arrivalSeq (roInstance loc) σ) =
      seqCost tb f ((List.ofFn σ.symm).map loc) := by
    intro σ
    unfold mmAlg
    rw [shuffleAvg_eq_sAvg]
    have : arrivalSeq (roInstance loc) σ = ((List.ofFn σ.symm).map loc).map (fun x => [x]) := by
      simp only [arrivalSeq, batchList, roInstance, ofFn_eq_map, map_map]
      congr 1
      funext k
      simp only [Function.comp, id]
      exact congrArg (List.map loc) (hfilt _)
    rw [this, sAvg_singletons]
  unfold brExp
  show ((n.factorial : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin n), mmAlg tb f (arrivalSeq (roInstance loc) σ) = _
  simp_rw [hL]
  rw [sum_perm_ofFn (fun P => seqCost tb f (P.map loc))]
  have hJ : ∀ σ : Equiv.Perm (Fin 1), mmAlg tb f (arrivalSeq (⟨n, 1, loc, fun _ => 0⟩ : Instance S) σ)
      = ((permutations (finRange n)).map (fun P => seqCost tb f (P.map loc))).sum /
        (n.factorial : ℝ≥0∞) := by
    intro σ
    unfold mmAlg
    rw [shuffleAvg_eq_sAvg]
    have : arrivalSeq (⟨n, 1, loc, fun _ => 0⟩ : Instance S) σ = [(finRange n).map loc] := by
      simp only [arrivalSeq, batchList]
      have : finRange 1 = [0] := rfl
      rw [this]
      simp only [map_cons, map_nil, cons.injEq, and_true]
      congr 1
      rw [filter_eq_self]
      intro i _
      simp [Subsingleton.elim (σ.symm 0) 0]
    rw [this]
    simp only [sAvg, length_map, length_finRange, append_nil]
    rw [← map_permutations, map_map]
    rfl
  simp_rw [hJ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_one, one_smul, Nat.cast_one, inv_one, one_mul]
  rw [ENNReal.div_eq_inv_mul]
end Model
end BFLBridge
open scoped NNReal
namespace BFLMainF
open BatchedFacilityLocation.Nonuniform
theorem harmonic_mono' {a b : ℕ} (h : a ≤ b) : ((harmonic a : ℚ) : ℝ) ≤ ((harmonic b : ℚ) : ℝ) := by
  have : harmonic a ≤ harmonic b := by
    unfold harmonic
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
    intro i _ _; positivity
  exact_mod_cast this
theorem harmonic_nonneg' (a : ℕ) : 0 ≤ ((harmonic a : ℚ) : ℝ) := by
  have : (0 : ℚ) ≤ harmonic a := by unfold harmonic; positivity
  exact_mod_cast this
noncomputable def crReal (k m : ℕ) : ℝ :=
  48 * min ((harmonic k : ℚ) : ℝ) (8 * max 1 (Real.sqrt (Real.log ((m : ℝ) + 1))))
theorem crReal_nonneg (k m : ℕ) : 0 ≤ crReal k m := by
  unfold crReal
  have := harmonic_nonneg' k
  have : (0 : ℝ) ≤ 8 * max 1 (Real.sqrt (Real.log ((m : ℝ) + 1))) := by positivity
  positivity
theorem crReal_mono {k k' m m' : ℕ} (hk : k ≤ k') (hm : m ≤ m') : crReal k m ≤ crReal k' m' := by
  unfold crReal
  have h1 := harmonic_mono' hk
  have h2 : Real.log ((m : ℝ) + 1) ≤ Real.log ((m' : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have h3 := Real.sqrt_le_sqrt h2
  have h4 : max 1 (Real.sqrt (Real.log ((m : ℝ) + 1))) ≤ max 1 (Real.sqrt (Real.log ((m' : ℝ) + 1))) :=
    max_le_max le_rfl h3
  have h5 := min_le_min h1 (mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 8))
  linarith
noncomputable def crBR (k m : ℕ) : ℝ≥0 := ⟨crReal k m, crReal_nonneg k m⟩
theorem connCost_nonneg {S : Type*} [Fintype S] [MetricSpace S] {n : ℕ} (loc a : Fin n → S) :
    0 ≤ connCost loc a := by
  unfold connCost; exact Finset.sum_nonneg (fun _ _ => dist_nonneg)
theorem openCost_nonneg {S : Type*} [Fintype S] [MetricSpace S] (f : S → ℝ) (hf : ∀ y, 0 < f y)
    {n : ℕ} (a : Fin n → S) : 0 ≤ openCost f a := by
  unfold openCost; exact Finset.sum_nonneg (fun _ _ => (hf _).le)
theorem ratio_bound (B m : ℕ) (hB : 1 ≤ B) :
    130 + crReal B (2 * m) ≤
      1100 * min (Real.log (B + 1)) (Real.sqrt (Real.log ((m : ℝ) + 2))) := by
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hB1 : (2 : ℝ) ≤ (B : ℝ) + 1 := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hlogB : Real.log 2 ≤ Real.log ((B : ℝ) + 1) := Real.log_le_log (by norm_num) hB1
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hlogm : Real.log 2 ≤ Real.log ((m : ℝ) + 2) := Real.log_le_log (by norm_num) hm2
  set X := Real.sqrt (Real.log ((m : ℝ) + 2)) with hX
  have hlogm0 : 0 ≤ Real.log ((m : ℝ) + 2) := by linarith
  have hXsq : X * X = Real.log ((m : ℝ) + 2) := Real.mul_self_sqrt hlogm0
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hXhalf : (1 : ℝ) / 2 ≤ X := by
    by_contra hc
    push Not at hc
    nlinarith
  have hLhalf : (1 : ℝ) / 2 ≤ min (Real.log (B + 1)) X := le_min (by linarith) hXhalf
  have hH : ((harmonic B : ℚ) : ℝ) ≤ 3 * Real.log (B + 1) := by
    have h1 := harmonic_le_one_add_log B
    have h2 : Real.log (B : ℝ) ≤ Real.log ((B : ℝ) + 1) :=
      Real.log_le_log (by have : (1 : ℝ) ≤ B := (by exact_mod_cast hB); linarith) (by linarith)
    linarith
  have hM : max 1 (Real.sqrt (Real.log (((2 * m : ℕ) : ℝ) + 1))) ≤ 2 * X := by
    apply max_le
    · linarith
    · have hle : Real.log (((2 * m : ℕ) : ℝ) + 1) ≤ 4 * Real.log ((m : ℝ) + 2) := by
        have : Real.log (((2 * m : ℕ) : ℝ) + 1) ≤ Real.log (2 * ((m : ℝ) + 2)) := by
          apply Real.log_le_log (by positivity)
          push_cast; linarith
        rw [Real.log_mul (by norm_num) (by linarith)] at this
        linarith
      calc Real.sqrt (Real.log (((2 * m : ℕ) : ℝ) + 1)) ≤ Real.sqrt (4 * Real.log ((m : ℝ) + 2)) :=
            Real.sqrt_le_sqrt hle
        _ = 2 * X := by
            rw [Real.sqrt_mul (by norm_num), hX]
            congr 1
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcr : crReal B (2 * m) ≤ 768 * min (Real.log (B + 1)) X := by
    unfold crReal
    rw [show (768 : ℝ) * min (Real.log (B + 1)) X =
      48 * min (16 * Real.log (B + 1)) (16 * X) by
        rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16)]; ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply min_le_min
    · linarith
    · linarith
  linarith
theorem main_thm :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (S : Type u) [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ),
        (∀ y, 0 < f y) → ∀ I : Instance S, I.Valid → ∀ a : Fin I.n → S,
          brExp (combAlg tb f) I ≤
            ENNReal.ofReal (C₁ * connCost I.loc a +
              C₂ * min (Real.log (I.B + 1)) (Real.sqrt (Real.log (((I.n - I.B : ℕ) : ℝ) + 2))) *
                openCost f a) := by
  refine ⟨130, 1100, by norm_num, by norm_num, ?_⟩
  intro S _ _ tb f hf I hI a
  have hBR : ∀ k m : ℕ, ∀ J : Instance S, J.Valid → J.B ≤ k → J.n ≤ m → ∀ a : Fin J.n → S,
      brExp (mmAlg tb f) J ≤
        ((130 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (connCost J.loc a) +
          (crBR k m : ℝ≥0∞) * ENNReal.ofReal (openCost f a) := by
    intro k m J hJ hk hm a
    rw [BFLBridge.bridge_indexed]
    refine (theorem_4_1_first_assertion tb f hf J hJ a).trans ?_
    have hc := connCost_nonneg J.loc a
    have ho := openCost_nonneg f hf a
    have hmono : 48 * min ((harmonic J.B : ℚ) : ℝ)
        (8 * max 1 (Real.sqrt (Real.log (J.n + 1)))) ≤ crReal k m := by
      have := crReal_mono (k := J.B) (m := J.n) hk hm
      simpa [crReal] using this
    calc ENNReal.ofReal (130 * connCost J.loc a + 48 * min ((harmonic J.B : ℚ) : ℝ)
          (8 * max 1 (Real.sqrt (Real.log (J.n + 1)))) * openCost f a)
        ≤ ENNReal.ofReal (130 * connCost J.loc a + crReal k m * openCost f a) := by
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_right hmono ho
          linarith
      _ = ENNReal.ofReal (130 * connCost J.loc a) + ENNReal.ofReal (crReal k m * openCost f a) :=
          ENNReal.ofReal_add (by positivity) (mul_nonneg (crReal_nonneg k m) ho)
      _ = ((130 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (connCost J.loc a) +
          (crBR k m : ℝ≥0∞) * ENNReal.ofReal (openCost f a) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (crReal_nonneg k m)]
          congr 2
          · simp
          · rw [ENNReal.ofReal_eq_coe_nnreal (crReal_nonneg k m)]; rfl
  have hRO : ∀ n' : ℕ, 1 ≤ n' → ∀ loc : Fin n' → S,
      brExp (mmAlg tb f) (roInstance loc) ≤ ((130 : ℝ≥0) : ℝ≥0∞) * OPT f loc := by
    intro n' hn' loc
    rw [BFLBridge.bridge_ro, BFLBridge.bridge_indexed]
    have hJ : (⟨n', 1, loc, fun _ => 0⟩ : Instance S).Valid :=
      ⟨le_rfl, fun b => ⟨⟨0, hn'⟩, by ext; simp [Fin.fin_one_eq_zero b]⟩⟩
    unfold OPT
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by simp)]
    apply le_iInf
    intro a
    refine (theorem_4_1_first_assertion tb f hf _ hJ a).trans ?_
    have hc := connCost_nonneg loc a
    have ho := openCost_nonneg f hf a
    have h1 : min ((harmonic 1 : ℚ) : ℝ) (8 * max 1 (Real.sqrt (Real.log (n' + 1)))) ≤ 1 := by
      apply min_le_of_left_le; simp [harmonic]
    have hmin0 : 0 ≤ min ((harmonic 1 : ℚ) : ℝ) (8 * max 1 (Real.sqrt (Real.log (n' + 1)))) := by
      apply le_min (harmonic_nonneg' 1); positivity
    rw [show ((130 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 130 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    simp only
    have := mul_le_mul_of_nonneg_right h1 ho
    nlinarith
  have hobs := observation_2_2 f hf (mmAlg tb f) (mmAlg tb f) 130 130 crBR hBR hRO I hI a
  refine (show brExp (combAlg tb f) I = brExp (combine (mmAlg tb f) (mmAlg tb f)) I from rfl) ▸
    hobs.trans ?_
  have hc := connCost_nonneg I.loc a
  have ho := openCost_nonneg f hf a
  have hrat := ratio_bound I.B (I.n - I.B) hI.one_le_B
  set L := min (Real.log (I.B + 1)) (Real.sqrt (Real.log (((I.n - I.B : ℕ) : ℝ) + 2)))
  rw [show ((max (130 : ℝ≥0) 130 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 130 by simp,
    show ((130 : ℝ≥0) : ℝ≥0∞) + (crBR I.B (2 * (I.n - I.B)) : ℝ≥0∞) =
      ENNReal.ofReal (130 + crReal I.B (2 * (I.n - I.B))) by
        rw [ENNReal.ofReal_add (by norm_num) (crReal_nonneg _ _),
          ENNReal.ofReal_eq_coe_nnreal (crReal_nonneg _ _)]
        simp; rfl,
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by have := crReal_nonneg I.B (2 * (I.n - I.B)); positivity),
    ← ENNReal.ofReal_add (by positivity)
      (by have := crReal_nonneg I.B (2 * (I.n - I.B)); positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := mul_le_mul_of_nonneg_right hrat ho
  nlinarith
end BFLMainF
open BatchedFacilityLocation.Nonuniform in
theorem solution :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (S : Type u) [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ),
        (∀ y, 0 < f y) → ∀ I : Instance S, I.Valid → ∀ a : Fin I.n → S,
          brExp (combAlg tb f) I ≤
            ENNReal.ofReal (C₁ * connCost I.loc a +
              C₂ * min (Real.log (I.B + 1)) (Real.sqrt (Real.log (((I.n - I.B : ℕ) : ℝ) + 2))) *
                openCost f a) :=
  BFLMainF.main_thm
