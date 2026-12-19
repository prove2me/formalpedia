-- Prove2me | solution 1 for MixedPB.seq_phragmen_not_alpha_efficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:56:42.195332+00:00
-- url     : https://prove2.me/submissions/983b8a7a-0304-4159-8dd9-3b1f60162025

import Theorems.hex_5a.hex_fe.Thm_MixedPB_exists_seq_phragmen_outcome
import Theorems.hex_f3.hex_2e.Thm_MixedPB_seq_phragmen_run_properties
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
set_option autoImplicit false
open MixedPB

namespace PhragIneff

/-- `K` voters, each owning `M` private projects of cost `1` (project `q < M*K` belongs to voter
`q / M`), and `M` shared projects (indices `M*K, …, M*K + M - 1`), each approved by everybody
and costing `K + 1`; `B = M*K`. -/
noncomputable def inst (K M : ℕ) (hK : 1 ≤ K) (hM : 1 ≤ M) : Instance K (Fin (M * K + M)) where
  budget := (M : ℝ) * K
  approvals := fun i => Finset.univ.filter (fun q => M * K ≤ q.val ∨ q.val / M = i.val)
  cost := fun q => if M * K ≤ q.val then (K : ℝ) + 1 else 1
  n_pos := hK
  budget_pos := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  cost_pos := fun q => by split_ifs <;> positivity
  support_nonempty := fun q => by
    by_cases hq : M * K ≤ q.val
    · exact ⟨⟨0, hK⟩, by simp [hq]⟩
    · push_neg at hq
      exact ⟨⟨q.val / M, Nat.div_lt_of_lt_mul hq⟩, by simp⟩

variable {K M : ℕ}

def priv (i : Fin K) (j : Fin M) : Fin (M * K + M) :=
  ⟨M * i.val + j.val, by
    have h1 := i.isLt; have h2 := j.isLt
    have : M * (i.val + 1) ≤ M * K := Nat.mul_le_mul_left M h1
    nlinarith⟩

def cnt (S : Finset (Fin (M * K + M))) (i : Fin K) : ℕ :=
  (S.filter (fun q => q.val / M = i.val)).card

/-- Run invariant: only private projects are bought, and loads count own private projects. -/
def Inv (ℓ : Fin K → ℝ) (S : Finset (Fin (M * K + M))) : Prop :=
  (∀ q ∈ S, q.val < M * K) ∧ ∀ i, ℓ i = (cnt S i : ℝ)

/-- The first `s` shared projects. -/
def sharedSet (s : ℕ) (hs : s ≤ M) : Finset (Fin (M * K + M)) :=
  Finset.univ.image (fun j : Fin s => (⟨M * K + j.val, by have := j.isLt; omega⟩ : Fin (M * K + M)))

variable {hK : 1 ≤ K} {hM : 1 ≤ M}

lemma hB : (inst K M hK hM).budget = (M : ℝ) * K := rfl

lemma cost_shared (q : Fin (M * K + M)) (hq : M * K ≤ q.val) :
    (inst K M hK hM).cost q = (K : ℝ) + 1 := by
  simp [inst, hq]

lemma cost_priv (q : Fin (M * K + M)) (hq : q.val < M * K) : (inst K M hK hM).cost q = 1 := by
  simp [inst, not_le.mpr hq]

lemma supp_shared (q : Fin (M * K + M)) (hq : M * K ≤ q.val) :
    supporters (inst K M hK hM) q = Finset.univ := by
  ext i; simp [supporters, inst, hq]

def owner (q : Fin (M * K + M)) (hq : q.val < M * K) : Fin K :=
  ⟨q.val / M, Nat.div_lt_of_lt_mul hq⟩

lemma supp_priv (q : Fin (M * K + M)) (hq : q.val < M * K) :
    supporters (inst K M hK hM) q = {owner q hq} := by
  ext i
  simp only [supporters, inst, Finset.mem_filter, Finset.mem_univ, true_and, not_le.mpr hq,
    false_or, Finset.mem_singleton, owner, Fin.ext_iff]
  exact eq_comm

lemma priv_lt (i : Fin K) (j : Fin M) : (priv i j).val < M * K := by
  have h1 := i.isLt; have h2 := j.isLt
  have : M * (i.val + 1) ≤ M * K := Nat.mul_le_mul_left M h1
  simp only [priv]; nlinarith

lemma priv_div (i : Fin K) (j : Fin M) : (priv i j).val / M = i.val := by
  have hM0 : 0 < M := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  simp only [priv]
  rw [Nat.mul_add_div hM0, Nat.div_eq_of_lt j.isLt, add_zero]

lemma priv_inj (i : Fin K) : Function.Injective (priv (M := M) i) := by
  intro j1 j2 h
  simp only [priv, Fin.ext_iff] at h
  exact Fin.ext (by omega)

lemma cost_priv_set (S : Finset (Fin (M * K + M))) (hS : ∀ q ∈ S, q.val < M * K) :
    costSet (inst K M hK hM) S = S.card := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  intro q hq; exact cost_priv q (hS q hq)

lemma card_eq_sum_cnt (S : Finset (Fin (M * K + M))) (hS : ∀ q ∈ S, q.val < M * K) :
    S.card = ∑ i : Fin K, cnt S i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Fin (M * K + M) => q.val / M)
    (t := Finset.range K)]
  · rw [Finset.sum_range]; rfl
  · intro q hq
    exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (hS q hq))

lemma exists_free_priv (S : Finset (Fin (M * K + M))) (i : Fin K) (h : cnt S i < M) :
    ∃ j, priv i j ∉ S := by
  by_contra hall
  push_neg at hall
  have hsub : (Finset.univ.image (priv i)) ⊆ S.filter (fun q => q.val / M = i.val) := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨hall j, priv_div i j⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (priv_inj i), Finset.card_univ, Fintype.card_fin] at this
  unfold cnt at h
  omega

lemma max_eq_one {x : ℝ} (h : max 0 x = 1) : x = 1 := by
  rcases le_total 0 x with hx | hx
  · rwa [max_eq_right hx] at h
  · rw [max_eq_left hx] at h; norm_num at h

lemma not_shared (ℓ : Fin K → ℝ) (S : Finset (Fin (M * K + M))) (hinv : Inv ℓ S) (t : ℝ)
    (p : Fin (M * K + M)) (hp : M * K ≤ p.val)
    (haff : AffordableAt (inst K M hK hM) (inst K M hK hM).budget S p)
    (ht : phragmenEarned (inst K M hK hM) ℓ p t = (inst K M hK hM).cost p)
    (hmin : ∀ q, AffordableAt (inst K M hK hM) (inst K M hK hM).budget S q → ∀ s < t,
      phragmenEarned (inst K M hK hM) ℓ q s < (inst K M hK hM).cost q) : False := by
  obtain ⟨hS, hℓ⟩ := hinv
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ ℓ Finset.univ_nonempty
  set L := ℓ i0 with hL
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcost := haff.2
  rw [cost_priv_set S hS, cost_shared p hp, hB] at hcost
  have hcard : (S.card : ℝ) = ∑ i : Fin K, ℓ i := by
    rw [card_eq_sum_cnt S hS]; push_cast
    exact Finset.sum_congr rfl fun i _ => (hℓ i).symm
  have hsumL : (K : ℝ) * L ≤ ∑ i : Fin K, ℓ i := by
    have := Finset.sum_le_sum
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin K))) => hi0 i (Finset.mem_univ _))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hLM : L < M := by
    by_contra hc; push_neg at hc
    nlinarith
  have hcnt : cnt S i0 < M := by
    have : ((cnt S i0 : ℕ) : ℝ) < M := by rw [← hℓ i0]; exact hLM
    exact_mod_cast this
  obtain ⟨j, hj⟩ := exists_free_priv S i0 hcnt
  set q0 := priv i0 j
  have hq0 : q0.val < M * K := priv_lt i0 j
  have haff0 : AffordableAt (inst K M hK hM) (inst K M hK hM).budget S q0 := by
    refine ⟨hj, ?_⟩
    rw [cost_priv_set S hS, cost_priv q0 hq0, hB]; linarith
  have hown : owner q0 hq0 = i0 := Fin.ext (priv_div i0 j)
  have htL : L + 1 < t := by
    by_contra hc; push_neg at hc
    unfold phragmenEarned at ht
    rw [supp_shared p hp, cost_shared p hp] at ht
    have hle : ∑ i : Fin K, max 0 (t - ℓ i) ≤ ∑ _i : Fin K, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => max_le zero_le_one (by linarith [hi0 i (Finset.mem_univ _)])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
    linarith
  have := hmin q0 haff0 (L + 1) htL
  unfold phragmenEarned at this
  rw [supp_priv q0 hq0, Finset.sum_singleton, hown, cost_priv q0 hq0, ← hL] at this
  norm_num at this

lemma main (ℓ : Fin K → ℝ) (S : Finset (Fin (M * K + M))) (ℓf : Fin K → ℝ)
    (T : Finset (Fin (M * K + M)))
    (h : SeqPhragmenRun (inst K M hK hM) (inst K M hK hM).budget ℓ S ℓf T) :
    Inv ℓ S → Inv ℓf T := by
  induction h with
  | stop ℓ S _ => exact id
  | step ℓ S ℓf T q t haff ht hmin hrest ih =>
    intro hinv
    apply ih
    by_cases hq : M * K ≤ q.val
    · exact (not_shared ℓ S hinv t q hq haff ht hmin).elim
    · push_neg at hq
      obtain ⟨hS, hℓ⟩ := hinv
      have hqS : q ∉ S := haff.1
      unfold phragmenEarned at ht
      rw [supp_priv q hq, Finset.sum_singleton, cost_priv q hq] at ht
      have ht' : t = ℓ (owner q hq) + 1 := by linarith [max_eq_one ht]
      refine ⟨?_, fun i => ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hq
        · exact hS x hx
      · unfold phragmenUpdate cnt
        rw [supp_priv q hq, Finset.filter_insert]
        by_cases hi : i = owner q hq
        · subst hi
          have hown : q.val / M = (owner q hq).val := rfl
          rw [if_pos (Finset.mem_singleton_self _), if_pos hown,
            Finset.card_insert_of_notMem (fun h => hqS (Finset.mem_filter.mp h).1),
            max_eq_right (by linarith), ht', hℓ]
          unfold cnt; push_cast; ring
        · have hown : ¬ q.val / M = i.val := fun h => hi (Fin.ext h.symm)
          rw [if_neg (by rw [Finset.mem_singleton]; exact hi), if_neg hown, hℓ]
          rfl

/-- Welfare as a sum over projects. -/
lemma welfare_eq {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (S : Finset P) : welfare I S = ∑ q ∈ S, I.cost q * (supporters I q).card := by
  unfold welfare costSatisfaction costSet
  have : ∀ i, ∑ q ∈ S ∩ I.approvals i, I.cost q
      = ∑ q ∈ S, if i ∈ supporters I q then I.cost q else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1; ext q; simp [supporters, Finset.mem_inter]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]; ring

lemma welfare_priv (S : Finset (Fin (M * K + M))) (hS : ∀ q ∈ S, q.val < M * K) :
    welfare (inst K M hK hM) S = S.card := by
  rw [welfare_eq]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  intro q hq
  rw [cost_priv q (hS q hq), supp_priv q (hS q hq), Finset.card_singleton]; norm_num

lemma welfare_insert_le (S : Finset (Fin (M * K + M))) (hS : ∀ q ∈ S, q.val < M * K)
    (p : Fin (M * K + M)) (hp : p ∉ S) :
    welfare (inst K M hK hM) (insert p S) ≤ S.card + (K : ℝ) * (K + 1) := by
  rw [welfare_eq, Finset.sum_insert hp, ← welfare_eq, welfare_priv S hS]
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  by_cases hq : M * K ≤ p.val
  · rw [cost_shared p hq, supp_shared p hq, Finset.card_univ, Fintype.card_fin]; nlinarith
  · push_neg at hq
    rw [cost_priv p hq, supp_priv p hq, Finset.card_singleton]; push_cast; nlinarith

lemma sharedSet_card (s : ℕ) (hs : s ≤ M) : (sharedSet (K := K) s hs).card = s := by
  unfold sharedSet
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b h
  simp only [Fin.ext_iff] at h
  exact Fin.ext (by omega)

lemma sharedSet_mem (s : ℕ) (hs : s ≤ M) (q : Fin (M * K + M)) (hq : q ∈ sharedSet (K := K) s hs) :
    M * K ≤ q.val := by
  unfold sharedSet at hq
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
  simp

end PhragIneff

open PhragIneff in
theorem solution (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q →
        ¬ EfficientUpToOne I (α * I.budget) Q := by
  set K := max (⌈2 / α⌉₊) 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hKc : ⌈2 / α⌉₊ ≤ K := le_max_left _ _
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hαK : 2 ≤ α * K := by
    have : 2 / α ≤ K := le_trans (Nat.le_ceil _) (by exact_mod_cast hKc)
    rw [div_le_iff₀ hα0] at this; linarith
  set M := 2 * K + 3 with hMdef
  have hM : 1 ≤ M := by omega
  have hMr : (M : ℝ) = 2 * K + 3 := by rw [hMdef]; push_cast; ring
  set s := ⌊α * M * K / (K + 1)⌋₊ with hsdef
  have hs_le : (s : ℝ) ≤ α * M * K / (K + 1) := Nat.floor_le (by positivity)
  have hs_ge : α * M * K / (K + 1) - 1 < s := Nat.sub_one_lt_floor _
  have hsM : s ≤ M := by
    have : (s : ℝ) ≤ M := by
      refine le_trans hs_le ?_
      rw [div_le_iff₀ (by linarith)]
      have h0 : (0 : ℝ) ≤ M := by positivity
      have h1 : (0 : ℝ) ≤ M * K := by positivity
      have h2 : α * (M * K) ≤ 1 * (M * K) := mul_le_mul_of_nonneg_right hα1 h1
      nlinarith
    exact_mod_cast this
  refine ⟨K, M * K + M, inst K M hK hM, ?_, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := exists_seq_phragmen_outcome (inst K M hK hM) (inst K M hK hM).budget
      (fun _ => 0) ∅
    exact ⟨Q, hQ⟩
  · rintro Q ⟨ℓf, h⟩ heff
    have hinv0 : Inv (K := K) (M := M) (fun _ => (0 : ℝ)) ∅ :=
      ⟨fun q hq => absurd hq (Finset.notMem_empty _), fun i => by simp [cnt]⟩
    have hQp := (main _ _ _ _ h hinv0).1
    obtain ⟨-, hfeas, -, -, -⟩ := seq_phragmen_run_properties _ _ _ _ _ _ h
    have hcQ : (Q.card : ℝ) ≤ M * K := by
      have := hfeas (by simp only [costSet, Finset.sum_empty]; exact (inst K M hK hM).budget_pos.le)
      rwa [cost_priv_set Q hQp, hB] at this
    -- the competitor: `s` shared projects within budget `α B`
    set Q0 := sharedSet (K := K) s hsM with hQ0
    have hQ0feas : FeasibleAt (inst K M hK hM) (α * (inst K M hK hM).budget) Q0 := by
      unfold FeasibleAt costSet
      rw [Finset.sum_congr rfl (g := fun _ => (K : ℝ) + 1)
        (fun q hq => cost_shared q (sharedSet_mem s hsM q hq)), Finset.sum_const,
        sharedSet_card, nsmul_eq_mul, hB]
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < K + 1)).mp hs_le
      linarith
    have hW0 : welfare (inst K M hK hM) Q0 = s * ((K : ℝ) + 1) * K := by
      rw [welfare_eq, Finset.sum_congr rfl (g := fun _ => ((K : ℝ) + 1) * K), Finset.sum_const,
        sharedSet_card, nsmul_eq_mul]
      · ring
      · intro q hq
        rw [cost_shared q (sharedSet_mem s hsM q hq), supp_shared q (sharedSet_mem s hsM q hq),
          Finset.card_univ, Fintype.card_fin]
    -- `s (K+1) K > M K + K (K+1)`
    have hbig : (M : ℝ) * K + K * (K + 1) < s * ((K : ℝ) + 1) * K := by
      have h1 : α * M * K - (K + 1) < s * ((K : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_right hs_ge (by linarith : (0 : ℝ) < K + 1)
        rw [sub_mul, div_mul_cancel₀ _ (by linarith)] at this; linarith
      have h2 : (M : ℝ) + 2 * (K + 1) < α * M * K := by
        rw [hMr]; nlinarith
      nlinarith
    rcases heff with hall | ⟨p, hpQ, hall⟩
    · have := hall Q0 hQ0feas
      rw [hW0, welfare_priv Q hQp] at this
      nlinarith
    · have := hall Q0 hQ0feas
      have hins := welfare_insert_le (hK := hK) (hM := hM) Q hQp p hpQ
      rw [hW0] at this
      nlinarith
