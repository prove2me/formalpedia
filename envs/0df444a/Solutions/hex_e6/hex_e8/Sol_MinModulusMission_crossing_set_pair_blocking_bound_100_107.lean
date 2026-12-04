-- Prove2me | solution 1 for MinModulusMission.crossing_set_pair_blocking_bound_100_107
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-15T21:24:02.025987+00:00
-- url     : https://prove2.me/submissions/2a992a52-1233-464b-ae04-85dfe5b54611

import Mathlib
import Theorems.hex_18.hex_ab.Thm_MinModulusMission_crossing_set_pair_blocking_bound_without_singletons

section

set_option autoImplicit false
open Finset Set MeasureTheory
open scoped BigOperators

namespace WindowSetPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Pair (ι : Type*) := Finset ι × Finset ι

def excess (r : Pair ι) : ℤ := (r.1.card : ℤ) - r.2.card

def Cross (F : Finset (Pair ι)) : Prop :=
  ∀ r ∈ F, ∀ s ∈ F, r ≠ s → excess r ≤ excess s → (r.2 ∩ s.1).Nonempty

def cylinder (r : Pair ι) : Finset (Finset ι) :=
  Finset.univ.filter (fun p => r.1 ⊆ p ∧ Disjoint r.2 p)

theorem mem_cylinder {r : Pair ι} {p : Finset ι} :
    p ∈ cylinder r ↔ r.1 ⊆ p ∧ Disjoint r.2 p := by simp [cylinder]

theorem cylinders_disjoint {r s : Pair ι} (hc : (r.2 ∩ s.1).Nonempty) :
    Disjoint (cylinder r) (cylinder s) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i, hi⟩ := hc
  have hr := mem_cylinder.mp hp
  have hs := mem_cylinder.mp hq
  exact Finset.disjoint_left.mp hr.2 (Finset.mem_inter.mp hi).1
    (hs.1 (Finset.mem_inter.mp hi).2)

theorem cylinders_pairwise_disjoint {F : Finset (Pair ι)} (hc : Cross F) :
    ∀ r ∈ F, ∀ s ∈ F, r ≠ s → Disjoint (cylinder r) (cylinder s) := by
  intro r hr s hs hne
  rcases le_total (excess r) (excess s) with h | h
  · exact cylinders_disjoint (hc r hr s hs hne h)
  · exact (cylinders_disjoint (hc s hs r hr hne.symm h)).symm

theorem cylinder_eq_interval (r : Pair ι) :
    cylinder r = Finset.Icc r.1 (Finset.univ \ r.2) := by
  ext p
  simp only [mem_cylinder, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hp, ?_⟩
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hn => Finset.disjoint_left.mp hd hn hi⟩
  · rintro ⟨hp, hq⟩
    refine ⟨hp, Finset.disjoint_left.mpr ?_⟩
    intro i hn hi
    exact (Finset.mem_sdiff.mp (hq hi)).2 hn

theorem cylinder_card {r : Pair ι} (hd : Disjoint r.1 r.2) :
    (cylinder r).card = 2 ^ (Fintype.card ι - (r.1.card + r.2.card)) := by
  rw [cylinder_eq_interval, Finset.card_Icc_finset]
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ r.2), Finset.card_univ]
    congr 1
    omega
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hn => Finset.disjoint_left.mp hd hi hn⟩

def blocked (F : Finset (Pair ι)) : Finset (Finset ι) :=
  Finset.univ.filter (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)

theorem blocked_eq_biUnion (F : Finset (Pair ι)) : blocked F = F.biUnion cylinder := by
  ext p
  simp [blocked, mem_cylinder]

theorem blocked_card {F : Finset (Pair ι)} (hc : Cross F)
    (hd : ∀ r ∈ F, Disjoint r.1 r.2) :
    (blocked F).card = ∑ r ∈ F, 2 ^ (Fintype.card ι - (r.1.card + r.2.card)) := by
  rw [blocked_eq_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro r hr
    exact cylinder_card (hd r hr)
  · intro r hr s hs hne
    exact cylinders_pairwise_disjoint hc r hr s hs hne


end WindowSetPairs

end

section
/- Read-only input copied from ../unique/lean/research/Bollobas.lean; author attribution retained in the provenance record. -/

/-!
# Bollobás's set-pair inequality (symmetric, non-uniform)

If `(A_i, B_i)` are pairs of finite sets with `A_i ∩ B_i = ∅` and `A_i ∩ B_j ≠ ∅` for `i ≠ j`,
then `∑ 1 / C(|A_i| + |B_i|, |A_i|) ≤ 1`.  Proof by induction on the ground set: delete a point `x`,
keep the pairs with `x ∉ A_i`, erase `x` from `B_i`, and average over `x`.
-/

namespace Bollobas

open Finset

variable {α : Type*} [DecidableEq α]

/-- The weight of a pair. -/
def w (p : Finset α × Finset α) : ℚ := 1 / ((p.1.card + p.2.card).choose p.1.card : ℕ)

theorem w_le_one (p : Finset α × Finset α) : w p ≤ 1 := by
  unfold w
  have : (1 : ℚ) ≤ ((p.1.card + p.2.card).choose p.1.card : ℕ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  rw [div_le_one (by linarith)]; exact this

theorem w_nonneg (p : Finset α × Finset α) : 0 ≤ w p := by
  unfold w; positivity

/-- `b / C(a+b-1, a) = (a+b) / C(a+b, a)` for `b ≥ 1`. -/
theorem key (a b : ℕ) (hb : 1 ≤ b) :
    (b : ℚ) / ((a + (b - 1)).choose a : ℕ) = ((a + b : ℕ) : ℚ) / ((a + b).choose a : ℕ) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (a + (c + 1)).choose a = (a + (c + 1)).choose (c + 1) :=
    Nat.choose_symm_of_eq_add rfl
  have h2 : (a + c).choose a = (a + c).choose c := Nat.choose_symm_of_eq_add rfl
  have h3 : (a + c + 1) * (a + c).choose c = (a + c + 1).choose (c + 1) * (c + 1) :=
    Nat.add_one_mul_choose_eq (a + c) c
  have hpos1 : (0 : ℚ) < ((a + c).choose a : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0 : ℚ) < ((a + (c + 1)).choose a : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_div_iff hpos1.ne' hpos2.ne']
  rw [h1, h2]
  have : a + (c + 1) = a + c + 1 := by ring
  rw [this]
  have h3' : ((a + c + 1 : ℕ) : ℚ) * ((a + c).choose c : ℕ) =
      ((a + c + 1).choose (c + 1) : ℕ) * ((c + 1 : ℕ) : ℚ) := by exact_mod_cast h3
  push_cast at h3' ⊢
  linarith

theorem bollobas : ∀ (k : ℕ) (X : Finset α), X.card = k →
    ∀ (F : Finset (Finset α × Finset α)),
      (∀ p ∈ F, p.1 ⊆ X ∧ p.2 ⊆ X) →
      (∀ p ∈ F, Disjoint p.1 p.2) →
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ¬ Disjoint p.1 q.2) →
      ∑ p ∈ F, w p ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro X hX F hsub hdisj hcross
  by_cases hF : F.card ≤ 1
  · rcases Finset.card_le_one_iff_subset_singleton.mp hF with ⟨p, hp⟩
    calc ∑ q ∈ F, w q ≤ ∑ q ∈ {p}, w q :=
          Finset.sum_le_sum_of_subset_of_nonneg hp (fun q _ _ => w_nonneg q)
      _ = w p := by simp
      _ ≤ 1 := w_le_one p
  push Not at hF
  -- every pair has nonempty sides
  have hne : ∀ p ∈ F, p.1.Nonempty ∧ p.2.Nonempty := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne hF p
    constructor
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hcross p hp q hq (Ne.symm hqp) (by rw [h]; exact Finset.disjoint_empty_left _)
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hcross q hq p hp hqp (by rw [h]; exact Finset.disjoint_empty_right _)
  obtain ⟨p0, hp0⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
  have hXne : X.Nonempty := by
    obtain ⟨y, hy⟩ := (hne p0 hp0).1
    exact ⟨y, (hsub p0 hp0).1 hy⟩
  have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
  -- the deletion bound at each point
  have hdel : ∀ x ∈ X, ∑ p ∈ F.filter (fun p => x ∉ p.1),
      (1 : ℚ) / ((p.1.card + (p.2.erase x).card).choose p.1.card : ℕ) ≤ 1 := by
    intro x hx
    set Fx := (F.filter (fun p => x ∉ p.1)).image (fun p => (p.1, p.2.erase x)) with hFx
    have hinj : Set.InjOn (fun p : Finset α × Finset α => (p.1, p.2.erase x))
        (F.filter (fun p => x ∉ p.1) : Set (Finset α × Finset α)) := by
      intro p hp q hq hpq
      by_contra hne'
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      have h1 : p.1 = q.1 := by simpa using congrArg Prod.fst hpq
      exact hcross p hp.1 q hq.1 hne' (by rw [h1]; exact hdisj q hq.1)
    have hsum : ∑ p ∈ Fx, w p = ∑ p ∈ F.filter (fun p => x ∉ p.1),
        (1 : ℚ) / ((p.1.card + (p.2.erase x).card).choose p.1.card : ℕ) := by
      rw [hFx, Finset.sum_image hinj]; rfl
    rw [← hsum]
    refine ih (X.erase x).card ?_ (X.erase x) rfl Fx ?_ ?_ ?_
    · rw [Finset.card_erase_of_mem hx]; omega
    · intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      simp only [Finset.mem_filter] at hp
      refine ⟨fun y hy => Finset.mem_erase.mpr ⟨fun h => hp.2 (h ▸ hy), (hsub p hp.1).1 hy⟩,
        Finset.erase_subset_erase x (hsub p hp.1).2⟩
    · intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      simp only [Finset.mem_filter] at hp
      exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (hdisj p hp.1)
    · intro p' hp' q' hq' hpq'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
      simp only [Finset.mem_filter] at hp hq
      have hpq : p ≠ q := fun h => hpq' (by rw [h])
      intro hd
      apply hcross p hp.1 q hq.1 hpq
      rw [Finset.disjoint_left] at hd ⊢
      intro y hy hyq
      have hyx : y ≠ x := fun h => hp.2 (h ▸ hy)
      exact hd hy (Finset.mem_erase.mpr ⟨hyx, hyq⟩)
  -- sum the deletion bounds over x ∈ X and swap the order of summation
  have htotal : ∑ x ∈ X, ∑ p ∈ F.filter (fun p => x ∉ p.1),
      (1 : ℚ) / ((p.1.card + (p.2.erase x).card).choose p.1.card : ℕ) ≤ X.card := by
    calc _ ≤ ∑ x ∈ X, (1 : ℚ) := Finset.sum_le_sum hdel
      _ = X.card := by simp
  have hswap : ∑ x ∈ X, ∑ p ∈ F.filter (fun p => x ∉ p.1),
      (1 : ℚ) / ((p.1.card + (p.2.erase x).card).choose p.1.card : ℕ) =
      ∑ p ∈ F, ∑ x ∈ X \ p.1,
      (1 : ℚ) / ((p.1.card + (p.2.erase x).card).choose p.1.card : ℕ) := by
    rw [Finset.sum_comm' (t' := F) (s' := fun p => X \ p.1)]
    intro x p
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  -- each pair contributes |X| * w p
  have hpair : ∀ p ∈ F, ∑ x ∈ X \ p.1,
      (1 : ℚ) / ((p.1.card + (p.2.erase x).card).choose p.1.card : ℕ) = X.card * w p := by
    intro p hp
    have hb : 1 ≤ p.2.card := Finset.card_pos.mpr (hne p hp).2
    have hsplit : X \ p.1 = p.2 ∪ (X \ (p.1 ∪ p.2)) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hy, hy1⟩; by_cases h2 : y ∈ p.2
        · exact Or.inl h2
        · exact Or.inr ⟨hy, by tauto⟩
      · rintro (h2 | ⟨hy, h⟩)
        · exact ⟨(hsub p hp).2 h2, Finset.disjoint_right.mp (hdisj p hp) h2⟩
        · exact ⟨hy, fun h1 => h (Or.inl h1)⟩
    have hdj : Disjoint p.2 (X \ (p.1 ∪ p.2)) := by
      rw [Finset.disjoint_left]; intro y hy h
      simp only [Finset.mem_sdiff, Finset.mem_union] at h; exact h.2 (Or.inr hy)
    rw [hsplit, Finset.sum_union hdj]
    have e1 : ∑ x ∈ p.2, (1 : ℚ) / ((p.1.card + (p.2.erase x).card).choose p.1.card : ℕ) =
        p.2.card * ((1 : ℚ) / ((p.1.card + (p.2.card - 1)).choose p.1.card : ℕ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.card_erase_of_mem hx]
    have e2 : ∑ x ∈ X \ (p.1 ∪ p.2),
        (1 : ℚ) / ((p.1.card + (p.2.erase x).card).choose p.1.card : ℕ) =
        (X \ (p.1 ∪ p.2)).card * w p := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hx2 : x ∉ p.2 := by
        simp only [Finset.mem_sdiff, Finset.mem_union] at hx; exact fun h => hx.2 (Or.inr h)
      rw [Finset.erase_eq_of_notMem hx2]; rfl
    have hcard : (X \ (p.1 ∪ p.2)).card + (p.1.card + p.2.card) = X.card := by
      have hu : p.1 ∪ p.2 ⊆ X := Finset.union_subset (hsub p hp).1 (hsub p hp).2
      rw [← Finset.card_union_of_disjoint (hdisj p hp), Finset.card_sdiff_of_subset hu]
      have := Finset.card_le_card hu; omega
    rw [e1, e2]
    have hk := key p.1.card p.2.card hb
    rw [mul_one_div, hk]
    unfold w
    have hc : ((X \ (p.1 ∪ p.2)).card : ℚ) = X.card - (p.1.card + p.2.card) := by
      rw [← hcard]; push_cast; ring
    rw [hc]; push_cast; ring
  rw [hswap, Finset.sum_congr rfl hpair, ← Finset.mul_sum] at htotal
  have hX : (0 : ℚ) < X.card := by exact_mod_cast hXpos
  nlinarith

end Bollobas


end

section

/-! Dyadic density bounds for mutually crossing pairs. These will be used
on faces of a weakly crossing family containing a singleton positive side. -/
set_option autoImplicit false
open Finset

namespace BollobasDensity
variable {α : Type*} [Fintype α] [DecidableEq α]

def dyadic (p : Finset α × Finset α) : ℚ := 1 / 2 ^ (p.1.card + p.2.card)

def Strong (F : Finset (Finset α × Finset α)) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p.2 ∩ q.1).Nonempty

theorem weighted_bound (F : Finset (Finset α × Finset α)) (M : ℚ) (hM : 0 ≤ M)
    (hd : ∀ p ∈ F, Disjoint p.1 p.2) (hc : Strong F)
    (ht : ∀ p ∈ F, ((p.1.card + p.2.card).choose p.1.card : ℚ) ≤
      M * 2 ^ (p.1.card + p.2.card)) :
    ∑ p ∈ F, dyadic p ≤ M := by
  have hb := Bollobas.bollobas (Fintype.card α) univ (by simp) F
    (fun p _ => ⟨subset_univ _, subset_univ _⟩) hd (by
      intro p hp q hq hne hdis
      obtain ⟨i, hi⟩ := hc q hq p hp hne.symm
      exact disjoint_left.mp hdis (mem_inter.mp hi).2 (mem_inter.mp hi).1)
  calc
    _ ≤ ∑ p ∈ F, M * Bollobas.w p := by
      apply sum_le_sum
      intro p hp
      have hpow : (0 : ℚ) < 2 ^ (p.1.card + p.2.card) := by positivity
      have hchoose : (0 : ℚ) < ((p.1.card + p.2.card).choose p.1.card : ℕ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
      have h : (1 : ℚ) / 2 ^ (p.1.card + p.2.card) ≤
          M / ((p.1.card + p.2.card).choose p.1.card : ℕ) :=
        (div_le_div_iff₀ hpow hchoose).mpr (by simpa using ht p hp)
      simpa only [dyadic, Bollobas.w, mul_one_div] using h
    _ = M * ∑ p ∈ F, Bollobas.w p := (mul_sum ..).symm
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hb hM
    _ = M := mul_one _

theorem two_choose_le (n k : ℕ) (hn : 1 ≤ n) : 2 * n.choose k ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases he : n = 1
    · subst n
      by_cases hk : k ≤ 1
      · interval_cases k <;> norm_num
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      cases k with
      | zero =>
        simp only [Nat.choose_zero_right, mul_one, pow_succ]
        have : 0 < 2 ^ m := by positivity
        omega
      | succ k =>
        rw [Nat.choose_succ_succ, pow_succ]
        have h1 := ih m (by omega) k (by omega)
        have h2 := ih m (by omega) (k + 1) (by omega)
        simp only [Nat.succ_eq_add_one]
        omega

theorem eight_choose_le (n k : ℕ) (hn : 3 ≤ n) : 8 * n.choose k ≤ 3 * 2 ^ n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases he : n = 3
    · subst n
      by_cases hk : k ≤ 3
      · interval_cases k <;> norm_num
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      cases k with
      | zero =>
        simp only [Nat.choose_zero_right, mul_one, pow_succ]
        have hm : 1 ≤ m := by omega
        have hp : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
        norm_num at hp
        omega
      | succ k =>
        rw [Nat.choose_succ_succ, pow_succ]
        have h1 := ih m (by omega) k (by omega)
        have h2 := ih m (by omega) (k + 1) (by omega)
        simp only [Nat.succ_eq_add_one]
        omega

theorem half (F : Finset (Finset α × Finset α))
    (hd : ∀ p ∈ F, Disjoint p.1 p.2) (hc : Strong F)
    (hne : ∀ p ∈ F, p.1.Nonempty) : ∑ p ∈ F, dyadic p ≤ (1 / 2 : ℚ) := by
  apply weighted_bound F (1 / 2) (by norm_num) hd hc
  intro p hp
  have hn := card_pos.mpr (hne p hp)
  have h := two_choose_le (p.1.card + p.2.card) p.1.card (by omega)
  have h' : 2 * ((p.1.card + p.2.card).choose p.1.card : ℚ) ≤
      2 ^ (p.1.card + p.2.card) := by exact_mod_cast h
  linarith

theorem three_eighths (F : Finset (Finset α × Finset α))
    (hd : ∀ p ∈ F, Disjoint p.1 p.2) (hc : Strong F)
    (hs : ∀ p ∈ F, 3 ≤ p.1.card + p.2.card) :
    ∑ p ∈ F, dyadic p ≤ (3 / 8 : ℚ) := by
  apply weighted_bound F (3 / 8) (by norm_num) hd hc
  intro p hp
  have h := eight_choose_le (p.1.card + p.2.card) p.1.card (hs p hp)
  have h' : 8 * ((p.1.card + p.2.card).choose p.1.card : ℚ) ≤
      3 * 2 ^ (p.1.card + p.2.card) := by exact_mod_cast h
  linarith

end BollobasDensity

end

section

set_option autoImplicit false
open Finset WindowSetPairs BollobasDensity

namespace BlockingFace
variable {t : ℕ}

def face (D : Finset (Fin t)) : Finset (Finset (Fin t)) := cylinder (∅, D)
def active (F : Finset (Pair (Fin t))) (D : Finset (Fin t)) : Finset (Pair (Fin t)) :=
  F.filter (fun p => Disjoint p.1 D)
def project (D : Finset (Fin t)) (p : Pair (Fin t)) : Pair (Fin t) := (p.1, p.2 \ D)

theorem face_card (D : Finset (Fin t)) : (face D).card = 2 ^ (t - D.card) := by
  simpa [face] using cylinder_card (r := (∅, D)) (disjoint_empty_left D)

theorem scaled_face_card (D : Finset (Fin t)) : 2 ^ D.card * (face D).card = 2 ^ t := by
  rw [face_card, ← pow_add]
  have hd : D.card ≤ t := by simpa using card_le_univ D
  congr 1
  omega

theorem projected_count (D : Finset (Fin t)) (p : Pair (Fin t))
    (hd : Disjoint p.1 p.2) (hD : Disjoint p.1 D) :
    (2 : ℚ) ^ D.card * (cylinder (p.1, p.2 ∪ D)).card =
      2 ^ t * dyadic (project D p) := by
  have hd' : Disjoint p.1 (p.2 ∪ D) := disjoint_union_right.mpr ⟨hd, hD⟩
  have hcard : (p.2 ∪ D).card = (p.2 \ D).card + D.card := by
    rw [← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint]
  have hk : p.1.card + (p.2 \ D).card + D.card ≤ t := by
    have h := card_le_univ (p.1 ∪ (p.2 ∪ D))
    rw [card_union_of_disjoint hd', hcard] at h
    simpa only [Fintype.card_fin, Nat.add_assoc] using h
  rw [cylinder_card hd']
  simp only [Fintype.card_fin, Prod.fst, Prod.snd, hcard, Nat.cast_pow, Nat.cast_ofNat]
  unfold dyadic project
  simp only [Prod.fst, Prod.snd, mul_one_div]
  apply (eq_div_iff (by positivity : (2 : ℚ) ^ (p.1.card + (p.2 \ D).card) ≠ 0)).mpr
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- An upper bound for the blocked rows in a fixed zero face gives an
upper bound for all blocked rows. No crossing hypothesis is needed here. -/
theorem count_bound (F : Finset (Pair (Fin t))) (D : Finset (Fin t))
    (hd : ∀ p ∈ F, Disjoint p.1 p.2) :
    (2 : ℚ) ^ D.card * (blocked F).card + 2 ^ t ≤
      2 ^ D.card * 2 ^ t + 2 ^ t * ∑ p ∈ active F D, dyadic (project D p) := by
  have hsub : blocked F ∩ face D ⊆
      (active F D).biUnion (fun p => cylinder (p.1, p.2 ∪ D)) := by
    intro R hR
    obtain ⟨hR, hface⟩ := mem_inter.mp hR
    obtain ⟨p, hp, hPR, hQR⟩ := (mem_filter.mp hR).2
    have hDR : Disjoint D R := (mem_cylinder.mp hface).2
    have hPD : Disjoint p.1 D := disjoint_of_subset_left hPR hDR.symm
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨hp, hPD⟩, mem_cylinder.mpr ⟨hPR, ?_⟩⟩
    exact disjoint_union_left.mpr ⟨hQR, hDR⟩
  have hinside : (blocked F ∩ face D).card ≤
      ∑ p ∈ active F D, (cylinder (p.1, p.2 ∪ D)).card :=
    (card_le_card hsub).trans (card_biUnion_le ..)
  have hscaled : (2 : ℚ) ^ D.card * (blocked F ∩ face D).card ≤
      2 ^ t * ∑ p ∈ active F D, dyadic (project D p) := by
    calc
      _ ≤ (2 : ℚ) ^ D.card * ∑ p ∈ active F D, ((cylinder (p.1, p.2 ∪ D)).card : ℚ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hinside
      _ = ∑ p ∈ active F D, (2 : ℚ) ^ D.card * (cylinder (p.1, p.2 ∪ D)).card := mul_sum ..
      _ = ∑ p ∈ active F D, (2 : ℚ) ^ t * dyadic (project D p) := by
        apply sum_congr rfl
        intro p hp
        have hmem := mem_filter.mp hp
        exact projected_count D p (hd p hmem.1) hmem.2
      _ = _ := (mul_sum ..).symm
  have hbase : (blocked F).card + (face D).card ≤ 2 ^ t + (blocked F ∩ face D).card := by
    have h := card_le_univ (blocked F ∪ face D)
    have h' := card_union_add_card_inter (blocked F) (face D)
    simp only [Fintype.card_finset, Fintype.card_fin] at h
    omega
  have hbase' : ((blocked F).card : ℚ) + (face D).card ≤
      2 ^ t + (blocked F ∩ face D).card := by exact_mod_cast hbase
  have h := mul_le_mul_of_nonneg_left hbase' (show 0 ≤ (2 : ℚ) ^ D.card by positivity)
  have hf : (2 : ℚ) ^ D.card * (face D).card = 2 ^ t := by exact_mod_cast scaled_face_card D
  nlinarith

theorem project_injective (F : Finset (Pair (Fin t))) (D : Finset (Fin t))
    (hd : ∀ p ∈ F, Disjoint p.1 p.2) (hc : Strong F) :
    Set.InjOn (project D) (F : Set (Pair (Fin t))) := by
  intro p hp q hq heq
  by_contra hne
  obtain ⟨i, hi⟩ := hc p hp q hq hne
  have hPQ := congrArg (fun r : Pair (Fin t) => r.1) heq
  change p.1 = q.1 at hPQ
  have hip : i ∈ p.1 := by rw [hPQ]; exact (mem_inter.mp hi).2
  exact disjoint_left.mp (hd p hp) hip (mem_inter.mp hi).1

theorem project_strong (F : Finset (Pair (Fin t))) (D : Finset (Fin t))
    (hD : ∀ p ∈ F, Disjoint p.1 D) (hc : Strong F) :
    Strong (F.image (project D)) := by
  intro p hp q hq hne
  obtain ⟨p, hpF, rfl⟩ := mem_image.mp hp
  obtain ⟨q, hqF, rfl⟩ := mem_image.mp hq
  have hpq : p ≠ q := fun h => hne (h ▸ rfl)
  obtain ⟨i, hi⟩ := hc p hpF q hqF hpq
  refine ⟨i, mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hi).1, ?_⟩, (mem_inter.mp hi).2⟩⟩
  exact disjoint_left.mp (hD q hqF) (mem_inter.mp hi).2

theorem projected_half (F : Finset (Pair (Fin t))) (D : Finset (Fin t))
    (hd : ∀ p ∈ F, Disjoint p.1 p.2) (hc : Strong F)
    (hD : ∀ p ∈ F, Disjoint p.1 D) (hne : ∀ p ∈ F, p.1.Nonempty) :
    ∑ p ∈ F, dyadic (project D p) ≤ (1 / 2 : ℚ) := by
  rw [← sum_image (project_injective F D hd hc)]
  refine BollobasDensity.half _ ?_ (project_strong F D hD hc) ?_
  · intro p hp
    obtain ⟨p, hpF, rfl⟩ := mem_image.mp hp
    exact disjoint_of_subset_right sdiff_subset (hd p hpF)
  · intro p hp
    obtain ⟨p, hpF, rfl⟩ := mem_image.mp hp
    exact hne p hpF

theorem projected_three_eighths (F : Finset (Pair (Fin t))) (D : Finset (Fin t))
    (hd : ∀ p ∈ F, Disjoint p.1 p.2) (hc : Strong F)
    (hD : ∀ p ∈ F, Disjoint p.1 D)
    (hs : ∀ p ∈ F, 3 ≤ p.1.card + (p.2 \ D).card) :
    ∑ p ∈ F, dyadic (project D p) ≤ (3 / 8 : ℚ) := by
  rw [← sum_image (project_injective F D hd hc)]
  refine BollobasDensity.three_eighths _ ?_ (project_strong F D hD hc) ?_
  · intro p hp
    obtain ⟨p, hpF, rfl⟩ := mem_image.mp hp
    exact disjoint_of_subset_right sdiff_subset (hd p hpF)
  · intro p hp
    obtain ⟨p, hpF, rfl⟩ := mem_image.mp hp
    exact hs p hpF

end BlockingFace

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset WindowSetPairs BollobasDensity BlockingFace

namespace SingletonBlocking
variable {t : ℕ} {F : Finset (Pair (Fin t))}

theorem of_transversal (D : Finset (Fin t)) (hD : D.card ≤ 3)
    (hd : ∀ p ∈ F, Disjoint p.1 p.2)
    (hhit : ∀ p ∈ F, (p.1 ∩ D).Nonempty) :
    8 * (blocked F).card ≤ 7 * 2 ^ t := by
  have he : active F D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp' := mem_filter.mp hp
    obtain ⟨i, hi⟩ := hhit p hp'.1
    exact disjoint_left.mp hp'.2 (mem_inter.mp hi).1 (mem_inter.mp hi).2
  have h := count_bound F D hd
  rw [he, sum_empty, mul_zero, add_zero] at h
  have hb : ((blocked F).card : ℚ) ≤ 2 ^ t := by
    exact_mod_cast (show (blocked F).card ≤ 2 ^ t by simpa using card_le_univ (blocked F))
  have hp : (2 : ℚ) ^ D.card ≤ 8 := by
    have hh := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hD
    norm_num at hh
    exact_mod_cast hh
  have hm := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hb)
  have hr : (8 : ℚ) * (blocked F).card ≤ 7 * 2 ^ t := by nlinarith
  exact_mod_cast hr

theorem singleton_two (hF : ∀ p ∈ F, Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.card ≤ p.1.card + 1)
    (hc : Cross F) (r : Pair (Fin t)) (hr : r ∈ F) (hP : r.1.card = 1) (hQ : r.2.card = 2) :
    8 * (blocked F).card ≤ 7 * 2 ^ t := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hP
  apply of_transversal (insert a r.2) (by have := card_insert_le a r.2; omega)
    (fun p hp => (hF p hp).1)
  intro p hp
  by_cases he : p = r
  · subst p
    exact ⟨a, mem_inter.mpr ⟨by rw [ha]; simp, mem_insert_self ..⟩⟩
  · have hle : excess r ≤ excess p := by
      have hpq := (hF p hp).2.2
      unfold excess
      omega
    obtain ⟨i, hi⟩ := hc r hr p hp (Ne.symm he) hle
    exact ⟨i, mem_inter.mpr ⟨(mem_inter.mp hi).2, mem_insert_of_mem (mem_inter.mp hi).1⟩⟩

theorem singleton_one (hF : ∀ p ∈ F, Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.card ≤ p.1.card + 1)
    (hc : Cross F) (r : Pair (Fin t)) (hr : r ∈ F) (hP : r.1.card = 1) (hQ : r.2.card = 1) :
    8 * (blocked F).card ≤ 7 * 2 ^ t := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hP
  obtain ⟨b, hb⟩ := card_eq_one.mp hQ
  have hab : a ≠ b := by
    intro he
    exact disjoint_left.mp (hF r hr).1 (by rw [ha]; exact mem_singleton_self a)
      (by rw [hb, ← he]; simp)
  let D : Finset (Fin t) := {a, b}
  have hcard : D.card = 2 := by simp [D, hab]
  have hex : ∀ p ∈ active F D, excess p = -1 := by
    intro p hp
    obtain ⟨hpF, hpD⟩ := mem_filter.mp hp
    have hpr : p ≠ r := by
      intro he
      subst p
      exact disjoint_left.mp hpD (by rw [ha]; exact mem_singleton_self a) (by simp [D])
    have hlt : excess p < 0 := by
      by_contra hn
      have hle : excess r ≤ excess p := by unfold excess at *; omega
      obtain ⟨i, hi⟩ := hc r hr p hpF hpr.symm hle
      have hib : i = b := by simpa [hb] using (mem_inter.mp hi).1
      exact disjoint_left.mp hpD (mem_inter.mp hi).2 (by simp [D, hib])
    have hpq := (hF p hpF).2.2
    unfold excess at *
    omega
  have hstrong : Strong (active F D) := by
    intro p hp q hq hne
    exact hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne (by rw [hex p hp, hex q hq])
  have hm := projected_half (active F D) D
    (fun p hp => (hF p (mem_filter.mp hp).1).1) hstrong
    (fun p hp => (mem_filter.mp hp).2) (fun p hp => (hF p (mem_filter.mp hp).1).2.1)
  have h := count_bound F D (fun p hp => (hF p hp).1)
  rw [hcard] at h
  norm_num at h
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (2 : ℚ) ^ t by positivity)
  have hr' : (8 : ℚ) * (blocked F).card ≤ 7 * 2 ^ t := by nlinarith
  exact_mod_cast hr'

theorem singleton_empty (hF : ∀ p ∈ F, Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.card ≤ p.1.card + 1)
    (hc : Cross F) (r : Pair (Fin t)) (hr : r ∈ F) (hP : r.1.card = 1) (hQ : r.2 = ∅)
    (hother : ∀ p ∈ F, p ≠ r → 2 ≤ p.1.card) :
    8 * (blocked F).card ≤ 7 * 2 ^ t := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hP
  let D : Finset (Fin t) := {a}
  let A := active F D
  have hA : ∀ p ∈ A, p ∈ F ∧ Disjoint p.1 D ∧ p ≠ r := by
    intro p hp
    obtain ⟨hpF, hpD⟩ := mem_filter.mp hp
    refine ⟨hpF, hpD, ?_⟩
    intro he
    subst p
    exact disjoint_left.mp hpD (by rw [ha]; exact mem_singleton_self a) (by simp [D])
  have hex : ∀ p ∈ A, excess p = -1 ∨ excess p = 0 := by
    intro p hp
    have hp' := hA p hp
    have hlt : excess p < 1 := by
      by_contra hn
      have hle : excess r ≤ excess p := by
        have her : excess r = 1 := by simp [excess, hP, hQ]
        rw [her]
        omega
      have h := hc r hr p hp'.1 hp'.2.2.symm hle
      simpa [hQ] using h
    have hpq := (hF p hp'.1).2.2
    unfold excess at *
    omega
  have haQ : ∀ p ∈ A, a ∈ p.2 := by
    intro p hp
    have hle : excess p ≤ excess r := by
      have he := hex p hp
      simp only [excess, hP, hQ, card_empty]
      unfold excess at he
      omega
    obtain ⟨i, hi⟩ := hc p (hA p hp).1 r hr (hA p hp).2.2 hle
    have hia : i = a := by simpa [ha] using (mem_inter.mp hi).2
    simpa [hia] using (mem_inter.mp hi).1
  have hs : ∀ p ∈ A, 3 ≤ p.1.card + (p.2 \ D).card := by
    intro p hp
    have hp2 := hother p (hA p hp).1 (hA p hp).2.2
    have he := hex p hp
    have hcard : (p.2 \ D).card = p.2.card - 1 := by
      dsimp [D]
      rw [sdiff_singleton_eq_erase, card_erase_of_mem (haQ p hp)]
    rw [hcard]
    unfold excess at he
    omega
  have hneg : ∑ p ∈ A.filter (fun p => excess p = -1), dyadic (project D p) ≤ (3 / 8 : ℚ) := by
    refine projected_three_eighths _ D (fun p hp => (hF p (hA p (mem_filter.mp hp).1).1).1) ?_
      (fun p hp => (hA p (mem_filter.mp hp).1).2.1) (fun p hp => hs p (mem_filter.mp hp).1)
    intro p hp q hq hne
    have hp' := mem_filter.mp hp
    have hq' := mem_filter.mp hq
    exact hc p (hA p hp'.1).1 q (hA q hq'.1).1 hne (by rw [hp'.2, hq'.2])
  have hzero : ∑ p ∈ A.filter (fun p => ¬excess p = -1), dyadic (project D p) ≤ (3 / 8 : ℚ) := by
    refine projected_three_eighths _ D (fun p hp => (hF p (hA p (mem_filter.mp hp).1).1).1) ?_
      (fun p hp => (hA p (mem_filter.mp hp).1).2.1) (fun p hp => hs p (mem_filter.mp hp).1)
    intro p hp q hq hne
    have hp' := mem_filter.mp hp
    have hq' := mem_filter.mp hq
    have hep : excess p = 0 := (hex p hp'.1).resolve_left hp'.2
    have heq : excess q = 0 := (hex q hq'.1).resolve_left hq'.2
    exact hc p (hA p hp'.1).1 q (hA q hq'.1).1 hne (by rw [hep, heq])
  have hm : ∑ p ∈ A, dyadic (project D p) ≤ (3 / 4 : ℚ) := by
    have he := sum_filter_add_sum_filter_not A (fun p => excess p = -1) (fun p => dyadic (project D p))
    linarith
  have h := count_bound F D (fun p hp => (hF p hp).1)
  have hcard : D.card = 1 := by simp [D]
  rw [hcard] at h
  change 2 ^ 1 * ((blocked F).card : ℚ) + 2 ^ t ≤ 2 ^ 1 * 2 ^ t + 2 ^ t * ∑ p ∈ A, dyadic (project D p) at h
  norm_num at h
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (2 : ℚ) ^ t by positivity)
  have hr' : (8 : ℚ) * (blocked F).card ≤ 7 * 2 ^ t := by nlinarith
  exact_mod_cast hr'

theorem bound (hF : ∀ p ∈ F, Disjoint p.1 p.2 ∧ p.1.Nonempty ∧ p.2.card ≤ p.1.card + 1)
    (hc : Cross F) (hsg : ∃ r ∈ F, r.1.card = 1) :
    8 * (blocked F).card ≤ 7 * 2 ^ t := by
  by_cases htwo : ∃ r ∈ F, r.1.card = 1 ∧ r.2.card = 2
  · obtain ⟨r, hr, hP, hQ⟩ := htwo
    exact singleton_two hF hc r hr hP hQ
  by_cases hone : ∃ r ∈ F, r.1.card = 1 ∧ r.2.card = 1
  · obtain ⟨r, hr, hP, hQ⟩ := hone
    exact singleton_one hF hc r hr hP hQ
  have hempty : ∀ p ∈ F, p.1.card = 1 → p.2 = ∅ := by
    intro p hp hP
    have hb := (hF p hp).2.2
    have hn2 : p.2.card ≠ 2 := fun h => htwo ⟨p, hp, hP, h⟩
    have hn1 : p.2.card ≠ 1 := fun h => hone ⟨p, hp, hP, h⟩
    exact card_eq_zero.mp (by omega)
  obtain ⟨r, hr, hP⟩ := hsg
  have hQ := hempty r hr hP
  apply singleton_empty hF hc r hr hP hQ
  intro p hp hpr
  have hp1 := card_pos.mpr (hF p hp).2.1
  by_contra hn
  have hpP : p.1.card = 1 := by omega
  have hpQ := hempty p hp hpP
  have hle : excess r ≤ excess p := by simp [excess, hP, hQ, hpP, hpQ]
  have h := hc r hr p hp hpr.symm hle
  simpa [hQ] using h

end SingletonBlocking

end

section

set_option autoImplicit false
open WindowSetPairs
namespace ImprovedBlocking

theorem bound (t : ℕ) (F : Finset (Pair (Fin t)))
    (hF : ∀ r ∈ F, Disjoint r.1 r.2 ∧ r.1.Nonempty ∧ r.2.card ≤ r.1.card + 1)
    (hc : Cross F) : 107 * (blocked F).card ≤ 100 * 2 ^ t := by
  by_cases hsg : ∃ r ∈ F, r.1.card = 1
  · have h := SingletonBlocking.bound hF hc hsg
    omega
  · apply MinModulusMission.crossing_set_pair_blocking_bound_without_singletons t F _ hc
    intro r hr
    refine ⟨(hF r hr).1, ?_, (hF r hr).2.2⟩
    have h := Finset.card_pos.mpr (hF r hr).2.1
    have hne : r.1.card ≠ 1 := fun h => hsg ⟨r, hr, h⟩
    omega

end ImprovedBlocking

end

theorem solution (t : ℕ)
    (F : Finset (Finset (Fin t) × Finset (Fin t)))
    (hF : ∀ r ∈ F, Disjoint r.1 r.2 ∧ r.1.Nonempty ∧ r.2.card ≤ r.1.card + 1)
    (hcross : ∀ r ∈ F, ∀ r' ∈ F, r ≠ r' →
      (r.1.card : ℤ) - r.2.card ≤ (r'.1.card : ℤ) - r'.2.card → (r.2 ∩ r'.1).Nonempty) :
    107 * ((Finset.univ : Finset (Finset (Fin t))).filter
      (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)).card ≤ 100 * 2 ^ t := by
  exact ImprovedBlocking.bound t F hF hcross

#print axioms solution
