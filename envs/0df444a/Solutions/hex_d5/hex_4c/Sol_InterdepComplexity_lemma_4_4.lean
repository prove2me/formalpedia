-- Prove2me | solution 1 for InterdepComplexity.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:31:20.664483+00:00
-- url     : https://prove2.me/submissions/729fe3f5-79f8-4b5e-a02f-5d2a5a79ae5f

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_d7.hex_38.Def_InterdepComplexity_Reformulations

set_option autoImplicit false

namespace InterdepComplexity.L44

variable {n k : ℕ}

theorem join_self (s : Profile n k) (i : Fin n) : join i (s i) (others s i) = s := by
  funext j; unfold join others; by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem join_at (i : Fin n) (t : Fin k) (r : Others n k i) : join i t r i = t := by
  simp [join]

theorem others_join (i : Fin n) (t : Fin k) (r : Others n k i) : others (join i t r) i = r := by
  funext j; simp [others, join, j.2]

theorem join_inj {i : Fin n} {t u : Fin k} {r r' : Others n k i} (h : join i t r = join i u r') :
    t = u ∧ r = r' := by
  constructor
  · have := congrFun h i; simpa [join] using this
  · have := congrArg (fun s => others s i) h
    simpa [others_join] using this

theorem sum_single (x : AllocRule n k) (ρ : Fin n → Profile n k → ℝ) (s : Profile n k) (i0 : Fin n)
    (h1 : x i0 s = 1) (h0 : ∀ j, j ≠ i0 → x j s = 0) : ∑ i, x i s * ρ i s = ρ i0 s := by
  rw [Finset.sum_eq_sum_iff_of_le (fun _ _ => le_rfl) |>.mpr (fun _ _ => rfl)]
  rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [h0 j hj, zero_mul]) (by simp), h1, one_mul]

theorem ratio_ge (ρ : Fin n → Profile n k → ℝ) (x : AllocRule n k) (s : Profile n k) :
    1 / ∑ i, x i s * ρ i s ≤ ratioD ρ x := by
  unfold ratioD ratioV
  exact le_ciSup (f := fun s => 1 / ∑ i, x i s * ρ i s) (Set.finite_range _).bddAbove s

/-- the edge of agent `i` along the line `r` -/
noncomputable def edge (x : AllocRule n k) (i : Fin n) (r : Others n k i) : Finset (Profile n k) :=
  (Finset.univ.filter fun t => x i (join i t r) = 1).image fun t => join i t r

theorem mem_edge (x : AllocRule n k) (i : Fin n) (r : Others n k i) (s : Profile n k) :
    s ∈ edge x i r ↔ x i s = 1 ∧ others s i = r := by
  unfold edge
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨ht, others_join i t r⟩
  · rintro ⟨h1, rfl⟩; exact ⟨s i, by rw [join_self]; exact h1, join_self s i⟩

end InterdepComplexity.L44

open InterdepComplexity InterdepComplexity.L44 in
theorem solution {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : ∀ i s, 0 < ρ i s)
    (σ : SignalOrders n k) (α : ℝ) (hα : 1 ≤ α) :
    (∃ x ∈ detTruthful σ, ratioD ρ x ≤ α) ↔
      ∃ M : Set (Finset (Profile n k)), IsPerfectMatching (detHyperedges ρ σ α) M := by
  constructor
  · rintro ⟨x, ⟨⟨hx0, hx1, hxm⟩, hdet⟩, hr⟩
    have hsel : ∀ s, ∃ i, x i s = 1 := by
      intro s
      by_contra h
      push Not at h
      have : ∑ i, x i s = 0 := Finset.sum_eq_zero fun i _ => (hdet i s).resolve_right (h i)
      rw [hx1 s] at this; norm_num at this
    have huniq : ∀ s i j, x i s = 1 → x j s = 1 → i = j := by
      intro s i j hi hj
      by_contra hij
      have h2 : x i s + x j s ≤ ∑ l, x l s := by
        rw [← Finset.sum_pair (f := fun l => x l s) hij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun l _ _ => hx0 l s)
      rw [hx1 s, hi, hj] at h2; norm_num at h2
    have hbound : ∀ i s, x i s = 1 → 1 / α ≤ ρ i s := by
      intro i s hi
      by_contra hc
      push Not at hc
      have h0 : ∀ j, j ≠ i → x j s = 0 := fun j hj =>
        (hdet j s).resolve_right fun e => hj (huniq s j i e hi)
      have hge := ratio_ge ρ x s
      rw [sum_single x ρ s i hi h0] at hge
      have hρi := hρ i s
      have : α < 1 / ρ i s := by
        rw [lt_div_iff₀ hρi]
        rw [lt_div_iff₀ (by linarith)] at hc
        linarith
      linarith
    refine ⟨{e | ∃ i r, e = edge x i r}, ?_, fun s => ?_⟩
    · rintro e ⟨i, r, rfl⟩
      refine ⟨i, ⟨Finset.univ.filter fun t => x i (join i t r) = 1, r, ?_, rfl⟩, ?_⟩
      · intro t t' h ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        have hm := hxm i r t t' h
        rw [ht] at hm
        rcases hdet i (join i t' r) with e | e
        · rw [e] at hm; norm_num at hm
        · exact e
      · intro s hs
        exact hbound i s ((mem_edge x i r s).1 hs).1
    · obtain ⟨i, hi⟩ := hsel s
      refine ⟨edge x i (others s i), ⟨⟨i, _, rfl⟩, (mem_edge x i _ s).2 ⟨hi, rfl⟩⟩, ?_⟩
      rintro e ⟨⟨j, r, rfl⟩, hs⟩
      obtain ⟨hj, rfl⟩ := (mem_edge x j r s).1 hs
      obtain rfl := huniq s i j hi hj
      rfl
  · rintro ⟨M, hME, hM⟩
    -- the edge through `s` and its agent
    choose es hes hesu using hM
    have hE : ∀ s, es s ∈ detHyperedges ρ σ α := fun s => hME (hes s).1
    let ι : {e // e ∈ detHyperedges ρ σ α} → Fin n := fun e => e.2.choose
    have hι : ∀ e : {e // e ∈ detHyperedges ρ σ α},
        e.1 ∈ hyperedgesOf σ (ι e) ∧ ∀ s ∈ e.1, 1 / α ≤ ρ (ι e) s := fun e => e.2.choose_spec
    let ag : Profile n k → Fin n := fun s => ι ⟨es s, hE s⟩
    have hag : ∀ s s', es s = es s' → ag s = ag s' := by
      intro s s' h
      simp only [ag]
      congr 1
      exact Subtype.ext h
    have hes_eq : ∀ s s', s' ∈ es s → es s' = es s := fun s s' h =>
      (hesu s' (es s) ⟨(hes s).1, h⟩).symm
    let x : AllocRule n k := fun i s => if ag s = i then 1 else 0
    have hx1 : ∀ s, x (ag s) s = 1 := fun s => by simp [x]
    have hx0 : ∀ s j, j ≠ ag s → x j s = 0 := fun s j hj => by simp [x, Ne.symm hj]
    refine ⟨x, ⟨⟨fun i s => by simp only [x]; split_ifs <;> norm_num, fun s => ?_, ?_⟩,
      fun i s => by simp only [x]; split_ifs <;> simp⟩, ?_⟩
    · rw [Finset.sum_eq_single (ag s) (fun j _ hj => hx0 s j hj) (by simp), hx1 s]
    · intro i r t t' h
      simp only [x]
      by_cases ht : ag (join i t r) = i
      · -- the edge through `(t, r)` belongs to `i`
        set s := join i t r with hsdef
        have key : ∀ j, ι ⟨es s, hE s⟩ = j → es s ∈ hyperedgesOf σ j :=
          fun j hj => hj ▸ (hι _).1
        obtain ⟨S, r'', hS, hSe⟩ := key i ht
        have hsmem : s ∈ es s := (hes s).2
        rw [hSe] at hsmem
        obtain ⟨u, hu, hju⟩ := Finset.mem_image.1 hsmem
        obtain ⟨rfl, rfl⟩ := join_inj hju
        have ht'S : t' ∈ S := hS u t' h hu
        have hmem' : join i t' r'' ∈ es s := by
          rw [hSe]; exact Finset.mem_image.2 ⟨t', ht'S, rfl⟩
        have := hag _ _ (hes_eq s _ hmem')
        rw [if_pos ht, if_pos (this.trans ht)]
      · rw [if_neg ht]; split_ifs <;> norm_num
    · unfold ratioD ratioV
      apply Real.iSup_le _ (by linarith)
      intro s
      rw [sum_single x ρ s _ (hx1 s) (hx0 s)]
      have hge : 1 / α ≤ ρ (ag s) s := (hι ⟨es s, hE s⟩).2 s (hes s).2
      have hρi := hρ (ag s) s
      rw [div_le_iff₀ hρi]
      rw [div_le_iff₀ (by linarith)] at hge
      linarith
