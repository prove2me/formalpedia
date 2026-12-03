-- Prove2me | solution 1 for almost_nav_theorem3_weak_progress
-- status  : ACCEPTED   (prove)
-- author  : @avi
-- created : 2026-12-02T19:32:47.840716+00:00
-- url     : https://prove2.me/submissions/e51fabe5-14bc-47d1-b8df-9658e1dd9a4d

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

/-- Theorem 3, non-strict-progress version (no unique-distances assumption).

Proof (one-at-a-time clique peeling). Let `c = ⌈1/(1-γ)⌉`.
* Key step: for any `S` with `|S| = c`, assign every point `r` to some closest `o(r) ∈ S`
  (ties broken arbitrarily). The fibres partition `P`, so some `v ∈ S` owns at most `n/c ≤
  (1-γ)n` points. If `v` has edges to `S \ {v}`, it makes non-strict progress to every point it
  does not own, hence to at least `γ n ≥ γ (n-1)` points.
* Induction on the set `T` of points still to satisfy: if `|T| ≥ c`, pick `S ⊆ T`, satisfy the
  good `v` with `c - 1` edges, and recurse on `T \ {v}`; otherwise join each remaining point to
  everything (fewer than `c` such points).
* Counting: `|E| ≤ n(c-1) + (c-1)(n-1) ≤ 2n/(1-γ) ≤ 4n/(1-γ)`. -/
theorem solution {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hd : IsDistance d) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ G : Graph V, (∀ v, v ∉ G v) ∧ IsWeaklyAlmostNavigable d G γ ∧
      (numEdges G : ℝ) ≤ 4 / (1 - γ) * (Fintype.card V : ℝ) := by
  classical
  have hγ' : 0 < 1 - γ := by linarith
  have hdnn : ∀ x y, 0 ≤ d x y := fun x y => by
    by_cases h : x = y
    · subst h; exact (hd.self_eq_zero x).ge
    · exact (hd.pos_of_ne x y h).le
  -- Block size `c = ⌈1/(1-γ)⌉`.
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈1 / (1 - γ)⌉₊ := ⟨_, rfl⟩
  have hc1 : 1 / (1 - γ) ≤ (c : ℝ) := hc ▸ Nat.le_ceil _
  have hc2 : (c : ℝ) < 1 / (1 - γ) + 1 := hc ▸ Nat.ceil_lt_add_one (by positivity)
  have h1c : 1 ≤ (1 - γ) * (c : ℝ) := by
    have := mul_le_mul_of_nonneg_left hc1 hγ'.le
    rwa [mul_one_div_cancel hγ'.ne'] at this
  have hcpos : 1 ≤ c := by
    have : (1 : ℝ) ≤ c := by nlinarith [mul_nonneg hγ0 (Nat.cast_nonneg (α := ℝ) c)]
    exact_mod_cast this
  have hnR : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  -- Key step: in any block of size `c`, some point is satisfied by a clique on the block.
  have key : ∀ S : Finset V, S.card = c → ∃ v ∈ S, ∀ G : Graph V, S.erase v ⊆ G v →
      γ * ((Fintype.card V : ℝ) - 1) ≤ ((weakProgressSet d G v).card : ℝ) := by
    intro S hS
    have hSne : S.Nonempty := by rw [← Finset.card_pos, hS]; omega
    have hown : ∀ r, ∃ x ∈ S, ∀ y ∈ S, d x r ≤ d y r := fun r =>
      S.exists_min_image (fun x => d x r) hSne
    choose o ho hmin using hown
    have hSR : (0 : ℝ) < S.card := by rw [hS]; exact_mod_cast hcpos
    have hfib : (Fintype.card V : ℝ) =
        ∑ v ∈ S, ((Finset.univ.filter fun r => o r = v).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V)) (t := S)
        (f := o) (fun r _ => ho r)
      rw [Finset.card_univ] at this
      exact_mod_cast this
    have hcancel : (S.card : ℝ) * ((Fintype.card V : ℝ) / S.card) = Fintype.card V := by
      field_simp
    have hsum : ∑ v ∈ S, ((Finset.univ.filter fun r => o r = v).card : ℝ) ≤
        ∑ _v ∈ S, (Fintype.card V : ℝ) / S.card := by
      rw [← hfib, Finset.sum_const, nsmul_eq_mul, hcancel]
    obtain ⟨v, hvS, hv⟩ := Finset.exists_le_of_sum_le hSne hsum
    refine ⟨v, hvS, fun G hG => ?_⟩
    -- `v` makes non-strict progress to every point it does not own.
    have hsub : Finset.univ.filter (fun r => ¬ o r = v) ⊆ weakProgressSet d G v := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [weakProgressSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨o r, hG (Finset.mem_erase.mpr ⟨hr, ho r⟩), hmin r v hvS⟩
    have h1 : ((Finset.univ.filter fun r => ¬ o r = v).card : ℝ) ≤
        (weakProgressSet d G v).card := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : ((Finset.univ.filter fun r => o r = v).card : ℝ) +
        (Finset.univ.filter fun r => ¬ o r = v).card = Fintype.card V := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun r => o r = v)
      rw [Finset.card_univ] at this
      exact_mod_cast this
    have h3 : (Fintype.card V : ℝ) / S.card ≤ (1 - γ) * Fintype.card V := by
      rw [div_le_iff₀ hSR, hS]
      nlinarith
    nlinarith
  -- Induction on the set `T` of points still to be satisfied.
  have main : ∀ k : ℕ, ∀ T : Finset V, T.card = k → ∃ G : Graph V, (∀ v, v ∉ G v) ∧
      (∀ p ∈ T, γ * ((Fintype.card V : ℝ) - 1) ≤ ((weakProgressSet d G p).card : ℝ)) ∧
      ∃ L : Finset V, L.card ≤ c - 1 ∧ ∀ p, p ∉ L → (G p).card ≤ c - 1 := by
    intro k
    refine Nat.strong_induction_on k fun k ih => ?_
    intro T hT
    by_cases hlt : T.card < c
    · -- Few points left: join each of them to everything.
      let G0 : Graph V := fun p => if p ∈ T then Finset.univ.erase p else ∅
      refine ⟨G0, ?_, ?_, T, by omega, ?_⟩
      · intro v
        by_cases hv : v ∈ T <;> simp [G0, hv]
      · intro p hp
        have hsub : Finset.univ.erase p ⊆ weakProgressSet d G0 p := by
          intro r hr
          simp only [weakProgressSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨r, ?_, ?_⟩
          · simp only [G0, if_pos hp]
            exact hr
          · rw [hd.self_eq_zero]
            exact hdnn p r
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at hcard
        have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨p⟩
        have h4 : (Fintype.card V : ℝ) - 1 ≤ (weakProgressSet d G0 p).card := by
          have h5 : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (weakProgressSet d G0 p).card := by
            exact_mod_cast hcard
          rwa [Nat.cast_sub hn1, Nat.cast_one] at h5
        have hn1R : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
          have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn1
          linarith
        nlinarith [mul_le_mul_of_nonneg_right hγ1.le hn1R]
      · intro p hp
        simp [G0, hp]
    · -- Satisfy one good point of a block `S ⊆ T`, then recurse on `T \ {v}`.
      push Not at hlt
      obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq hlt
      obtain ⟨v, hvS, hv⟩ := key S hS
      have hvT : v ∈ T := hST hvS
      obtain ⟨G', hloop', hsat', L, hL, hdeg'⟩ :=
        ih (T.erase v).card (by rw [Finset.card_erase_of_mem hvT]; omega) (T.erase v) rfl
      refine ⟨Function.update G' v (S.erase v), ?_, ?_, L, hL, ?_⟩
      · intro p
        by_cases hp : p = v
        · subst hp
          simp
        · rw [Function.update_of_ne hp]
          exact hloop' p
      · intro p hp
        by_cases hpv : p = v
        · subst hpv
          exact hv _ (by simp)
        · have hG : Function.update G' v (S.erase v) p = G' p := Function.update_of_ne hpv _ _
          have heq : weakProgressSet d (Function.update G' v (S.erase v)) p =
              weakProgressSet d G' p := by
            ext r
            simp only [weakProgressSet, Finset.mem_filter, Finset.mem_univ, true_and, hG]
          rw [heq]
          exact hsat' p (Finset.mem_erase.mpr ⟨hpv, hp⟩)
      · intro p hp
        by_cases hpv : p = v
        · subst hpv
          simp [Finset.card_erase_of_mem hvS, hS]
        · rw [Function.update_of_ne hpv]
          exact hdeg' p hp
  obtain ⟨G, hloop, hsat, L, hL, hdeg⟩ := main _ Finset.univ rfl
  refine ⟨G, hloop, fun p => hsat p (Finset.mem_univ p), ?_⟩
  -- Edge count: at most `c - 1` edges per point, plus `n - 1` for each of the `≤ c - 1`
  -- leftover points.
  have hbound : ∀ p, (G p).card ≤ (c - 1) + (if p ∈ L then Fintype.card V - 1 else 0) := by
    intro p
    by_cases hp : p ∈ L
    · have hsub : G p ⊆ Finset.univ.erase p := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hloop p (h ▸ hx), Finset.mem_univ _⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at this
      rw [if_pos hp]
      omega
    · rw [if_neg hp]
      have := hdeg p hp
      omega
  have hE : numEdges G ≤ Fintype.card V * (c - 1) + L.card * (Fintype.card V - 1) := by
    unfold numEdges
    calc ∑ p, (G p).card
        ≤ ∑ p, ((c - 1) + (if p ∈ L then Fintype.card V - 1 else 0)) :=
          Finset.sum_le_sum fun p _ => hbound p
      _ = Fintype.card V * (c - 1) + L.card * (Fintype.card V - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          simp
  have hE2 : numEdges G ≤ 2 * Fintype.card V * (c - 1) := by
    calc numEdges G ≤ Fintype.card V * (c - 1) + L.card * (Fintype.card V - 1) := hE
      _ ≤ Fintype.card V * (c - 1) + (c - 1) * Fintype.card V :=
          Nat.add_le_add_left (Nat.mul_le_mul hL (Nat.sub_le _ 1)) _
      _ = 2 * Fintype.card V * (c - 1) := by ring
  have hcR : ((c - 1 : ℕ) : ℝ) ≤ 1 / (1 - γ) := by
    rw [Nat.cast_sub hcpos, Nat.cast_one]
    linarith
  have hE3 : (numEdges G : ℝ) ≤ 2 * Fintype.card V * ((c - 1 : ℕ) : ℝ) := by
    exact_mod_cast hE2
  have hinv : 0 ≤ 1 / (1 - γ) := by positivity
  calc (numEdges G : ℝ) ≤ 2 * Fintype.card V * ((c - 1 : ℕ) : ℝ) := hE3
    _ ≤ 2 * Fintype.card V * (1 / (1 - γ)) := by gcongr
    _ ≤ 4 / (1 - γ) * Fintype.card V := by
        rw [show (4 : ℝ) / (1 - γ) = 4 * (1 / (1 - γ)) by ring]
        nlinarith [mul_nonneg hnR hinv]
