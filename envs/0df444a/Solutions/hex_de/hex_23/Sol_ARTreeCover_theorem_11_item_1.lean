-- Prove2me | solution 1 for ARTreeCover.theorem_11_item_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:11:56.747472+00:00
-- url     : https://prove2.me/submissions/f93887fe-06b4-49b5-a021-08e6524c5a8e

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_64.hex_16.Def_ARTreeCover_IsPairwiseCover

open scoped ENNReal
open ARTreeCover

section Layers
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

private inductive Hops (B : Finset V) (c : V) : V → ℕ → Prop where
  | root (hc : c ∈ B) : Hops B c c 0
  | step {x y : V} {i : ℕ} (h : Hops B c x i) (hy : y ∈ B) (e : R x y) : Hops B c y (i + 1)

omit [DecidableEq V] in
private theorem enlarge {B C : Finset V} (hs : B ⊆ C) {c y : V} {i : ℕ}
    (h : Hops R B c y i) : Hops R C c y i := by
  induction h with
  | root hc => exact .root (hs hc)
  | step _ hy e ih => exact .step ih (hs hy) e

private def Layer (k : ℕ) (S : Finset V) : Prop :=
  ∃ P : Set (Finset V),
    (∀ x ∈ S, ∃ B ∈ P, x ∈ B) ∧
    (∀ B ∈ P, B ⊆ S ∧ ∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) ∧
    (∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, ∀ y ∈ B, R x y → A = B)

omit [DecidableEq V] in
private theorem grow (hr : ∀ x, R x x) (U : Finset V) (hU : U.Nonempty)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ B D : Finset V, B.Nonempty ∧ B ⊆ D ∧ D ⊆ U ∧
      (D.card : ℝ) ≤ q * B.card ∧
      (∀ x ∈ B, ∀ y ∈ U, R x y → y ∈ D) ∧
      (∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) := by
  classical
  obtain ⟨c, hc⟩ := hU
  by_contra hn
  have aux : ∀ j : ℕ, j ≤ k → ∃ B : Finset V, c ∈ B ∧ B ⊆ U ∧
      (∀ x ∈ B, Hops R B c x j) ∧ q ^ j ≤ B.card ∧ (0 < j → q ^ j < B.card) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨{c}, by simp, Finset.singleton_subset_iff.mpr hc, ?_, by simp, by simp⟩
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact .root (by simp)
    | succ j ih =>
      obtain ⟨B, hB, hBU, hb, hqB, _⟩ := ih (by omega)
      let D := U.filter fun y => ∃ x ∈ B, R x y
      have hD : D ⊆ U := Finset.filter_subset _ _
      have hBD : B ⊆ D := fun x hx => Finset.mem_filter.mpr ⟨hBU hx, x, hx, hr x⟩
      have hbig : q * B.card < D.card := by
        by_contra! hsmall
        exact hn ⟨B, D, ⟨c, hB⟩, hBD, hD, hsmall,
          fun x hx y hy e => Finset.mem_filter.mpr ⟨hy, x, hx, e⟩,
          c, hB, fun x hx => ⟨j, by omega, hb x hx⟩⟩
      have hlt : q ^ (j + 1) < D.card := by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hqB hq.le).trans_lt hbig
      refine ⟨D, hBD hB, hD, ?_, hlt.le, fun _ => hlt⟩
      intro y hy
      obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hy).2
      exact .step (enlarge R hBD (hb x hx)) hy he
  obtain ⟨B, _, hBU, _, _, hb⟩ := aux k le_rfl
  exact (hb hk).not_ge ((Nat.cast_le.mpr (Finset.card_le_card hBU)).trans hsize)

private theorem phase (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q)
    (U : Finset V) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ S ⊆ U, (U.card : ℝ) ≤ q * S.card ∧ Layer R k S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨∅, by simp, by simp, ∅, by simp⟩
    obtain ⟨B, D, hB, hBD, hDU, hsmall, hboundary, hrad⟩ := grow R hr U hU k hk q hq hsize
    have hlt : U \ D ⊂ U := Finset.sdiff_ssubset hDU (hB.mono hBD)
    obtain ⟨S, hS, hcard, P, hcov, hgood, hsep⟩ := ih (U \ D) hlt
      ((Nat.cast_le.mpr (Finset.card_le_card hlt.1)).trans hsize)
    have dis : Disjoint B S := Finset.disjoint_left.mpr fun _ hb hh =>
      (Finset.mem_sdiff.mp (hS hh)).2 (hBD hb)
    have far : ∀ a ∈ B, ∀ b ∈ S, ¬ R a b := by
      intro a ha b hb he
      obtain ⟨hu, hd⟩ := Finset.mem_sdiff.mp (hS hb)
      exact hd (hboundary a ha b hu he)
    refine ⟨B ∪ S, Finset.union_subset (hBD.trans hDU) (hS.trans hlt.1), ?_, insert B P, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis, Nat.cast_add, mul_add]
      have heq := congrArg (fun t : ℕ => (t : ℝ)) (Finset.card_sdiff_add_card_eq_card hDU)
      push_cast at heq
      linarith
    · intro x hx
      rcases Finset.mem_union.mp hx with hb | ht
      · exact ⟨B, Set.mem_insert _ _, hb⟩
      obtain ⟨C, hc, hm⟩ := hcov x ht
      exact ⟨C, Set.mem_insert_of_mem _ hc, hm⟩
    · intro C hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact ⟨Finset.subset_union_left, hrad⟩
      exact ⟨(hgood C hc).1.trans Finset.subset_union_right, (hgood C hc).2⟩
    · intro A ha C hc x hx y hy e
      rcases Set.mem_insert_iff.mp ha with ha' | ha' <;>
        rcases Set.mem_insert_iff.mp hc with hc' | hc'
      · exact ha'.trans hc'.symm
      · exact (far x (ha' ▸ hx) y ((hgood _ hc').1 hy) e).elim
      · exact (far y (hc' ▸ hy) x ((hgood _ ha').1 hx) (hs x y e)).elim
      · exact hsep _ ha' _ hc' _ hx _ hy e

private theorem pow_gap (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a * (a ^ k - b ^ k) ≤ k * a ^ k * (a - b) := by
  have ha := hb.trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab k)
      (show 0 ≤ a * (a - b) from mul_nonneg ha (sub_nonneg.mpr hab))
    rw [Nat.cast_succ, pow_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih ha, h]

private theorem decrease (k n m : ℕ) (hk : 0 < k) (hn : 0 < n) (hm : m ≤ n)
    (h : (n : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / k)) * ((n : ℝ) - m)) :
    (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / k) + 1 ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / k) := by
  let a := (n : ℝ) ^ ((1 : ℝ) / k)
  let b := (m : ℝ) ^ ((1 : ℝ) / k)
  have ha : a ^ k = n := by
    unfold a
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  have hb : b ^ k = m := by
    unfold b
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  have hab : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) (by positivity)
  have gap := pow_gap a b (by unfold b; positivity) hab k
  rw [ha, hb] at gap
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  change (n : ℝ) * (k * b + 1) ≤ (n : ℝ) * (k * a)
  change (n : ℝ) ≤ a * (n - (m : ℝ)) at h
  linarith

private theorem layers (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (U : Finset V) :
    ∃ Z : ℕ, (Z : ℝ) ≤ k * (U.card : ℝ) ^ ((1 : ℝ) / k) ∧
      ∃ f : V → ℕ, (∀ x ∈ U, f x < Z) ∧ ∀ i < Z, Layer R k (U.filter fun x => f x = i) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨0, by rw [Nat.cast_zero]; positivity, fun _ => 0, by simp⟩
    have hn := Finset.card_pos.mpr hU
    let q := (U.card : ℝ) ^ ((1 : ℝ) / k)
    have hq : 0 < q := by unfold q; positivity
    have hsize : q ^ k = U.card := by
      unfold q
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
    obtain ⟨S, hS, hbig, hh⟩ := phase R hr hs k hk q hq U hsize.ge
    have hne : S.Nonempty := by
      by_contra! he
      rw [he, Finset.card_empty, Nat.cast_zero, mul_zero] at hbig
      exact (show (0 : ℝ) < U.card by positivity).not_ge hbig
    have hlt := Finset.sdiff_ssubset hS hne
    obtain ⟨Z, hZ, f, hf, hL⟩ := ih (U \ S) hlt
    refine ⟨Z + 1, ?_, fun x => if x ∈ S then 0 else f x + 1, ?_, ?_⟩
    · have hdiff : (U.card : ℝ) - (U \ S).card = S.card := by
        have heq := congrArg (fun t : ℕ => (t : ℝ)) (Finset.card_sdiff_add_card_eq_card hS)
        push_cast at heq
        linarith
      have hdec := decrease k U.card (U \ S).card hk hn (Finset.card_le_card hlt.1)
        (by rw [hdiff]; exact hbig)
      rw [Nat.cast_succ]
      exact (add_le_add hZ (le_refl 1)).trans hdec
    · intro x hx
      dsimp
      split
      · omega
      next hn => exact Nat.succ_lt_succ (hf x (Finset.mem_sdiff.mpr ⟨hx, hn⟩))
    · intro i hi
      cases i with
      | zero =>
        have he : U.filter (fun x => (if x ∈ S then 0 else f x + 1) = 0) = S := by
          ext x
          by_cases hx : x ∈ S
          · simp [hx, hS hx]
          · simp [hx]
        rw [he]
        exact hh
      | succ i =>
        have he : U.filter (fun x => (if x ∈ S then 0 else f x + 1) = i + 1) =
            (U \ S).filter (fun x => f x = i) := by
          ext x
          by_cases hx : x ∈ S <;> simp [hx]
        rw [he]
        exact hL i (by omega)

end Layers

section Routes
variable {V : Type} (G : WGraph V)

private def Route (U : Set V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) ∧ G.walkWeight p ≤ r

private theorem route_min [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.distIn U a b ≤ r) (hr : r ≠ ∞) : Route G U a b r := by
  classical
  let P := Finset.univ.filter fun p : G.graph.Path a b => ∀ x ∈ p.val.support, x ∈ U
  have mem : ∀ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) → p.toPath ∈ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hp x (p.support_toPath_subset_support hx)⟩
  have hn : P.Nonempty := by
    by_contra he
    have htop : ∞ ≤ G.distIn U a b := le_iInf fun p => le_iInf fun hp => (he ⟨_, mem p hp⟩).elim
    exact hr (top_unique (htop.trans h))
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => G.walkWeight p.val) hn
  refine ⟨p.val, (Finset.mem_filter.mp hp).2, le_trans ?_ h⟩
  refine le_iInf fun q => le_iInf fun hq => (hmin _ (mem q hq)).trans ?_
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (G.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem route_le {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : G.distIn U a b ≤ r := by
  obtain ⟨p, hp, hw⟩ := h
  exact iInf_le_of_le p (iInf_le_of_le hp hw)

private theorem route_add {U : Set V} {a b c : V} {r s : ℝ≥0∞}
    (h : Route G U a b r) (h' : Route G U b c s) : Route G U a c (r + s) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hw'⟩ := h'
  refine ⟨p.append q, fun x hx => (p.mem_support_append_iff q |>.mp hx).elim (hp x) (hq x), ?_⟩
  simpa only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
    using add_le_add hw hw'

private theorem route_rev {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : Route G U b a r := by
  obtain ⟨p, hp, hw⟩ := h
  refine ⟨p.reverse, ?_, ?_⟩
  · simpa using hp
  · simpa [WGraph.walkWeight] using hw

private theorem graph_self (x : V) : G.dist x x = 0 := by
  exact le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) bot_le

private theorem route_ball [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.dist a b ≤ r) (hr : r ≠ ∞) (hu : ∀ x, G.dist a x ≤ r → x ∈ U) :
    Route G U a b r := by
  classical
  have hall : G.distIn Set.univ a b ≤ r := by simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hw⟩ := route_min G hall hr
  refine ⟨p, ?_, hw⟩
  intro x hx
  apply hu
  refine iInf_le_of_le (p.takeUntil x hx) (le_trans ?_ hw)
  have he := congrArg G.walkWeight (p.take_spec hx)
  simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
  exact (le_add_right le_rfl).trans_eq he

end Routes

private theorem complete_parts {V : Type} [DecidableEq V] [Fintype V] (P : Set (Finset V))
    (hne : ∀ B ∈ P, B.Nonempty)
    (huniq : ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, x ∈ B → A = B) :
    ∃ Q : Finpartition (Finset.univ : Finset V), (∀ B ∈ P, B ∈ Q.parts) ∧
      ∀ B ∈ Q.parts, B ∈ P ∨ ∃ x, B = {x} := by
  classical
  let Q := Finset.univ.filter fun B : Finset V => B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A
  have mem : ∀ B, B ∈ Q ↔ B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A := by simp [Q]
  have hn : ∅ ∉ Q := by
    intro h
    rcases (mem _).mp h with he | ⟨x, he, _⟩
    · exact (hne _ he).ne_empty rfl
    · simp at he
  have hex : ∀ x ∈ (Finset.univ : Finset V), ∃! B, B ∈ Q ∧ x ∈ B := by
    intro x _
    by_cases h : ∃ A ∈ P, x ∈ A
    · obtain ⟨A, ha, hx⟩ := h
      refine ⟨A, ⟨(mem _).mpr (Or.inl ha), hx⟩, ?_⟩
      rintro B ⟨hb, hx'⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, hy⟩
      · exact huniq B hb' A ha _ hx' hx
      obtain rfl := Finset.mem_singleton.mp hx'
      exact (hy A ha hx).elim
    · push Not at h
      refine ⟨{x}, ⟨(mem _).mpr (Or.inr ⟨x, rfl, h⟩), by simp⟩, ?_⟩
      rintro B ⟨hb, hx⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, _⟩
      · exact (h B hb' hx).elim
      rw [Finset.mem_singleton.mp hx]
  refine ⟨Finpartition.ofExistsUnique Q (fun _ _ => Finset.subset_univ _) hex hn,
    fun B hb => (mem B).mpr (Or.inl hb), ?_⟩
  intro B hb
  exact ((mem B).mp hb).imp_right fun ⟨x, he, _⟩ => ⟨x, he⟩

private theorem singleton_radius {V : Type} (G : WGraph V) (x : V) (r : ℝ) :
    RadiusLE G true {x} r := by
  refine ⟨x, by simp, ?_⟩
  intro y hy
  obtain rfl := Finset.mem_singleton.mp hy
  exact route_le G ⟨SimpleGraph.Walk.nil, by simp, by simp [WGraph.walkWeight]⟩

section Expansion
variable {V : Type} [Fintype V] (G : WGraph V) (Δ : ℝ)

private def Touch (x y : V) : Prop :=
  ∃ z, G.dist x z ≤ ENNReal.ofReal Δ ∧ G.dist y z ≤ ENNReal.ofReal Δ

private noncomputable def expandBlock (B : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => ∃ x ∈ B, G.dist x z ≤ ENNReal.ofReal Δ)

private theorem mem_expand (B : Finset V) (z : V) : z ∈ expandBlock G Δ B ↔
    ∃ x ∈ B, G.dist x z ≤ ENNReal.ofReal Δ := by
  classical
  simp [expandBlock]

private theorem block_subset (B : Finset V) : B ⊆ expandBlock G Δ B := by
  intro x hx
  exact (mem_expand G Δ B x).mpr ⟨x, hx, by simp [graph_self]⟩

private theorem block_route {B : Finset V} {x z : V} (hx : x ∈ B) (hz : G.dist x z ≤ ENNReal.ofReal Δ) :
    Route G (↑(expandBlock G Δ B)) x z (ENNReal.ofReal Δ) :=
  route_ball G hz ENNReal.ofReal_ne_top fun y hy => (mem_expand G Δ B y).mpr ⟨x, hx, hy⟩

private theorem block_hops (hΔ : 0 < Δ) {B : Finset V} {c x : V} {i : ℕ}
    (h : Hops (Touch G Δ) B c x i) :
    x ∈ B ∧ Route G (↑(expandBlock G Δ B)) c x (ENNReal.ofReal (2 * i * Δ)) := by
  induction h with
  | root hc =>
    refine ⟨hc, SimpleGraph.Walk.nil, ?_, by simp [WGraph.walkWeight]⟩
    simpa using block_subset G Δ B hc
  | @step a b i _ hb e ih =>
    obtain ⟨z, ha, hbz⟩ := e
    have hab := route_add G (block_route G Δ ih.1 ha) (route_rev G (block_route G Δ hb hbz))
    refine ⟨hb, ?_⟩
    rw [Nat.cast_succ, show 2 * ((i : ℝ) + 1) * Δ = 2 * i * Δ + (Δ + Δ) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hΔ.le hΔ.le]
    exact route_add G ih.2 hab

private theorem block_radius (hΔ : 0 < Δ) {B : Finset V} {k : ℕ}
    (h : ∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops (Touch G Δ) B c x i) :
    RadiusLE G true (expandBlock G Δ B) ((2 * k - 1) * Δ) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, block_subset G Δ B hc, ?_⟩
  intro z hz
  obtain ⟨x, hx, hxz⟩ := (mem_expand G Δ B z).mp hz
  obtain ⟨i, hi, hh⟩ := h x hx
  refine (route_le G (route_add G (block_hops G Δ hΔ hh).2 (block_route G Δ hx hxz))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) hΔ.le]
  apply ENNReal.ofReal_le_ofReal
  have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  nlinarith

private theorem lift_layer [DecidableEq V] (hΔ : 0 < Δ) {S : Finset V} {k : ℕ}
    (h : Layer (Touch G Δ) k S) :
    ∃ Q : Finpartition (Finset.univ : Finset V),
      (∀ C ∈ Q.parts, RadiusLE G true C ((2 * k - 1) * Δ)) ∧
      ∀ x ∈ S, ∃ C ∈ Q.parts, ∀ z, G.dist x z ≤ ENNReal.ofReal Δ → z ∈ C := by
  obtain ⟨P, hcov, hgood, hsep⟩ := h
  obtain ⟨Q, hQ, hparts⟩ := complete_parts (expandBlock G Δ '' P) (by
    rintro _ ⟨B, hb, rfl⟩
    obtain ⟨c, hc, _⟩ := (hgood B hb).2
    exact ⟨c, block_subset G Δ _ hc⟩) (by
    rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩ z hza hzb
    obtain ⟨x, hx, hxz⟩ := (mem_expand G Δ _ _).mp hza
    obtain ⟨y, hy, hyz⟩ := (mem_expand G Δ _ _).mp hzb
    rw [hsep A ha B hb x hx y hy ⟨z, hxz, hyz⟩])
  refine ⟨Q, ?_, ?_⟩
  · intro C hc
    rcases hparts C hc with ⟨B, hb, rfl⟩ | ⟨x, rfl⟩
    · exact block_radius G Δ hΔ (hgood B hb).2
    · exact singleton_radius G _ _
  · intro x hx
    obtain ⟨B, hb, hm⟩ := hcov x hx
    exact ⟨expandBlock G Δ B, hQ _ ⟨B, hb, rfl⟩,
      fun z hz => (mem_expand G Δ B z).mpr ⟨x, hm, hz⟩⟩

end Expansion

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : WGraph V) (Δ : ℝ) (k : ℕ), 0 < Δ → 1 ≤ k →
        ∃ s : ℕ, (s : ℝ) ≤ C * k * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) ∧
          ∃ Pi : Fin s → Finpartition (Finset.univ : Finset V),
            IsNeighborhoodCover G true Δ (2 * k - 1) Pi := by
  refine ⟨1, one_pos, ?_⟩
  intro V _ _ G Δ k hΔ hk
  have hr : ∀ x, Touch G Δ x x := fun x => ⟨x, by simp [graph_self], by simp [graph_self]⟩
  have hs : ∀ x y, Touch G Δ x y → Touch G Δ y x := fun _ _ ⟨z, h, h'⟩ => ⟨z, h', h⟩
  obtain ⟨s, hbound, f, hf, hL⟩ := layers _ hr hs k hk Finset.univ
  choose Q hrad hcov using fun i : Fin s => lift_layer G Δ hΔ (hL _ i.isLt)
  refine ⟨s, by simpa using hbound, Q, hrad, ?_⟩
  intro x
  exact ⟨⟨f x, hf x (Finset.mem_univ _)⟩, hcov _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
