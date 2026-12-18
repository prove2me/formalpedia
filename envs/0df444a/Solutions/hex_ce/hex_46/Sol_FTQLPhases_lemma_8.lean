-- Prove2me | solution 1 for FTQLPhases.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:32:53.397699+00:00
-- url     : https://prove2.me/submissions/726d3f9e-f2fc-491b-a5b8-44e1bd04ddbf

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice

open Finset FTQLPhases

namespace L8P

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)

/-! ## Reachability inside a set, components -/

/-- `w` is reachable from `v` by a walk inside `S`. -/
def RIn (S : Finset W) (v w : W) : Prop := ∃ p : G.Walk v w, ∀ x ∈ p.support, x ∈ S

theorem rIn_refl {S : Finset W} {v : W} (hv : v ∈ S) : RIn G S v v :=
  ⟨SimpleGraph.Walk.nil, fun x hx => by simp at hx; exact hx ▸ hv⟩

theorem rIn_symm {S : Finset W} {v w : W} (h : RIn G S v w) : RIn G S w v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun x hx => hp x (by simpa using hx)⟩

theorem rIn_trans {S : Finset W} {u v w : W} (h1 : RIn G S u v) (h2 : RIn G S v w) :
    RIn G S u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, fun x hx => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hx
  rcases hx with hx | hx
  · exact hp x hx
  · exact hq x hx

theorem rIn_mem_right {S : Finset W} {v w : W} (h : RIn G S v w) : w ∈ S :=
  h.elim fun p hp => hp w p.end_mem_support

theorem rIn_of_mem_support {S : Finset W} {v w : W} (p : G.Walk v w) (hp : ∀ x ∈ p.support, x ∈ S)
    {x : W} (hx : x ∈ p.support) : RIn G S v x :=
  ⟨p.takeUntil x hx, fun y hy => hp y (p.support_takeUntil_subset hx hy)⟩

/-- The component of `v` in `S`. -/
noncomputable def comp (S : Finset W) (v : W) : Finset W := by
  classical exact univ.filter (fun w => RIn G S v w)

theorem mem_comp {S : Finset W} {v w : W} : w ∈ comp G S v ↔ RIn G S v w := by
  classical
  unfold comp
  simp

theorem comp_subset {S : Finset W} (v : W) : comp G S v ⊆ S := fun _ hw =>
  rIn_mem_right G ((mem_comp G).1 hw)

theorem self_mem_comp {S : Finset W} {v : W} (hv : v ∈ S) : v ∈ comp G S v :=
  (mem_comp G).2 (rIn_refl G hv)

theorem comp_eq_of_mem {S : Finset W} {v w : W} (hw : w ∈ comp G S v) : comp G S w = comp G S v := by
  ext u
  simp only [mem_comp]
  have hvw := (mem_comp G).1 hw
  exact ⟨fun h => rIn_trans G hvw h, fun h => rIn_trans G (rIn_symm G hvw) h⟩

theorem comp_connected {S : Finset W} {v : W} (hv : v ∈ S) : IsConnSet G (comp G S v) := by
  unfold IsConnSet
  refine SimpleGraph.induce_connected_of_patches v (by simpa using self_mem_comp G hv) ?_
  intro w hw
  have hw' : RIn G S v w := (mem_comp G).1 (by simpa using hw)
  obtain ⟨p, hp⟩ := hw'
  refine ⟨{x | x ∈ p.support}, ?_, p.start_mem_support, p.end_mem_support, ?_⟩
  · intro x hx
    have : x ∈ comp G S v := (mem_comp G).2 (rIn_of_mem_support G p hp hx)
    simpa using this
  · exact (p.connected_induce_support).preconnected _ _

theorem comp_max {S : Finset W} {v : W} (hv : v ∈ S) : IsMaxConnComp G S (comp G S v) := by
  refine ⟨comp_subset G v, comp_connected G hv, fun C' hsub hC'S hC' => ?_⟩
  apply Finset.Subset.antisymm _ hsub
  intro u hu
  have hvC' : v ∈ C' := hsub (self_mem_comp G hv)
  obtain ⟨q⟩ := hC'.preconnected ⟨v, by simpa using hvC'⟩ ⟨u, by simpa using hu⟩
  refine (mem_comp G).2 ⟨q.map (SimpleGraph.Embedding.induce (C' : Set W)).toHom, fun x hx => ?_⟩
  have hx' : x ∈ q.support.map (SimpleGraph.Embedding.induce (G := G) (C' : Set W)).toHom := by
    rw [← SimpleGraph.Walk.support_map]; exact hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx'
  exact hC'S (by simpa using y.2)

/-! ## Connected covers -/

/-- `W0` is generated from `B` by adjacency inside `W0`: every component of `W0` meets `B`. -/
def IsCov (B W0 : Finset W) : Prop :=
  B ⊆ W0 ∧ ∀ T : Finset W, B ⊆ T → (∀ x ∈ T, ∀ y ∈ W0, G.Adj x y → y ∈ T) → W0 ⊆ T

theorem walk_closed {T X : Finset W} (hT : ∀ x ∈ T, ∀ y ∈ X, G.Adj x y → y ∈ T) :
    ∀ {u w : W} (p : G.Walk u w), (∀ x ∈ p.support, x ∈ X) → u ∈ T → w ∈ T
  | _, _, .nil, _, hu => hu
  | _, _, .cons h p, hp, hu =>
    walk_closed hT p (fun x hx => hp x (by simp [hx]))
      (hT _ hu _ (hp _ (by simp)) h)

theorem isCov_biUnion {S B : Finset W} (hB : B ⊆ S) : IsCov G B (B.biUnion (comp G S)) := by
  refine ⟨fun b hb => mem_biUnion.2 ⟨b, hb, self_mem_comp G (hB hb)⟩, fun T hBT hT => ?_⟩
  intro u hu
  obtain ⟨b, hb, hub⟩ := mem_biUnion.1 hu
  obtain ⟨p, hp⟩ := (mem_comp G).1 hub
  exact walk_closed G hT p
    (fun x hx => mem_biUnion.2 ⟨b, hb, (mem_comp G).2 (rIn_of_mem_support G p hp hx)⟩) (hBT hb)

theorem isCov_isolated {B W0 : Finset W} (h : IsCov G B W0) {x : W} (hx : x ∈ W0)
    (hiso : ∀ y ∈ W0, ¬ G.Adj x y) : x ∈ B := by
  by_contra hxB
  have := h.2 (W0.erase x) (fun b hb => mem_erase.2 ⟨fun h' => hxB (h' ▸ hb), h.1 hb⟩)
    (fun u hu y hy huy => mem_erase.2 ⟨fun hyx => hiso u (mem_of_mem_erase hu)
      (hyx ▸ huy.symm), hy⟩) hx
  simp at this

theorem card_biUnion_comp_ge {S B A : Finset W} (hB : B ⊆ S) (k : ℝ)
    (hmax : ∀ C, IsMaxConnComp G S C → k * (C.card : ℝ) ≤ ((A ∩ C).card : ℝ)) :
    k * ((B.biUnion (comp G S)).card : ℝ) ≤ ((A ∩ B.biUnion (comp G S)).card : ℝ) := by
  set 𝒞 : Finset (Finset W) := B.image (comp G S) with h𝒞
  have hW : B.biUnion (comp G S) = 𝒞.biUnion id := by
    ext u; simp [h𝒞, mem_biUnion]
  have hdisj : (𝒞 : Set (Finset W)).PairwiseDisjoint id := by
    intro C₁ h₁ C₂ h₂ hne
    simp only [h𝒞, coe_image, Set.mem_image, mem_coe] at h₁ h₂
    obtain ⟨b₁, -, rfl⟩ := h₁
    obtain ⟨b₂, -, rfl⟩ := h₂
    rw [Function.onFun, disjoint_left]
    intro x hx1 hx2
    exact hne ((comp_eq_of_mem G hx1).symm.trans (comp_eq_of_mem G hx2))
  have hdisj' : (𝒞 : Set (Finset W)).PairwiseDisjoint (fun C => A ∩ C) := by
    intro C₁ h₁ C₂ h₂ hne
    exact Disjoint.mono inter_subset_right inter_subset_right (hdisj h₁ h₂ hne)
  have hA : A ∩ 𝒞.biUnion id = 𝒞.biUnion (fun C => A ∩ C) := by
    rw [Finset.inter_biUnion]; rfl
  rw [hW, card_biUnion hdisj, hA, card_biUnion hdisj']
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun C hC => ?_
  simp only [h𝒞, mem_image] at hC
  obtain ⟨b, hb, rfl⟩ := hC
  exact hmax _ (comp_max G (hB hb))


/-! ## Galvin–Kahn bound for covers -/

/-- Outer vertex boundary. -/
noncomputable def bd (S : Finset W) : Finset W := by
  classical exact univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, G.Adj x y)

theorem mem_bd {S : Finset W} {y : W} : y ∈ bd G S ↔ y ∉ S ∧ ∃ x ∈ S, G.Adj x y := by
  classical
  unfold bd
  simp

/-- Neighbours of `x`. -/
noncomputable def nb (x : W) : Finset W := by
  classical exact univ.filter (fun w => G.Adj x w)

theorem mem_nb {x w : W} : w ∈ nb G x ↔ G.Adj x w := by
  classical
  unfold nb
  simp

theorem card_nb (x : W) : (nb G x).card = nbrCount G x := rfl

theorem gk_cov (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : Finset W) (F : Finset (Finset W))
    (hF : ∀ W0 ∈ F, IsCov G B W0) :
    ∑ W0 ∈ F, p ^ (W0.card - B.card) * (1 - p) ^ (bd G W0).card ≤ 1 := by
  set X : Finset W := univ \ B with hX
  set N := X.card with hN
  let w : Finset W → ℝ := fun A => p ^ A.card * (1 - p) ^ (N - A.card)
  let U : Finset W → Finset W := fun W0 => X \ (W0 ∪ bd G W0)
  let fam : Finset W → Finset (Finset W) := fun W0 => (U W0).powerset.image ((W0 \ B) ∪ ·)
  have hq0 : 0 ≤ 1 - p := by linarith
  have hw0 : ∀ A, 0 ≤ w A := fun A => by positivity
  have hdisjbd : ∀ W0, Disjoint W0 (bd G W0) := fun W0 => by
    rw [disjoint_left]; intro a ha hb; exact ((mem_bd G).1 hb).1 ha
  have hfam : ∀ W0, IsCov G B W0 →
      ∑ A ∈ fam W0, w A = p ^ (W0.card - B.card) * (1 - p) ^ (bd G W0).card := by
    intro W0 hW0
    have hBW : B ⊆ W0 := hW0.1
    have hsdcard : (W0 \ B).card = W0.card - B.card := card_sdiff_of_subset hBW
    have hdj1 : Disjoint (W0 \ B) (bd G W0) :=
      Disjoint.mono_left sdiff_subset (hdisjbd W0)
    have hbdX : bd G W0 ⊆ X := by
      intro y hy
      rw [hX, mem_sdiff]
      exact ⟨mem_univ _, fun hyB => ((mem_bd G).1 hy).1 (hBW hyB)⟩
    have hW0X : W0 \ B ⊆ X := by
      intro y hy; rw [hX, mem_sdiff]; exact ⟨mem_univ _, (mem_sdiff.1 hy).2⟩
    have hpart : (W0 \ B).card + (bd G W0).card + (U W0).card = N := by
      have h1 : (W0 \ B) ∪ bd G W0 ⊆ X := union_subset hW0X hbdX
      have h2 := card_sdiff_add_card_eq_card h1
      have h3 : X \ ((W0 \ B) ∪ bd G W0) = U W0 := by
        ext y
        simp only [U, mem_sdiff, mem_union, hX, mem_univ, true_and]
        constructor
        · rintro ⟨hyB, hy⟩; exact ⟨hyB, fun h => hy (h.elim (fun h' => Or.inl ⟨h', hyB⟩) Or.inr)⟩
        · rintro ⟨hyB, hy⟩; exact ⟨hyB, fun h => hy (h.elim (fun h' => Or.inl h'.1) Or.inr)⟩
      rw [h3, card_union_of_disjoint hdj1] at h2
      omega
    rw [sum_image]
    · have hterm : ∀ B' ∈ (U W0).powerset, w ((W0 \ B) ∪ B') =
          p ^ (W0.card - B.card) * (1 - p) ^ (bd G W0).card *
            (p ^ B'.card * (1 - p) ^ ((U W0).card - B'.card)) := by
        intro B' hB'
        rw [mem_powerset] at hB'
        have hdj : Disjoint (W0 \ B) B' := by
          rw [disjoint_left]; intro a ha hb
          have := hB' hb
          simp only [U, mem_sdiff, mem_union, not_or] at this
          exact this.2.1 (mem_sdiff.1 ha).1
        have hBc := card_le_card hB'
        simp only [w]
        rw [card_union_of_disjoint hdj, hsdcard.symm,
          show N - ((W0 \ B).card + B'.card) = (bd G W0).card + ((U W0).card - B'.card) by omega,
          pow_add, pow_add]
        ring
      rw [sum_congr rfl hterm, ← mul_sum, sum_pow_mul_eq_add_pow]
      simp
    · intro B₁ hB₁ B₂ hB₂ h
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hB₁ hB₂
      have hdj : ∀ C ⊆ U W0, Disjoint (W0 \ B) C := fun C hC => by
        rw [disjoint_left]; intro a ha hb
        have := hC hb
        simp only [U, mem_sdiff, mem_union, not_or] at this
        exact this.2.1 (mem_sdiff.1 ha).1
      have h' : (W0 \ B) ∪ B₁ = (W0 \ B) ∪ B₂ := h
      ext a
      constructor
      · intro ha
        have : a ∈ (W0 \ B) ∪ B₂ := h' ▸ mem_union_right _ ha
        rcases mem_union.1 this with h1 | h1
        · exact absurd h1 (disjoint_right.1 (hdj B₁ hB₁) ha)
        · exact h1
      · intro ha
        have : a ∈ (W0 \ B) ∪ B₁ := h' ▸ mem_union_right _ ha
        rcases mem_union.1 this with h1 | h1
        · exact absurd h1 (disjoint_right.1 (hdj B₂ hB₂) ha)
        · exact h1
  -- membership in `fam W0` gives closure of `W0` inside `A ∪ B`
  have hmem : ∀ W0 A, IsCov G B W0 → A ∈ fam W0 →
      W0 ⊆ A ∪ B ∧ A ⊆ X ∧ ∀ x ∈ W0, ∀ y ∈ A ∪ B, G.Adj x y → y ∈ W0 := by
    intro W0 A hW0 hA
    simp only [fam, mem_image, mem_powerset] at hA
    obtain ⟨B', hB', rfl⟩ := hA
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun x hx y hy hxy => ?_⟩
    · by_cases hyB : y ∈ B
      · exact mem_union_right _ hyB
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hy, hyB⟩))
    · rcases mem_union.1 hy with h1 | h1
      · rw [hX, mem_sdiff]; exact ⟨mem_univ _, (mem_sdiff.1 h1).2⟩
      · have := hB' h1; simp only [U, mem_sdiff] at this; exact this.1
    · by_contra hyW
      have hybd : y ∈ bd G W0 := (mem_bd G).2 ⟨hyW, x, hx, hxy⟩
      rcases mem_union.1 hy with h1 | h1
      · rcases mem_union.1 h1 with h2 | h2
        · exact hyW (mem_sdiff.1 h2).1
        · have := hB' h2
          simp only [U, mem_sdiff, mem_union, not_or] at this
          exact this.2.2 hybd
      · exact hyW (hW0.1 h1)
  have hpd : (F : Set (Finset W)).PairwiseDisjoint fam := by
    intro W0 hW0 W0' hW0' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro A hA hA'
    have hc := hF W0 hW0
    have hc' := hF W0' hW0'
    obtain ⟨h1, -, h2⟩ := hmem W0 A hc hA
    obtain ⟨h1', -, h2'⟩ := hmem W0' A hc' hA'
    refine hne (Subset.antisymm ?_ ?_)
    · exact hc.2 W0' hc'.1 (fun x hx y hy hxy => h2' x hx y (h1 hy) hxy)
    · exact hc'.2 W0 hc.1 (fun x hx y hy hxy => h2 x hx y (h1' hy) hxy)
  calc ∑ W0 ∈ F, p ^ (W0.card - B.card) * (1 - p) ^ (bd G W0).card
      = ∑ W0 ∈ F, ∑ A ∈ fam W0, w A := sum_congr rfl fun W0 hW0 => (hfam W0 (hF W0 hW0)).symm
    _ = ∑ A ∈ F.biUnion fam, w A := (sum_biUnion hpd).symm
    _ ≤ ∑ A ∈ X.powerset, w A := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun A _ _ => hw0 A)
        intro A hA
        obtain ⟨W0, hW0, hA⟩ := mem_biUnion.1 hA
        exact mem_powerset.2 (hmem W0 A (hF W0 hW0) hA).2.1
    _ = 1 := by
        simp only [w, hN]
        rw [sum_pow_mul_eq_add_pow]; simp

theorem card_bd_cov (Δ : ℕ) (hdeg : ∀ v, nbrCount G v ≤ Δ) {B W0 : Finset W}
    (h : IsCov G B W0) : (bd G W0).card ≤ (Δ - 1) * W0.card + B.card := by
  have hsub : bd G W0 ⊆ W0.biUnion (fun x => nb G x \ W0) := by
    intro y hy
    obtain ⟨hyW, x, hx, hxy⟩ := (mem_bd G).1 hy
    exact mem_biUnion.2 ⟨x, hx, mem_sdiff.2 ⟨(mem_nb G).2 hxy, hyW⟩⟩
  have hx : ∀ x ∈ W0, (nb G x \ W0).card ≤ (Δ - 1) + (if x ∈ B then 1 else 0) := by
    intro x hx
    have hcard := card_sdiff_add_card_inter (nb G x) W0
    have hdx : (nb G x).card ≤ Δ := (card_nb G x).symm ▸ hdeg x
    by_cases hn : ∃ y ∈ W0, G.Adj x y
    · obtain ⟨y, hy, hxy⟩ := hn
      have h1 : 1 ≤ (nb G x ∩ W0).card := card_pos.2 ⟨y, mem_inter.2 ⟨(mem_nb G).2 hxy, hy⟩⟩
      split_ifs <;> omega
    · push_neg at hn
      have hxB : x ∈ B := isCov_isolated G h hx hn
      rw [if_pos hxB]
      have : (nb G x \ W0).card ≤ (nb G x).card := card_le_card sdiff_subset
      omega
  calc (bd G W0).card ≤ (W0.biUnion (fun x => nb G x \ W0)).card := card_le_card hsub
    _ ≤ ∑ x ∈ W0, (nb G x \ W0).card := card_biUnion_le
    _ ≤ ∑ x ∈ W0, ((Δ - 1) + (if x ∈ B then 1 else 0)) := sum_le_sum hx
    _ = (Δ - 1) * W0.card + (W0.filter (· ∈ B)).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole]
        simp
    _ ≤ (Δ - 1) * W0.card + B.card := by
        have : (W0.filter (· ∈ B)).card ≤ B.card :=
          card_le_card (fun y hy => (mem_filter.1 hy).2)
        omega


/-! ## The weighted sum over covers -/

theorem one_le_e_mul_pow (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    1 ≤ Real.exp 1 * ((Δ : ℝ) / (Δ + 1)) ^ Δ := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1 : (1 + 1 / (Δ : ℝ)) ^ Δ ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 / (Δ : ℝ))
    calc (1 + 1 / (Δ : ℝ)) ^ Δ ≤ (Real.exp (1 / Δ)) ^ Δ :=
          pow_le_pow_left₀ (by positivity) (by linarith) Δ
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : ((Δ : ℝ) / (Δ + 1)) ^ Δ * (1 + 1 / (Δ : ℝ)) ^ Δ = 1 := by
    rw [← mul_pow, show (Δ : ℝ) / (Δ + 1) * (1 + 1 / Δ) = 1 by field_simp]
    simp
  have hpos : 0 < ((Δ : ℝ) / (Δ + 1)) ^ Δ := by positivity
  nlinarith

theorem cov_sum_bound (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ v, nbrCount G v ≤ Δ) (B : Finset W)
    (F : Finset (Finset W)) (hF : ∀ W0 ∈ F, IsCov G B W0) (y : ℝ) (hy0 : 0 ≤ y)
    (hy : Real.exp 1 * Δ * y ≤ 1) :
    ∑ W0 ∈ F, y ^ W0.card ≤ (Real.exp 1 * y) ^ B.card := by
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  set p : ℝ := 1 / ((Δ : ℝ) + 1) with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hpdef, div_le_one (by linarith)]; linarith
  have h1p : 1 - p = (Δ : ℝ) / (Δ + 1) := by rw [hpdef]; field_simp; ring
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hgk := gk_cov G p hp0 hp1 B F hF
  have hE : 1 ≤ Real.exp 1 * (1 - p) ^ Δ := by rw [h1p]; exact one_le_e_mul_pow Δ hΔ
  obtain ⟨m, rfl⟩ : ∃ m, Δ = m + 1 := ⟨Δ - 1, by omega⟩
  set q : ℝ := p * (1 - p) ^ m with hqdef
  have hq : (m + 1 : ℕ) * q = (1 - p) ^ (m + 1) := by
    rw [hqdef, h1p, hpdef, pow_succ]; push_cast; field_simp
  have hyq : y ≤ q := by
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have : Real.exp 1 * ((m + 1 : ℕ) : ℝ) * y ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) * q := by
      calc Real.exp 1 * ((m + 1 : ℕ) : ℝ) * y ≤ 1 := hy
        _ ≤ Real.exp 1 * (1 - p) ^ (m + 1) := hE
        _ = Real.exp 1 * ((m + 1 : ℕ) * q) := by rw [hq]
        _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * q := by ring
    have hpos : 0 < Real.exp 1 * ((m + 1 : ℕ) : ℝ) := by positivity
    exact le_of_mul_le_mul_left this hpos
  have hterm : ∀ W0 ∈ F, y ^ W0.card ≤
      (Real.exp 1 * y) ^ B.card * (p ^ (W0.card - B.card) * (1 - p) ^ (bd G W0).card) := by
    intro W0 hW0
    have hcov := hF W0 hW0
    have hbd := card_bd_cov G (m + 1) hdeg hcov
    simp only [Nat.add_sub_cancel] at hbd
    have hsb : B.card ≤ W0.card := card_le_card hcov.1
    obtain ⟨t, ht⟩ : ∃ t, W0.card = B.card + t := ⟨W0.card - B.card, by omega⟩
    rw [ht, Nat.add_sub_cancel_left]
    have hexp : m * (B.card + t) + B.card = m * t + (m + 1) * B.card := by ring
    have h1 : (1 - p) ^ (m * t + (m + 1) * B.card) ≤ (1 - p) ^ (bd G W0).card := by
      apply pow_le_pow_of_le_one hq0 hq1
      rw [← hexp, ← ht]; exact hbd
    have h2 : y ^ t ≤ q ^ t := pow_le_pow_left₀ hy0 hyq t
    have h3 : 1 ≤ (Real.exp 1 * (1 - p) ^ (m + 1)) ^ B.card := one_le_pow₀ hE
    calc y ^ (B.card + t) = y ^ B.card * y ^ t := pow_add _ _ _
      _ ≤ y ^ B.card * (Real.exp 1 * (1 - p) ^ (m + 1)) ^ B.card * q ^ t := by
          have hyb : 0 ≤ y ^ B.card := pow_nonneg hy0 _
          have hqt : 0 ≤ q ^ t := pow_nonneg (by positivity) t
          calc y ^ B.card * y ^ t ≤ y ^ B.card * q ^ t := mul_le_mul_of_nonneg_left h2 hyb
            _ = y ^ B.card * 1 * q ^ t := by ring
            _ ≤ y ^ B.card * (Real.exp 1 * (1 - p) ^ (m + 1)) ^ B.card * q ^ t := by gcongr
      _ = (Real.exp 1 * y) ^ B.card * (p ^ t * (1 - p) ^ (m * t + (m + 1) * B.card)) := by
          rw [hqdef]; generalize (1 - p) = s; ring
      _ ≤ (Real.exp 1 * y) ^ B.card * (p ^ t * (1 - p) ^ (bd G W0).card) := by
          have : 0 ≤ (Real.exp 1 * y) ^ B.card := by positivity
          have : 0 ≤ p ^ t := by positivity
          gcongr
  calc ∑ W0 ∈ F, y ^ W0.card
      ≤ ∑ W0 ∈ F, (Real.exp 1 * y) ^ B.card * (p ^ (W0.card - B.card) * (1 - p) ^ (bd G W0).card) :=
        sum_le_sum hterm
    _ = (Real.exp 1 * y) ^ B.card *
          ∑ W0 ∈ F, p ^ (W0.card - B.card) * (1 - p) ^ (bd G W0).card := by rw [mul_sum]
    _ ≤ (Real.exp 1 * y) ^ B.card * 1 := mul_le_mul_of_nonneg_left hgk (by positivity)
    _ = _ := mul_one _


/-! ## Bookkeeping identities -/

theorem conj1 {d : ℕ} [NeZero d] (V₁ : Finset W) (pr₁ : (W → ZMod d) → ℝ) (A : Finset W) :
    (∑ a ∈ univ.filter (fun a : W → ZMod d => univ.filter (fun v => a v ≠ 0) ⊆ V₁),
        if A ⊆ univ.filter (fun v => a v ≠ 0) then pr₁ a else 0) =
      ∑ A' ∈ V₁.powerset.filter (fun A' => A ⊆ A'),
        ∑ a ∈ univ.filter (fun a : W → ZMod d => univ.filter (fun v => a v ≠ 0) = A'), pr₁ a := by
  have hR : ∀ A' : Finset W,
      (∑ a ∈ univ.filter (fun a : W → ZMod d => univ.filter (fun v => a v ≠ 0) = A'), pr₁ a)
        = ∑ a, if univ.filter (fun v => a v ≠ 0) = A' then pr₁ a else 0 :=
    fun A' => sum_filter _ _
  rw [sum_congr rfl (fun A' _ => hR A'), sum_comm, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_powerset]
  by_cases h1 : univ.filter (fun v => a v ≠ 0) ⊆ V₁ <;>
    by_cases h2 : A ⊆ univ.filter (fun v => a v ≠ 0) <;> simp [h1, h2]

theorem conj2 {d : ℕ} [NeZero d] (V₁ V₂ : Finset W) (f : (W → ZMod d) → (W → ZMod d))
    (pr₁ : (W → ZMod d) → ℝ) (B : Finset W) (hB : B ⊆ V₂) :
    (∑ B' ∈ V₂.powerset.filter (fun B' => B ⊆ B'),
      ∑ a ∈ univ.filter (fun a : W → ZMod d => univ.filter (fun v => a v ≠ 0) ⊆ V₁),
        if univ.filter (fun v => f a v ≠ 0) ∩ V₂ = B' then pr₁ a else 0) =
      ∑ a ∈ univ.filter (fun a : W → ZMod d => univ.filter (fun v => a v ≠ 0) ⊆ V₁),
        if B ⊆ univ.filter (fun v => f a v ≠ 0) then pr₁ a else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_powerset, inter_subset_right, true_and]
  have : B ⊆ univ.filter (fun v => f a v ≠ 0) ∩ V₂ ↔ B ⊆ univ.filter (fun v => f a v ≠ 0) :=
    ⟨fun h => h.trans inter_subset_left, fun h => subset_inter h hB⟩
  simp only [this]

end L8P

open L8P in
theorem solution {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (z : ℕ) (hz : 1 ≤ z)
    (hdeg : ∀ v, nbrCount G v ≤ z) {d : ℕ} [NeZero d] (k : ℝ) (hk : 0 < k) (V₁ V₂ : Finset W)
    (f : (W → ZMod d) → (W → ZMod d))
    (hf : ∀ a : W → ZMod d, Finset.univ.filter (fun v => a v ≠ 0) ⊆ V₁ →
      ∀ C : Finset W, IsMaxConnComp G (Finset.univ.filter (fun v => f a v ≠ 0)) C →
        k * (C.card : ℝ) ≤ ((Finset.univ.filter (fun v => a v ≠ 0)) ∩ C).card)
    (τ : ℝ) (hτ : 0 < τ) (hτ₀ : τ < (2 * Real.exp 1 * z) ^ (-1 / k))
    (pr₁ : (W → ZMod d) → ℝ)
    (hpr : ∀ a, Finset.univ.filter (fun v => a v ≠ 0) ⊆ V₁ → 0 ≤ pr₁ a)
    (hsum : (∑ a ∈ Finset.univ.filter (fun a : W → ZMod d =>
      Finset.univ.filter (fun v => a v ≠ 0) ⊆ V₁), pr₁ a) = 1)
    (hbdd : ∀ A : Finset W,
      (∑ A' ∈ V₁.powerset.filter (fun A' => A ⊆ A'),
        ∑ a ∈ Finset.univ.filter (fun a : W → ZMod d =>
          Finset.univ.filter (fun v => a v ≠ 0) = A'), pr₁ a) ≤ τ ^ A.card) :
    let T₁ := Finset.univ.filter (fun a : W → ZMod d => Finset.univ.filter (fun v => a v ≠ 0) ⊆ V₁)
    let τ₀ := (2 * Real.exp 1 * z) ^ (-1 / k)
    let η := (τ / τ₀) ^ k / (1 - (τ / τ₀) ^ k)
    let pr₂ : Finset W → ℝ := fun B =>
      ∑ a ∈ T₁, if Finset.univ.filter (fun v => f a v ≠ 0) ∩ V₂ = B then pr₁ a else 0
    (∀ A : Finset W, (∑ a ∈ T₁, if A ⊆ Finset.univ.filter (fun v => a v ≠ 0) then pr₁ a else 0) =
        ∑ A' ∈ V₁.powerset.filter (fun A' => A ⊆ A'),
          ∑ a ∈ Finset.univ.filter (fun a : W → ZMod d =>
            Finset.univ.filter (fun v => a v ≠ 0) = A'), pr₁ a) ∧
    ∀ B ⊆ V₂,
      (∑ B' ∈ V₂.powerset.filter (fun B' => B ⊆ B'), pr₂ B') =
        (∑ a ∈ T₁, if B ⊆ Finset.univ.filter (fun v => f a v ≠ 0) then pr₁ a else 0) ∧
      (∑ a ∈ T₁, if B ⊆ Finset.univ.filter (fun v => f a v ≠ 0) then pr₁ a else 0) ≤
        η ^ B.card := by
  classical
  dsimp only
  refine ⟨fun A => conj1 V₁ pr₁ A, fun B hB => ⟨conj2 V₁ V₂ f pr₁ B hB, ?_⟩⟩
  -- constants
  have he : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz
  set c₀ : ℝ := 2 * Real.exp 1 * z with hc₀
  have hc₀1 : 1 ≤ c₀ := by rw [hc₀]; nlinarith
  have hc₀pos : 0 < c₀ := by linarith
  set τ₀ : ℝ := c₀ ^ (-1 / k) with hτ₀def
  have hτ₀pos : 0 < τ₀ := Real.rpow_pos_of_pos hc₀pos _
  have hτ₀le : τ₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc₀1 (by
    have : 0 < 1 / k := by positivity
    rw [neg_div]; linarith)
  have hτ1 : τ ≤ 1 := (le_of_lt hτ₀).trans hτ₀le
  set x : ℝ := (τ / τ₀) ^ k with hxdef
  have hratio0 : 0 ≤ τ / τ₀ := by positivity
  have hratio1 : τ / τ₀ < 1 := (div_lt_one hτ₀pos).2 hτ₀
  have hx0 : 0 ≤ x := Real.rpow_nonneg hratio0 _
  have hx1 : x < 1 := Real.rpow_lt_one hratio0 hratio1 hk
  have hτ₀k : τ₀ ^ k = c₀⁻¹ := by
    rw [hτ₀def, ← Real.rpow_mul hc₀pos.le, show -1 / k * k = -1 by field_simp, Real.rpow_neg_one]
  have hxval : x = c₀ * τ ^ k := by
    rw [hxdef, Real.div_rpow hτ.le hτ₀pos.le, hτ₀k, div_inv_eq_mul, mul_comm]
  set y : ℝ := 2 * τ ^ k with hydef
  have hy0 : 0 ≤ y := by have := Real.rpow_nonneg hτ.le k; positivity
  have hxy : Real.exp 1 * z * y = x := by rw [hxval, hydef, hc₀]; ring
  have hη : x ≤ x / (1 - x) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hey : Real.exp 1 * y ≤ x / (1 - x) := by
    refine le_trans ?_ hη
    rw [← hxy]
    have : 0 ≤ Real.exp 1 * y := by positivity
    nlinarith
  -- the family of covers
  set T₁ := univ.filter (fun a : W → ZMod d => univ.filter (fun v => a v ≠ 0) ⊆ V₁) with hT₁
  set Covs : Finset (Finset W) := univ.filter (fun W0 => IsCov G B W0) with hCovs
  set Pw : Finset W → Finset (Finset W) :=
    fun W0 => W0.powerset.filter (fun Wc => k * (W0.card : ℝ) ≤ (Wc.card : ℝ)) with hPw
  -- union bound
  have hub : ∀ a ∈ T₁, (if B ⊆ univ.filter (fun v => f a v ≠ 0) then pr₁ a else 0) ≤
      ∑ W0 ∈ Covs, ∑ Wc ∈ Pw W0, (if Wc ⊆ univ.filter (fun v => a v ≠ 0) then pr₁ a else 0) := by
    intro a ha
    have haV : univ.filter (fun v => a v ≠ 0) ⊆ V₁ := (mem_filter.1 ha).2
    have hp := hpr a haV
    have hnn : ∀ Wc : Finset W, 0 ≤ (if Wc ⊆ univ.filter (fun v => a v ≠ 0) then pr₁ a else 0) :=
      fun Wc => by split_ifs <;> linarith
    split_ifs with hBS
    · set S := univ.filter (fun v => f a v ≠ 0) with hS
      set A := univ.filter (fun v => a v ≠ 0) with hA
      set W0' := B.biUnion (comp G S) with hW0'
      have hcov : IsCov G B W0' := isCov_biUnion G hBS
      have hW0mem : W0' ∈ Covs := mem_filter.2 ⟨mem_univ _, hcov⟩
      have hWmem : A ∩ W0' ∈ Pw W0' := by
        refine mem_filter.2 ⟨mem_powerset.2 inter_subset_right, ?_⟩
        exact card_biUnion_comp_ge G hBS k (fun C hC => hf a haV C hC)
      calc pr₁ a = (if A ∩ W0' ⊆ A then pr₁ a else 0) := by rw [if_pos inter_subset_left]
        _ ≤ ∑ Wc ∈ Pw W0', (if Wc ⊆ A then pr₁ a else 0) :=
            single_le_sum (f := fun Wc => if Wc ⊆ A then pr₁ a else 0) (fun Wc _ => hnn Wc) hWmem
        _ ≤ ∑ W0 ∈ Covs, ∑ Wc ∈ Pw W0, (if Wc ⊆ A then pr₁ a else 0) :=
            single_le_sum (f := fun W0 => ∑ Wc ∈ Pw W0, (if Wc ⊆ A then pr₁ a else 0))
              (fun W0 _ => sum_nonneg fun Wc _ => hnn Wc) hW0mem
    · exact sum_nonneg fun W0 _ => sum_nonneg fun Wc _ => hnn Wc
  -- per-pair bound
  have hpair : ∀ W0 ∈ Covs, ∀ Wc ∈ Pw W0,
      (∑ a ∈ T₁, (if Wc ⊆ univ.filter (fun v => a v ≠ 0) then pr₁ a else 0)) ≤ τ ^ (k * W0.card) := by
    intro W0 _ Wc hWc
    have hk' : k * (W0.card : ℝ) ≤ (Wc.card : ℝ) := (mem_filter.1 hWc).2
    rw [conj1 V₁ pr₁ Wc]
    refine (hbdd Wc).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hτ hτ1 hk'
  have hW0bound : ∀ W0 ∈ Covs, (∑ Wc ∈ Pw W0, τ ^ (k * W0.card)) ≤ y ^ W0.card := by
    intro W0 _
    rw [sum_const, nsmul_eq_mul]
    have hc : ((Pw W0).card : ℝ) ≤ 2 ^ W0.card := by
      have : (Pw W0).card ≤ W0.powerset.card := card_filter_le _ _
      rw [card_powerset] at this
      exact_mod_cast this
    have hτk : τ ^ (k * W0.card) = (τ ^ k) ^ W0.card := by
      rw [Real.rpow_mul hτ.le, Real.rpow_natCast]
    rw [hτk, hydef, mul_pow]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg (Real.rpow_nonneg hτ.le k) _)
  calc (∑ a ∈ T₁, if B ⊆ univ.filter (fun v => f a v ≠ 0) then pr₁ a else 0)
      ≤ ∑ a ∈ T₁, ∑ W0 ∈ Covs, ∑ Wc ∈ Pw W0,
          (if Wc ⊆ univ.filter (fun v => a v ≠ 0) then pr₁ a else 0) := sum_le_sum hub
    _ = ∑ W0 ∈ Covs, ∑ Wc ∈ Pw W0, ∑ a ∈ T₁,
          (if Wc ⊆ univ.filter (fun v => a v ≠ 0) then pr₁ a else 0) := by
        rw [sum_comm]; refine sum_congr rfl fun W0 _ => ?_; rw [sum_comm]
    _ ≤ ∑ W0 ∈ Covs, ∑ Wc ∈ Pw W0, τ ^ (k * W0.card) :=
        sum_le_sum fun W0 hW0 => sum_le_sum fun Wc hWc => hpair W0 hW0 Wc hWc
    _ ≤ ∑ W0 ∈ Covs, y ^ W0.card := sum_le_sum hW0bound
    _ ≤ (Real.exp 1 * y) ^ B.card :=
        cov_sum_bound G z hz hdeg B Covs (fun W0 hW0 => (mem_filter.1 hW0).2) y hy0 (by
          rw [hxy]; exact hx1.le)
    _ ≤ (x / (1 - x)) ^ B.card := pow_le_pow_left₀ (by positivity) hey _
