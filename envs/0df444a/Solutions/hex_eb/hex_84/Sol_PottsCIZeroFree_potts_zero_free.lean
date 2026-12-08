-- Prove2me | solution 1 for PottsCIZeroFree.potts_zero_free
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T08:55:46.949372+00:00
-- url     : https://prove2.me/submissions/392d4525-d6d1-480e-8a62-7fa842cd8e4c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_33.hex_96.Thm_PottsCIZeroFree_theorem_1_3
import Theorems.hex_5f.hex_53.Thm_PottsCIZeroFree_theorem_4_1
import Theorems.hex_49.hex_af.Thm_PottsCIZeroFree_corollary_4_13

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

section Relabel

/-! ### Relabeling the vertices along an equivalence `e : V ≃ W`

The graph `G.comap e.symm` on `W` is `G` with vertex `v` renamed `e v`; a pinning `(Λ, τ)` becomes
`(e.symm ⁻¹' Λ, τ ∘ e.symm)`. Every quantity of the mission is invariant. -/

variable {V W : Type*} [Fintype V] [Fintype W]

theorem solmain_edge_preimage (G : SimpleGraph V) (e : V ≃ W) (P : Sym2 V → Prop) :
    {s : Sym2 W | s ∈ (G.comap e.symm).edgeSet ∧ P (s.map e.symm)} =
      Sym2.map e.symm ⁻¹' {s : Sym2 V | s ∈ G.edgeSet ∧ P s} := by
  ext s
  induction s using Sym2.ind with
  | h a b => simp [Sym2.map_mk]

theorem solmain_ncard_preimage (e : V ≃ W) (S : Set (Sym2 V)) :
    (Sym2.map e.symm ⁻¹' S).ncard = S.ncard := by
  apply Set.ncard_preimage_of_injective_subset_range (Sym2.map.injective e.symm.injective)
  intro s _
  refine ⟨s.map e, ?_⟩
  rw [Sym2.map_map]
  simp

theorem solmain_monoCount (G : SimpleGraph V) (e : V ≃ W) {q : ℕ} (σ : V → Fin q) :
    monoCount (G.comap e.symm) (σ ∘ e.symm) = monoCount G σ := by
  unfold monoCount
  have h := solmain_edge_preimage G e (fun s => (s.map σ).IsDiag)
  simp only [Sym2.map_map] at h
  rw [h, solmain_ncard_preimage]

theorem solmain_pinnedMono (G : SimpleGraph V) (e : V ≃ W) (Λ : Set V) {q : ℕ}
    (τ : V → Fin q) :
    pinnedMono (G.comap e.symm) (e.symm ⁻¹' Λ) (τ ∘ e.symm) = pinnedMono G Λ τ := by
  unfold pinnedMono
  have h := solmain_edge_preimage G e (fun s => (∀ v ∈ s, v ∈ Λ) ∧ (s.map τ).IsDiag)
  have hset : {s : Sym2 W | s ∈ (G.comap e.symm).edgeSet ∧ (∀ v ∈ s, v ∈ e.symm ⁻¹' Λ) ∧
      (s.map (τ ∘ e.symm)).IsDiag} =
      {s : Sym2 W | s ∈ (G.comap e.symm).edgeSet ∧
        ((∀ v ∈ s.map e.symm, v ∈ Λ) ∧ ((s.map e.symm).map τ).IsDiag)} := by
    ext s
    induction s using Sym2.ind with
    | h a b => simp [Sym2.map_mk]
  rw [hset, h, solmain_ncard_preimage]

/-- The free vertices of the relabeled pinning correspond to those of the original one. -/
def solmainFree (e : V ≃ W) (Λ : Set V) : {w // w ∉ e.symm ⁻¹' Λ} ≃ {v // v ∉ Λ} :=
  e.symm.subtypeEquiv (fun w => by simp)

theorem solmain_extend (e : V ≃ W) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {w // w ∉ e.symm ⁻¹' Λ} → Fin q) :
    extend (e.symm ⁻¹' Λ) (τ ∘ e.symm) φ =
      extend Λ τ (φ ∘ (solmainFree e Λ).symm) ∘ e.symm := by
  funext w
  by_cases hw : e.symm w ∈ Λ
  · have hw' : w ∈ e.symm ⁻¹' Λ := hw
    simp [extend, hw, hw']
  · have hw' : w ∉ e.symm ⁻¹' Λ := hw
    simp only [extend, hw, hw', dif_neg, not_false_eq_true, Function.comp_apply]
    congr 1
    apply Subtype.ext
    simp [solmainFree]

theorem solmain_pinExp (G : SimpleGraph V) (e : V ≃ W) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {w // w ∉ e.symm ⁻¹' Λ} → Fin q) :
    pinExp (G.comap e.symm) (e.symm ⁻¹' Λ) (τ ∘ e.symm) φ =
      pinExp G Λ τ (φ ∘ (solmainFree e Λ).symm) := by
  unfold pinExp
  rw [solmain_extend, solmain_monoCount, solmain_pinnedMono]

theorem solmain_normPinnedPoly (G : SimpleGraph V) (e : V ≃ W) (Λ : Set V) {q : ℕ}
    (τ : V → Fin q) :
    normPinnedPoly (G.comap e.symm) (e.symm ⁻¹' Λ) (τ ∘ e.symm) = normPinnedPoly G Λ τ := by
  unfold normPinnedPoly
  refine Fintype.sum_equiv ((solmainFree e Λ).arrowCongr (Equiv.refl (Fin q))) _ _ ?_
  intro φ
  rw [solmain_pinExp]
  rfl

theorem solmain_pinnedPoly (G : SimpleGraph V) (e : V ≃ W) (Λ : Set V) {q : ℕ}
    (τ : V → Fin q) :
    pinnedPoly (G.comap e.symm) (e.symm ⁻¹' Λ) (τ ∘ e.symm) = pinnedPoly G Λ τ := by
  unfold pinnedPoly
  refine Fintype.sum_equiv ((solmainFree e Λ).arrowCongr (Equiv.refl (Fin q))) _ _ ?_
  intro φ
  rw [solmain_extend, solmain_monoCount]
  rfl

theorem solmain_maxDeg (G : SimpleGraph V) (e : V ≃ W) {Δ : ℕ} (hG : MaxDegLE G Δ) :
    MaxDegLE (G.comap e.symm) Δ := by
  intro w
  have : (G.comap e.symm).neighborSet w = e.symm ⁻¹' G.neighborSet (e.symm w) := by
    ext u; simp
  rw [this, Set.ncard_preimage_of_injective_subset_range e.symm.injective (by simp)]
  exact hG _

end Relabel

/-- `Z_G(q; z) = Ẑ^τ_G(q; z)` for the empty pinning. -/
theorem solmain_partitionPoly {V : Type*} [Fintype V] (G : SimpleGraph V) {q : ℕ}
    (τ : V → Fin q) : partitionPoly G q = normPinnedPoly G ∅ τ := by
  have hm : pinnedMono G ∅ τ = 0 := by
    unfold pinnedMono
    convert Set.ncard_empty (Sym2 V)
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h
    induction s using Sym2.ind with
    | h a b => exact absurd (h a (Sym2.mem_mk_left a b)) (Set.notMem_empty a)
  unfold partitionPoly normPinnedPoly
  let F : {v // v ∉ (∅ : Set V)} ≃ V := Equiv.subtypeUnivEquiv (fun v => Set.notMem_empty v)
  have key : ∀ φ : {v // v ∉ (∅ : Set V)} → Fin q,
      (Polynomial.X : Polynomial ℂ) ^ pinExp G ∅ τ φ =
        (Polynomial.X : Polynomial ℂ) ^ monoCount G ((F.arrowCongr (Equiv.refl (Fin q))) φ) := by
    intro φ
    rw [pinExp, hm, Nat.sub_zero]
    congr 2
    funext v
    simp [extend, F, Equiv.arrowCongr]
  symm
  convert Fintype.sum_equiv (F.arrowCongr (Equiv.refl (Fin q)))
    (fun φ => (Polynomial.X : Polynomial ℂ) ^ pinExp G ∅ τ φ)
    (fun σ => (Polynomial.X : Polynomial ℂ) ^ monoCount G σ) key using 2
  ext; simp

/-- `G_Δ` is closed under induced subgraphs: an embedding injects neighborhoods. -/
theorem solmain_closedInduced (Δ : ℕ) : ClosedInduced (GDelta Δ) := by
  rintro n m G H hG ⟨f⟩ v
  calc (H.neighborSet v).ncard = (f '' H.neighborSet v).ncard :=
        (Set.ncard_image_of_injective _ f.injective).symm
    _ ≤ (G.neighborSet (f v)).ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        rintro _ ⟨w, hw, rfl⟩
        exact f.map_rel_iff.mpr hw
    _ ≤ Δ := hG (f v)

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : 11 * Δ ≤ 6 * q) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V), MaxDegLE G Δ →
        (∀ z ∈ nbhd ε (Set.Icc 0 1), (partitionPoly G q).eval z ≠ 0) ∧
        ∀ (Λ : Set V) (τ : V → Fin q),
            (∀ z ∈ nbhd ε (Set.Icc 0 1), (normPinnedPoly G Λ τ).eval z ≠ 0) ∧
            (pinnedMono G Λ τ = 0 →
              ∀ z ∈ nbhd ε (Set.Icc 0 1), (pinnedPoly G Λ τ).eval z ≠ 0) ∧
            (1 ≤ pinnedMono G Λ τ →
              (∀ z ∈ nbhd ε (Set.Icc 0 1), (pinnedPoly G Λ τ).eval z = 0 ↔ z = 0) ∧
              Polynomial.rootMultiplicity 0 (pinnedPoly G Λ τ) = pinnedMono G Λ τ) := by
  have hqD : Δ + 1 ≤ q := by omega
  have hq0 : 0 < q := by omega
  -- the two coupling inputs of Theorem 1.3 for the class `G_Δ`
  have hinputs : (∃ C₀ : ℝ, 0 ≤ C₀ ∧ CouplingIndependent q (GDelta Δ) C₀ {0}) ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ : ℝ, 0 ≤ Cδ ∧
        CouplingIndependent q (GDelta Δ) Cδ (Set.Icc δ 1) := by
    rcases lt_or_eq_of_le hq with hlt | heq
    · -- `q > 11Δ/6`: Theorem 4.1 gives the constant `2/γ₀` on all of `[0, 1]`
      obtain ⟨hgap, hci⟩ := theorem_4_1 q Δ hq0 hΔ hlt
      have hC : 0 ≤ 2 / ((q : ℝ) / Δ - 11 / 6) := (div_pos two_pos hgap).le
      have key : ∀ J ⊆ Set.Icc (0 : ℝ) 1,
          CouplingIndependent q (GDelta Δ) (2 / ((q : ℝ) / Δ - 11 / 6)) J := by
        intro J hJ n G hG Λ τ r hr a b x hx
        obtain ⟨h1, h2, h3, h4⟩ := hci G hG Λ τ x (hJ hx) r hr a b
        exact ⟨h1, h2, h3.trans h4⟩
      refine ⟨⟨_, hC, key {0} (by simp)⟩, fun δ hδ => ⟨_, hC, key _ ?_⟩⟩
      exact Set.Icc_subset_Icc_left hδ.1.le
    · -- `q = 11Δ/6`: Corollary 4.13
      obtain ⟨h0, hδ⟩ := corollary_4_13 q Δ hΔ heq.symm
      refine ⟨h0, fun δ hδ' => ⟨12 / (11 * δ), ?_, hδ δ hδ'⟩⟩
      exact (div_pos (by norm_num) (by linarith [hδ'.1])).le
  obtain ⟨⟨C₀, hC₀, hi⟩, hii⟩ := hinputs
  obtain ⟨ε, hε, hzf⟩ := theorem_1_3 q Δ hΔ hqD (GDelta Δ) (fun _ _ h => h)
    (solmain_closedInduced Δ) C₀ hC₀ hi hii
  refine ⟨ε, hε, ?_⟩
  intro V _ G hG
  -- relabel the vertices by `Fin n`
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hG' : GDelta Δ _ (G.comap e.symm) := solmain_maxDeg G e hG
  have hpin : ∀ (Λ : Set V) (τ : V → Fin q),
      (∀ z ∈ nbhd ε (Set.Icc 0 1), (normPinnedPoly G Λ τ).eval z ≠ 0) ∧
      (pinnedMono G Λ τ = 0 →
        ∀ z ∈ nbhd ε (Set.Icc 0 1), (pinnedPoly G Λ τ).eval z ≠ 0) ∧
      (1 ≤ pinnedMono G Λ τ →
        (∀ z ∈ nbhd ε (Set.Icc 0 1), (pinnedPoly G Λ τ).eval z = 0 ↔ z = 0) ∧
        Polynomial.rootMultiplicity 0 (pinnedPoly G Λ τ) = pinnedMono G Λ τ) := by
    intro Λ τ
    have h := hzf _ (G.comap e.symm) hG' (e.symm ⁻¹' Λ) (τ ∘ e.symm)
    rw [solmain_normPinnedPoly, solmain_pinnedPoly, solmain_pinnedMono] at h
    exact h
  refine ⟨?_, hpin⟩
  intro z hz
  rw [solmain_partitionPoly G (fun _ => ⟨0, hq0⟩)]
  exact (hpin ∅ _).1 z hz
