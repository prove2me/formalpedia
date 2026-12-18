-- Prove2me | solution 1 for UnionShapley.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:20:25.259381+00:00
-- url     : https://prove2.me/submissions/91568a13-3406-48da-834d-bfcad10090c9

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 5. -/
theorem _root_.solution (φ : GroupValue) (hφ : IsPotential φ) :
    ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
      φ N v S = unionShapley N (derivedSingletonGame φ v) S := by
  obtain ⟨f, hf0, hf⟩ := hφ
  intro N v S hSN hSne
  let g : Finset ℕ → ℝ := fun Q => f Q (restrictGame Q v)
  let dg : Finset ℕ → ℝ := fun T => ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * g U
  have hpow0 : ∀ (A : Finset ℕ), A.Nonempty → ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card = 0 := by
    intro A hA
    obtain ⟨a, ha⟩ := hA
    have hAeq : A = insert a (A.erase a) := (Finset.insert_erase ha).symm
    have hnot : a ∉ A.erase a := Finset.notMem_erase a A
    rw [hAeq, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun R hR => ?_
        have haR : a ∉ R := fun h => hnot (Finset.mem_powerset.mp hR h)
        rw [Finset.card_insert_of_notMem haR, pow_succ]
        ring
      · intro R₁ hR₁ R₂ hR₂ hEq
        have h1 : a ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
        have h2 : a ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
        have := congrArg (fun X => X.erase a) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro R hR1 hR2
      rw [Finset.mem_image] at hR2
      obtain ⟨R', _, rfl⟩ := hR2
      exact hnot (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))
  have hmob : ∀ (h : Finset ℕ → ℝ) (Q : Finset ℕ),
      ∑ T ∈ Q.powerset, (∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * h U) = h Q := by
    intro h Q
    have hswap : ∑ T ∈ Q.powerset, ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * h U =
        ∑ U ∈ Q.powerset, (∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card)) * h U := by
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mem_powerset] at hT
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hUT => ⟨hUT.trans hT, hUT⟩, fun h => h.2⟩
    rw [hswap, Finset.sum_eq_single Q]
    · have hfilt : Q.powerset.filter (fun T => Q ⊆ T) = {Q} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
      rw [hfilt]; simp
    · intro U hU hUQ
      rw [Finset.mem_powerset] at hU
      have hbij : ∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) =
          ∑ R ∈ (Q \ U).powerset, (-1 : ℝ) ^ R.card := by
        refine Finset.sum_bij (fun T _ => T \ U) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl
        · intro T₁ hT₁ T₂ hT₂ hEq
          rw [Finset.mem_filter] at hT₁ hT₂
          rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, hEq]
        · intro R hR
          rw [Finset.mem_powerset] at hR
          refine ⟨R ∪ U, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hU, Finset.subset_union_right⟩
          · exact Finset.union_sdiff_cancel_right (Finset.sdiff_disjoint.mono_left hR)
        · intro T hT
          rw [Finset.mem_filter] at hT
          rw [Finset.card_sdiff_of_subset hT.2]
      rw [hbij]
      have hne : (Q \ U).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hQU; exact hUQ (Finset.Subset.antisymm hU hQU)
      rw [hpow0 (Q \ U) hne, zero_mul]
    · intro hQmem
      exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hQmem
  have hmob_inv : ∀ (h : Finset ℕ → ℝ) (T : Finset ℕ),
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * (∑ W ∈ U.powerset, h W) = h T := by
    intro h T
    have hswap : ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * (∑ W ∈ U.powerset, h W) =
        ∑ W ∈ T.powerset, (∑ U ∈ T.powerset.filter (fun U => W ⊆ U), (-1 : ℝ) ^ (T.card - U.card)) * h W := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.mem_powerset] at hU
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext W; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hWU => ⟨hWU.trans hU, hWU⟩, fun h => h.2⟩
    rw [hswap, Finset.sum_eq_single T]
    · have hfilt : T.powerset.filter (fun U => T ⊆ U) = {T} := by
        ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
      rw [hfilt]; simp
    · intro W hW hWT
      rw [Finset.mem_powerset] at hW
      have hbij : ∑ U ∈ T.powerset.filter (fun U => W ⊆ U), (-1 : ℝ) ^ (T.card - U.card) =
          ∑ R ∈ (T \ W).powerset, (-1 : ℝ) ^ R.card := by
        refine Finset.sum_bij (fun U _ => T \ U) ?_ ?_ ?_ ?_
        · intro U hU
          rw [Finset.mem_filter, Finset.mem_powerset] at hU
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hU.2
        · intro U₁ hU₁ U₂ hU₂ hEq
          rw [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
          rw [← Finset.sdiff_sdiff_eq_self hU₁.1, ← Finset.sdiff_sdiff_eq_self hU₂.1, hEq]
        · intro R hR
          rw [Finset.mem_powerset] at hR
          refine ⟨T \ R, ?_, Finset.sdiff_sdiff_eq_self (hR.trans Finset.sdiff_subset)⟩
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.sdiff_subset, fun x hx => ?_⟩
          rw [Finset.mem_sdiff]
          refine ⟨hW hx, fun hxR => (Finset.mem_sdiff.mp (hR hxR)).2 hx⟩
        · intro U hU
          rw [Finset.mem_filter, Finset.mem_powerset] at hU
          rw [Finset.card_sdiff_of_subset hU.1]
      rw [hbij]
      have hne : (T \ W).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hTW; exact hWT (Finset.Subset.antisymm hW hTW)
      rw [hpow0 (T \ W) hne, zero_mul]
    · intro hTmem
      exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hTmem
  have hres_sub : ∀ (A B : Finset ℕ), A ⊆ B → restrictGame A (restrictGame B v) = restrictGame A v := by
    intro A B hAB
    cases v
    simp only [restrictGame, Game.mk.injEq]
    funext X
    congr 1
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨⟨hxX, hxA⟩, _⟩ => ⟨hxX, hxA⟩, fun ⟨hxX, hxA⟩ => ⟨⟨hxX, hxA⟩, hAB hxA⟩⟩
  have hder : ∀ (Q : Finset ℕ), derivedSingletonGame φ v Q = ∑ T ∈ Q.powerset, (T.card : ℝ) * dg T := by
    intro Q
    unfold derivedSingletonGame
    dsimp only
    have hstep : ∀ i ∈ Q, φ Q (restrictGame Q v) {i} = ∑ T ∈ Q.powerset.filter (fun T => i ∈ T), dg T := by
      intro i hi
      rw [hf Q (restrictGame Q v) {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i)]
      rw [restrictGame_restrictGame, hres_sub (Q \ {i}) Q Finset.sdiff_subset]
      change g Q - g (Q \ {i}) = _
      rw [← hmob g Q, ← hmob g (Q \ {i})]
      have hsplit : Q.powerset = (Q.powerset.filter (fun T => i ∈ T)) ∪ (Q \ {i}).powerset := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_filter, Finset.subset_sdiff, Finset.disjoint_singleton_right]
        by_cases hiT : i ∈ T <;> tauto
      have hdisj : Disjoint (Q.powerset.filter (fun T => i ∈ T)) (Q \ {i}).powerset := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        rw [Finset.mem_filter] at h1
        rw [Finset.mem_powerset] at h2
        exact (Finset.mem_sdiff.mp (h2 h1.2)).2 (Finset.mem_singleton_self i)
      conv_lhs => rw [hsplit, Finset.sum_union hdisj]
      change (∑ T ∈ Q.powerset.filter (fun T => i ∈ T), dg T) + (∑ T ∈ (Q \ {i}).powerset, dg T) - (∑ T ∈ (Q \ {i}).powerset, dg T) = _
      ring
    rw [Finset.sum_congr rfl hstep]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powerset] at hT
    rw [← Finset.sum_filter]
    have hfilt : Q.filter (fun i => i ∈ T) = T := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  have hdiv_der : ∀ (T : Finset ℕ), T ⊆ N →
      dividend (restrictGame N (derivedSingletonGame φ v)) T = (T.card : ℝ) * dg T := by
    intro T hTN
    unfold dividend restrictGame
    dsimp only
    have h1 : ∀ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * derivedSingletonGame φ v (U ∩ N) =
        (-1 : ℝ) ^ (T.card - U.card) * ∑ W ∈ U.powerset, (W.card : ℝ) * dg W := by
      intro U hU
      have hUN : U ⊆ N := (Finset.mem_powerset.mp hU).trans hTN
      rw [Finset.inter_eq_left.mpr hUN, hder U]
    rw [Finset.sum_congr rfl h1]
    exact hmob_inv (fun W => (W.card : ℝ) * dg W) T
  rw [hf N v S hSN hSne]
  unfold unionShapley GroupValue.ofFormula
  dsimp only
  have hsum_eq : ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty),
      dividend (restrictGame N (derivedSingletonGame φ v)) T / (T.card : ℝ) =
      ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), dg T := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [hdiv_der T hT.1]
    have hTne : T.Nonempty := hT.2.mono Finset.inter_subset_right
    have hT0 : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hTne)
    field_simp [hT0]
  rw [hsum_eq]
  change g N - g (N \ S) = _
  rw [← hmob g N, ← hmob g (N \ S)]
  have hsplit : N.powerset = (N.powerset.filter (fun T => (S ∩ T).Nonempty)) ∪ (N \ S).powerset := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_filter, Finset.subset_sdiff,
      Finset.nonempty_iff_ne_empty, ← Finset.disjoint_iff_inter_eq_empty]
    by_cases hdisj : Disjoint T S
    · exact ⟨fun hTN => Or.inr ⟨hTN, hdisj⟩, fun h => h.elim (fun x => x.1) (fun x => x.1)⟩
    · exact ⟨fun hTN => Or.inl ⟨hTN, fun hd => hdisj (Finset.disjoint_iff_inter_eq_empty.mpr hd).symm⟩, fun h => h.elim (fun x => x.1) (fun x => x.1)⟩
  have hdisj : Disjoint (N.powerset.filter (fun T => (S ∩ T).Nonempty)) (N \ S).powerset := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    rw [Finset.mem_filter] at h1
    rw [Finset.mem_powerset] at h2
    obtain ⟨x, hx⟩ := h1.2
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_sdiff.mp (h2 hx.2)).2 hx.1
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  change (∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), dg T) + (∑ T ∈ (N \ S).powerset, dg T) - (∑ T ∈ (N \ S).powerset, dg T) = _
  ring

end UnionShapley

