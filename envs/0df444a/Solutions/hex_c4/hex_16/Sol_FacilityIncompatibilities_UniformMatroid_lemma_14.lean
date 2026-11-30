-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:17:30.179707+00:00
-- url     : https://prove2.me/submissions/6c6cbb5d-760c-4c6f-8f85-e4bf8f64a75a

import Mathlib
import Definitions.hex_f9.hex_37.Def_FacilityIncompatibilities_UniformMatroid_Compression
import Theorems.hex_21.hex_60.Thm_FacilityIncompatibilities_UniformMatroid_lemma_13

open FacilityIncompatibilities.UniformMatroid

namespace FacilityIncompatibilities.UniformMatroid.L14Aux

/-- The reassignment chain of the proof of Lemma 14, as a well-founded induction on the number
of clients (other than the current unassigned one) that are not at their target `g`. -/
theorem chain {C F : Type*} [Finite C] (M : Matroid C) (hE : M.E = Set.univ)
    (S : Finset F) (g π : C → F) (j0 : C) (hgS : ∀ k, g k ∈ S)
    (hJ : ∀ h, M.Indep {k | g k = g h}) :
    ∀ (N : ℕ) (r : ℕ) (js : ℕ → C) (ρ : C → F),
      (∀ a ≤ r, ∀ b ≤ r, js a = js b → a = b) → js 0 = j0 →
      (∀ a, 1 ≤ a → a ≤ r → π (js a) = g (js (a-1))) →
      (∀ k, (∀ a ≤ r, k ≠ js a) → ρ k = π k) →
      (∀ a < r, ρ (js a) = g (js a)) →
      (∀ i ∈ S, M.Indep {k | k ≠ js r ∧ ρ k = i}) →
      {k | k ≠ js r ∧ ρ k ≠ g k}.ncard = N →
      ∃ (ℓ : ℕ) (js' : ℕ → C) (π' : C → F),
        (∀ a ≤ ℓ, ∀ b ≤ ℓ, js' a = js' b → a = b) ∧ js' 0 = j0 ∧
        (∀ a, 1 ≤ a → a ≤ ℓ → π (js' a) = g (js' (a-1))) ∧
        (∀ a ≤ ℓ, π' (js' a) = g (js' a)) ∧
        (∀ k, (∀ a ≤ ℓ, k ≠ js' a) → π' k = π k) ∧
        (∀ i ∈ S, M.Indep (π' ⁻¹' {i})) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro r js ρ h1 h2 h3 h4 h5 h6 hN
  set h := js r with hh
  set p := g h with hp
  have hIp : M.Indep {k | k ≠ h ∧ ρ k = p} := h6 p (hgS h)
  have hjsne : ∀ a < r, js a ≠ h := fun a ha he => by
    have := h1 a ha.le r le_rfl he; omega
  by_cases hins : M.Indep (insert h {k | k ≠ h ∧ ρ k = p})
  · refine ⟨r, js, Function.update ρ h p, h1, h2, h3, ?_, ?_, ?_⟩
    · intro a ha
      rcases Nat.lt_or_ge a r with har | har
      · rw [Function.update_of_ne (hjsne a har)]; exact h5 a har
      · have : a = r := le_antisymm ha har
        subst this; exact Function.update_self _ _ _
    · intro k hk
      rw [Function.update_of_ne (hk r le_rfl)]; exact h4 k hk
    · intro i hi
      by_cases hip : i = p
      · subst hip
        refine hins.subset ?_
        intro k hk
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
        by_cases hkh : k = h
        · simp [hkh]
        · rw [Function.update_of_ne hkh] at hk
          exact Set.mem_insert_of_mem _ ⟨hkh, hk⟩
      · refine (h6 i hi).subset ?_
        intro k hk
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
        by_cases hkh : k = h
        · subst hkh; simp at hk; exact absurd hk.symm hip
        · rw [Function.update_of_ne hkh] at hk
          exact ⟨hkh, hk⟩
  · set I0 := {k | k ≠ h ∧ ρ k = p} with hI0
    have hhI : h ∉ I0 := by simp [hI0]
    have hdep : M.Dep (insert h I0) := (Matroid.not_indep_iff (by simp [hE])).1 hins
    have hcl : h ∈ M.closure I0 := (hIp.mem_closure_iff_of_notMem hhI).2 hdep
    have hcirc := hIp.fundCircuit_isCircuit hcl hhI
    have hns : ¬ (M.fundCircuit h I0 ⊆ {k | g k = p}) :=
      fun hsub => hcirc.not_indep ((hJ h).subset hsub)
    obtain ⟨y, hyC, hyJ⟩ := Set.not_subset.1 hns
    have hyJ' : g y ≠ p := hyJ
    have hyins := Matroid.fundCircuit_subset_insert M h I0 hyC
    have hyh : y ≠ h := by
      rintro rfl; exact hyJ' rfl
    have hyI : y ≠ h ∧ ρ y = p := by
      rcases hyins with hy | hy
      · exact absurd hy hyh
      · exact hy
    have hind : M.Indep (insert h I0 \ {y}) := (hIp.mem_fundCircuit_iff hcl hhI).1 hyC
    have hyjs : ∀ a ≤ r, y ≠ js a := by
      intro a ha hya
      rcases Nat.lt_or_ge a r with har | har
      · have := h5 a har
        rw [← hya] at this
        exact hyJ' (hyI.2.symm.trans this).symm
      · have : a = r := le_antisymm ha har
        subst this; exact hyh hya
    have hπy : π y = p := by rw [← h4 y hyjs]; exact hyI.2
    let js' := Function.update js (r+1) y
    let ρ' := Function.update ρ h p
    have hjs'a : ∀ a ≤ r, js' a = js a := fun a ha =>
      Function.update_of_ne (by omega) _ _
    have hjs'r : js' (r+1) = y := Function.update_self _ _ _
    have hold : y ∈ {k | k ≠ js r ∧ ρ k ≠ g k} := ⟨hyh, by rw [hyI.2]; exact fun e => hyJ' e.symm⟩
    have hnew : {k | k ≠ js' (r+1) ∧ ρ' k ≠ g k} = {k | k ≠ js r ∧ ρ k ≠ g k} \ {y} := by
      ext k
      simp only [hjs'r, Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff, ρ']
      by_cases hkh : k = h
      · subst hkh; exact ⟨fun hc => absurd (Function.update_self _ _ _) hc.2, fun hc => absurd hh hc.1.1⟩
      · rw [Function.update_of_ne hkh]; tauto
    have hlt : {k | k ≠ js' (r+1) ∧ ρ' k ≠ g k}.ncard < N := by
      rw [hnew, ← hN]; exact Set.ncard_sdiff_singleton_lt_of_mem hold
    refine ih _ hlt (r+1) js' ρ' ?_ ?_ ?_ ?_ ?_ ?_ rfl
    · intro a ha b hb hab
      rcases Nat.lt_or_ge a (r+1) with har | har <;> rcases Nat.lt_or_ge b (r+1) with hbr | hbr
      · rw [hjs'a a (by omega), hjs'a b (by omega)] at hab; exact h1 a (by omega) b (by omega) hab
      · have hb' : b = r+1 := by omega
        subst hb'; rw [hjs'a a (by omega), hjs'r] at hab; exact absurd hab.symm (hyjs a (by omega))
      · have ha' : a = r+1 := by omega
        subst ha'; rw [hjs'a b (by omega), hjs'r] at hab; exact absurd hab (hyjs b (by omega))
      · omega
    · rw [hjs'a 0 (by omega)]; exact h2
    · intro a ha1 ha2
      rcases Nat.lt_or_ge a (r+1) with har | har
      · rw [hjs'a a (by omega), hjs'a (a-1) (by omega)]; exact h3 a ha1 (by omega)
      · have : a = r+1 := by omega
        subst this; rw [hjs'r, show r + 1 - 1 = r by omega, hjs'a r le_rfl]; exact hπy
    · intro k hk
      have hk' : ∀ a ≤ r, k ≠ js a := fun a ha => by rw [← hjs'a a ha]; exact hk a (by omega)
      show Function.update ρ h p k = π k
      rw [Function.update_of_ne (hk' r le_rfl)]; exact h4 k hk'
    · intro a ha
      rw [hjs'a a (by omega)]
      show Function.update ρ h p (js a) = g (js a)
      rcases Nat.lt_or_ge a r with har | har
      · rw [Function.update_of_ne (hjsne a har)]; exact h5 a har
      · have : a = r := by omega
        subst this; exact Function.update_self _ _ _
    · intro i hi
      rw [hjs'r]
      by_cases hip : i = p
      · subst hip
        refine hind.subset ?_
        intro k hk
        simp only [Set.mem_setOf_eq, ρ'] at hk
        by_cases hkh : k = h
        · subst hkh; exact ⟨Set.mem_insert _ _, by simpa using fun e => hyh e.symm⟩
        · rw [Function.update_of_ne hkh] at hk
          exact ⟨Set.mem_insert_of_mem _ ⟨hkh, hk.2⟩, by simpa using hk.1⟩
      · refine (h6 i hi).subset ?_
        intro k hk
        simp only [Set.mem_setOf_eq, ρ'] at hk
        by_cases hkh : k = h
        · subst hkh; simp at hk; exact absurd hk.2.symm hip
        · rw [Function.update_of_ne hkh] at hk
          exact ⟨hkh, hk.2⟩

theorem sum_Icc_one (f : ℕ → ℝ) (ℓ : ℕ) :
    ∑ a ∈ Finset.Icc 1 ℓ, f a = ∑ a ∈ Finset.range ℓ, f (a+1) := by
  have : Finset.Icc 1 ℓ = Finset.Ico 1 (ℓ+1) := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

end FacilityIncompatibilities.UniformMatroid.L14Aux

open FacilityIncompatibilities.UniformMatroid.L14Aux in
theorem solution {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F] (I : Instance C F)
    (hI : I.Valid) (S O : Finset F) (σO : C → F) (μ : F → F) (π : C → F)
    (hσO : I.IsOptAssignment O σO) (hlt : O.card < S.card)
    (hμ : I.IsSection21Injection O S μ) (hπ : I.IsTieBrokenWMin S O σO μ π) :
    assignImage π ⊆ O.image μ := by
  classical
  intro t ht
  by_contra htμ
  obtain ⟨j0, -, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hμmin, -⟩ := hμ hlt
  set g : C → F := fun k => μ (σO k) with hg
  have hgS : ∀ k, g k ∈ S := fun k => hμmin.1 _ (hσO.1.1 k)
  have hgO : ∀ k, g k ∈ O.image μ := fun k => Finset.mem_image.2 ⟨_, hσO.1.1 k, rfl⟩
  have hJ : ∀ h, I.M.Indep {k | g k = g h} := by
    intro h
    have : {k | g k = g h} = σO ⁻¹' {σO h} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, hg]
      exact hμmin.2.1.eq_iff (hσO.1.1 k) (hσO.1.1 h)
    rw [this]; exact hσO.1.2 _ (hσO.1.1 h)
  obtain ⟨ℓ, js, π', d1, d2, d3, d4, d5, d6⟩ :=
    chain I.M hI.ground S g π j0 hgS hJ _ 0 (fun _ => j0) π
      (fun a ha b hb _ => by omega) rfl (fun a h1 h2 => by omega) (fun k _ => rfl)
      (fun a ha => by omega)
      (fun i hi => (hπ.1.1.2 i hi).subset (fun k hk => hk.2)) rfl
  have hinT : ∀ k, (∃ a ≤ ℓ, k = js a) ∨ (∀ a ≤ ℓ, k ≠ js a) := by
    intro k; by_cases hk : ∃ a ≤ ℓ, k = js a
    · exact Or.inl hk
    · right; intro a ha hka; exact hk ⟨a, ha, hka⟩
  have hfeas : I.IsFeasibleAssignment S π' := by
    refine ⟨fun k => ?_, d6⟩
    rcases hinT k with ⟨a, ha, rfl⟩ | hk
    · rw [d4 a ha]; exact hgS _
    · rw [d5 k hk]; exact hπ.1.1.1 k
  -- the chain as a finset
  set T := (Finset.range (ℓ+1)).image js with hT
  have hinj : Set.InjOn js (Finset.range (ℓ+1) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact d1 a (by omega) b (by omega) hab
  have hsplit : ∀ ρ : C → F, I.W σO ρ =
      ∑ k ∈ Finset.univ \ T, I.fdist (σO k) (ρ k) +
        ∑ a ∈ Finset.range (ℓ+1), I.fdist (σO (js a)) (ρ (js a)) := by
    intro ρ
    unfold Instance.W
    rw [← Finset.sum_image (f := fun k => I.fdist (σO k) (ρ k)) hinj, ← hT,
      Finset.sum_sdiff (Finset.subset_univ T)]
  have hrest : ∑ k ∈ Finset.univ \ T, I.fdist (σO k) (π' k) =
      ∑ k ∈ Finset.univ \ T, I.fdist (σO k) (π k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : ∀ a ≤ ℓ, k ≠ js a := by
      intro a ha hka
      apply (Finset.mem_sdiff.1 hk).2
      rw [hT, Finset.mem_image]; exact ⟨a, Finset.mem_range.2 (by omega), hka.symm⟩
    rw [d5 k hk']
  set o : ℕ → F := fun a => σO (js a) with ho
  have h13 := FacilityIncompatibilities.UniformMatroid.lemma_13 I hI O S μ hμmin (π j0)
    (hπ.1.1.1 j0) htμ ℓ o (fun r _ => hσO.1.1 _)
  have hnew : ∑ a ∈ Finset.range (ℓ+1), I.fdist (σO (js a)) (π' (js a)) =
      ∑ r ∈ Finset.range (ℓ + 1), I.fdist (o r) (μ (o r)) :=
    Finset.sum_congr rfl fun a ha => by rw [d4 a (by simp at ha; omega)]
  have hold : ∑ a ∈ Finset.range (ℓ+1), I.fdist (σO (js a)) (π (js a)) =
      I.fdist (o 0) (π j0) + ∑ r ∈ Finset.Icc 1 ℓ, I.fdist (o r) (μ (o (r - 1))) := by
    rw [Finset.sum_range_succ', sum_Icc_one, add_comm]
    congr 1
    · simp [ho, d2]
    · refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_range] at ha
      rw [d3 (a+1) (by omega) (by omega)]
  have hWle : I.W σO π' ≤ I.W σO π := by
    rw [hsplit π', hsplit π, hrest, hnew, hold]; linarith
  have hq : outsideCount O μ π' < outsideCount O μ π := by
    unfold outsideCount
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j0, by simpa using htμ, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      rw [← d2, d4 0 (Nat.zero_le _)]; exact hgO _
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hinT k with ⟨a, ha, rfl⟩ | hk'
      · rw [d4 a ha] at hk; exact absurd (hgO _) hk
      · rw [← d5 k hk']; exact hk
  rcases lt_or_eq_of_le hWle with hlt' | heq
  · have := hπ.1.2 π' hfeas; linarith
  · have hW' : I.IsWMin S σO π' := ⟨hfeas, fun π'' h'' => heq ▸ hπ.1.2 π'' h''⟩
    have := hπ.2 hlt π' hW'
    omega
