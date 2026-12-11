-- Prove2me | solution 1 for ParetoIneff.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-11T17:24:17.808496+00:00
-- url     : https://prove2.me/submissions/b374d291-b97e-4c21-b48c-f72859bf7497

import Mathlib
import Definitions.hex_19.hex_18.Def_ParetoIneff_Mech_HasEquilibria
import Definitions.hex_65.hex_ad.Def_ParetoIneff_Mech_PoA
import Definitions.hex_2f.hex_42.Def_ParetoIneff_Mech_PoS
import Definitions.hex_9d.hex_2b.Def_ParetoIneff_Mech_TaskIndepAnon
import Theorems.hex_7a.hex_f4.Thm_ParetoIneff_footnote_10
import Theorems.hex_27.hex_8a.Thm_ParetoIneff_claim_5

open NNReal ENNReal ParetoIneff

private noncomputable def mkCanonical {n : ℕ} (α : ℝ) (d : Fin (n - 2) → ℝ≥0)
    (fast slow : Fin n) (hfs : fast ≠ slow) :
    {v : Fin n → ℝ≥0 // IsCanonical α d v fast slow} := by
  classical
  have hcard : Fintype.card {i : Fin n // i ≠ fast ∧ i ≠ slow} = n - 2 := by
    have hset : ({i : Fin n // i ≠ fast ∧ i ≠ slow} : Type) ≃
        ((Finset.univ.erase fast).erase slow : Finset (Fin n)) :=
      { toFun := fun ⟨i, h1, h2⟩ => ⟨i, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩⟩⟩
        invFun := fun ⟨i, hi⟩ =>
          ⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr hset, Fintype.card_coe]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hfs.symm, Finset.mem_univ slow⟩)]
    rw [Finset.card_erase_of_mem (Finset.mem_univ fast), Finset.card_fin]
    omega
  let e : Fin (n - 2) ≃ {i : Fin n // i ≠ fast ∧ i ≠ slow} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin n → ℝ≥0 := fun i =>
    if h1 : i = fast then 1
    else if h2 : i = slow then α.toNNReal
    else d (e.symm ⟨i, h1, h2⟩)
  refine ⟨v, hfs, ?_, ?_, e, ?_⟩
  · simp [v]
  · simp [v, hfs.symm]
  · intro k
    have h1 : (e k).1 ≠ fast := (e k).2.1
    have h2 : (e k).1 ≠ slow := (e k).2.2
    simp [v, h1, h2]

theorem solution {n : ℕ} [NeZero n] (α : ℝ) (hα : 1 < α) (M : Mech n)
    (hTIA : M.TaskIndepAnon) (hM : M.HasEquilibria)
    (hPoA : M.PoA < ENNReal.ofReal (((n : ℝ) - 1) * α + 1)) :
    ENNReal.ofReal (((n : ℝ) - 1) / α + 1) ≤ M.PoS := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hn1 : n = 1
  · subst hn1
    have hgoal_eq : (((1 : ℕ) : ℝ) - 1) / α + 1 = 1 := by simp
    rw [hgoal_eq, ENNReal.ofReal_one]
    let t : Fin 1 → Fin 1 → ℝ≥0 := fun _ _ => 1
    have hmk1 : ∀ y : Fin 1 → Fin 1, MatousekLP.Scheduling.makespan (costMatrix t) y = 1 := by
      intro y
      unfold MatousekLP.Scheduling.makespan
      rw [ciSup_unique]
      unfold MatousekLP.Scheduling.load
      have hfil : Finset.univ.filter (fun j : Fin 1 => y j = default) = {0} := by
        ext j
        have hj0 : j = 0 := Fin.eq_zero j
        simp [hj0, Fin.eq_zero (y 0)]
      rw [hfil]
      simp [costMatrix, t]
    have hC_eq : ∀ s : Fin 1 → Fin 1 → ℝ≥0, M.C 1 s t = 1 := fun s => hmk1 (M.alloc 1 s)
    have hOPT_eq : OPT t = 1 := by
      unfold OPT
      simp [hmk1]
    have hinf_eq : (⨅ s ∈ M.Q 1 t, ENNReal.ofReal (M.C 1 s t)) = 1 := by
      apply le_antisymm
      · obtain ⟨s, hs⟩ := hM 1 t
        calc (⨅ s' ∈ M.Q 1 t, ENNReal.ofReal (M.C 1 s' t))
            ≤ ENNReal.ofReal (M.C 1 s t) := biInf_le (fun s' => ENNReal.ofReal (M.C 1 s' t)) hs
          _ = 1 := by simp [hC_eq s]
      · refine le_iInf fun s => le_iInf fun _ => ?_
        simp [hC_eq s]
    unfold Mech.PoS
    refine le_trans ?_ (le_trans (le_iSup (fun t' => (⨅ s ∈ M.Q 1 t',
      ENNReal.ofReal (M.C 1 s t')) / ENNReal.ofReal (OPT t')) t)
      (le_iSup (fun m' => ⨆ t', (⨅ s ∈ M.Q m' t', ENNReal.ofReal (M.C m' s t')) /
        ENNReal.ofReal (OPT t')) 1))
    simp [hinf_eq, hOPT_eq]
  have hn2 : 2 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hα_pos : (0 : ℝ) < α := by linarith
  let m : ℕ := max 2 (2 * n - 3)
  have hm : max 2 (2 * n - 3) ≤ m := le_rfl
  have hn_le_m : n ≤ m := by omega
  obtain ⟨A, hA, hanon⟩ := hTIA m
  let base : ℝ := (((n : ℝ) - 1) * α + 1) * α
  have hbase_nn : 0 ≤ base := by positivity
  let d : Fin (n - 2) → ℝ≥0 := fun k => (base + (k.1 : ℝ) + 1).toNNReal
  have hd : IsDummyList α d := by
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ heq
      have h1 : (d k₁ : ℝ) = base + (k₁.1 : ℝ) + 1 := Real.coe_toNNReal _ (by positivity)
      have h2 : (d k₂ : ℝ) = base + (k₂.1 : ℝ) + 1 := Real.coe_toNNReal _ (by positivity)
      have hcoe : (d k₁ : ℝ) = (d k₂ : ℝ) := congrArg (fun x : ℝ≥0 => (x : ℝ)) heq
      have hnat : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hnat)
    · intro k
      have h1 : (d k : ℝ) = base + (k.1 : ℝ) + 1 := Real.coe_toNNReal _ (by positivity)
      have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      linarith
  obtain ⟨S, hS_card, hS_wb⟩ := ParetoIneff.claim_5 α hα M hM hPoA m hm A hA hanon d hd
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hS_card
  have hcompl_ne : (Finset.univ \ T).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hT_card]
    omega
  obtain ⟨j_last, hj_last_mem⟩ := hcompl_ne
  have hj_last_not : j_last ∉ T := (Finset.mem_sdiff.mp hj_last_mem).2
  let eT : Fin (n - 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let last : Fin n := ⟨n - 1, by omega⟩
  let slowOf : Fin (n - 1) → Fin n := fun k => ⟨k.1, by omega⟩
  have hlast_ne_slow : ∀ k : Fin (n - 1), last ≠ slowOf k := by
    intro k h
    have := congrArg (Fin.val : Fin n → ℕ) h
    simp only [slowOf, last] at this
    omega
  have hslow_inj : Function.Injective slowOf := by
    intro k₁ k₂ h
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  let vOf : (k : Fin (n - 1)) → {v : Fin n → ℝ≥0 // IsCanonical α d v last (slowOf k)} :=
    fun k => mkCanonical α d last (slowOf k) (hlast_ne_slow k)
  let Mbig : ℝ≥0 := (base + 1).toNNReal
  have hMbig_val : (Mbig : ℝ) = base + 1 := Real.coe_toNNReal _ (by positivity)
  let t : Fin n → Fin m → ℝ≥0 := fun i j =>
    if hj : j ∈ T then (vOf (eT.symm ⟨j, hj⟩)).1 i
    else if j = j_last then (if i = last then α.toNNReal else Mbig)
    else 0
  have hOPT_le : OPT t ≤ α := by
    let y : Fin m → Fin n := fun j =>
      if hj : j ∈ T then slowOf (eT.symm ⟨j, hj⟩)
      else last
    unfold OPT
    refine le_trans (ciInf_le (Finite.bddBelow_range _) y) ?_
    unfold MatousekLP.Scheduling.makespan
    apply ciSup_le
    intro i
    unfold MatousekLP.Scheduling.load
    by_cases hi : i = last
    · subst hi
      have hsum : ∑ j ∈ Finset.univ.filter (fun j => y j = last), costMatrix t last j = α := by
        rw [Finset.sum_eq_single j_last]
        · simp [costMatrix, t, hj_last_not, Real.coe_toNNReal α (by linarith)]
        · intro j hj hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hjT : j ∈ T
          · simp only [y, dif_pos hjT] at hj
            exact absurd hj.symm (hlast_ne_slow _)
          · simp [costMatrix, t, hjT, hne]
        · intro hnot
          exfalso
          apply hnot
          simp [y, hj_last_not]
      rw [hsum]
    · have hi_lt : i.1 < n - 1 := by
        have hlt := i.2
        have hne : i.1 ≠ n - 1 := fun h => hi (Fin.ext h)
        omega
      let k₀ : Fin (n - 1) := ⟨i.1, hi_lt⟩
      have hslow_k₀ : slowOf k₀ = i := Fin.ext rfl
      let j₀ : Fin m := (eT k₀).1
      have hj₀_T : j₀ ∈ T := (eT k₀).2
      have hsum : ∑ j ∈ Finset.univ.filter (fun j => y j = i), costMatrix t i j = α := by
        rw [Finset.sum_eq_single j₀]
        · simp only [costMatrix, t, dif_pos hj₀_T]
          have hsymm : eT.symm ⟨j₀, hj₀_T⟩ = k₀ := eT.symm_apply_apply k₀
          rw [hsymm, ← hslow_k₀]
          have hvs := (vOf k₀).2.2.2.1
          rw [hvs, Real.coe_toNNReal α (by linarith)]
        · intro j hj hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hjT : j ∈ T
          · simp only [y, dif_pos hjT] at hj
            rw [← hslow_k₀] at hj
            have hk_eq := hslow_inj hj
            have hjj₀ : (⟨j, hjT⟩ : T) = eT k₀ := by
              rw [← hk_eq, Equiv.apply_symm_apply]
            exact absurd (congrArg Subtype.val hjj₀) hne
          · simp only [y, dif_neg hjT] at hj
            exact absurd hj.symm hi
        · intro hnot
          exfalso
          apply hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, dif_pos hj₀_T]
          have hsymm : eT.symm ⟨j₀, hj₀_T⟩ = k₀ := eT.symm_apply_apply k₀
          rw [hsymm, hslow_k₀]
      rw [hsum]
  have hC_ge_all : ∀ s ∈ M.Q m t, ((n : ℝ) - 1) + α ≤ M.C m s t := by
    intro s hsQ
    have hs_comp := (ParetoIneff.footnote_10 M m A hA t s).mp hsQ
    have hlast_win : M.alloc m s j_last = last := by
      by_contra hne
      let w := M.alloc m s j_last
      have hw_ne : w ≠ last := hne
      have hC_ge : (Mbig : ℝ) ≤ M.C m s t := by
        unfold Mech.C MatousekLP.Scheduling.makespan
        refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) w)
        unfold MatousekLP.Scheduling.load
        have hj_mem : j_last ∈ Finset.univ.filter (fun j => M.alloc m s j = w) := by
          simp [w]
        have hle := Finset.single_le_sum (f := fun j => costMatrix t w j)
          (fun j _ => (t w j).2) hj_mem
        simpa [costMatrix, t, hj_last_not, hw_ne] using hle
      have hC_pos : 0 < M.C m s t := by linarith
      have hOPT_le_α : ENNReal.ofReal (OPT t) ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal hOPT_le
      have hPoA_ge : ENNReal.ofReal (((n : ℝ) - 1) * α + 1) < M.PoA := by
        have hlt_num : ENNReal.ofReal ((((n : ℝ) - 1) * α + 1) * α) < ENNReal.ofReal (M.C m s t) :=
          (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by dsimp [base] at hMbig_val; linarith)
        have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
        have hlt_div : ENNReal.ofReal (((n : ℝ) - 1) * α + 1) <
            ENNReal.ofReal (M.C m s t) / ENNReal.ofReal α := by
          rw [ENNReal.lt_div_iff_mul_lt (Or.inl hα_ne0) (Or.inl ENNReal.ofReal_ne_top)]
          rw [← ENNReal.ofReal_mul (by nlinarith)]
          exact hlt_num
        have hdiv_le : ENNReal.ofReal (M.C m s t) / ENNReal.ofReal α ≤
            (⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t)) / ENNReal.ofReal (OPT t) := by
          refine le_trans (ENNReal.div_le_div_left hOPT_le_α _) ?_
          exact ENNReal.div_le_div_right (le_biSup (fun s'' => ENNReal.ofReal (M.C m s'' t)) hsQ) _
        refine lt_of_lt_of_le hlt_div (le_trans hdiv_le ?_)
        unfold Mech.PoA
        exact le_trans (le_iSup (fun t' => (⨆ s'' ∈ M.Q m t', ENNReal.ofReal (M.C m s'' t')) /
          ENNReal.ofReal (OPT t')) t) (le_iSup (fun m' => ⨆ t', (⨆ s'' ∈ M.Q m' t',
          ENNReal.ofReal (M.C m' s'' t')) / ENNReal.ofReal (OPT t')) m)
      exact not_lt_of_gt hPoA hPoA_ge
    unfold Mech.C MatousekLP.Scheduling.makespan
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) last)
    unfold MatousekLP.Scheduling.load
    have hsub : insert j_last T ⊆ Finset.univ.filter (fun j => M.alloc m s j = last) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hj with rfl | hjT
      · exact hlast_win
      · rw [(hA s).1 j]
        have hwb := hS_wb j (hT_sub hjT)
        have hcol : col t j = (vOf (eT.symm ⟨j, hjT⟩)).1 := by
          ext i; simp only [col, t, dif_pos hjT]
        have hcan : IsCanonical α d (col t j) last (slowOf (eT.symm ⟨j, hjT⟩)) := by
          rw [hcol]; exact (vOf (eT.symm ⟨j, hjT⟩)).2
        exact hwb (col t j) last (slowOf (eT.symm ⟨j, hjT⟩)) hcan (col s j) (hs_comp j)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (t last j).2)
    rw [Finset.sum_insert hj_last_not] at hle
    have hj_last_val : costMatrix t last j_last = α := by
      simp [costMatrix, t, hj_last_not, Real.coe_toNNReal α (by linarith)]
    have hT_sum : ∑ j ∈ T, costMatrix t last j = (n : ℝ) - 1 := by
      have hterm : ∀ j ∈ T, costMatrix t last j = 1 := by
        intro j hj
        simp only [costMatrix, t, dif_pos hj]
        have hvf := (vOf (eT.symm ⟨j, hj⟩)).2.2.1
        simp [hvf]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hT_card, mul_one]
      have : 1 ≤ n := by omega
      simp [Nat.cast_sub this]
    change costMatrix t last j_last + ∑ j ∈ T, costMatrix t last j ≤
      ∑ j ∈ Finset.univ.filter (fun j => M.alloc m s j = last), costMatrix t last j at hle
    rw [hj_last_val, hT_sum] at hle
    linarith
  have hinf_ge : ENNReal.ofReal (((n : ℝ) - 1) + α) ≤
      ⨅ s ∈ M.Q m t, ENNReal.ofReal (M.C m s t) := by
    refine le_iInf fun s => le_iInf fun hsQ => ?_
    exact ENNReal.ofReal_le_ofReal (hC_ge_all s hsQ)
  have hOPT_le_α : ENNReal.ofReal (OPT t) ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal hOPT_le
  have hdiv_eq : ENNReal.ofReal (((n : ℝ) - 1) / α + 1) =
      ENNReal.ofReal (((n : ℝ) - 1) + α) / ENNReal.ofReal α := by
    have hmul : α * (((n : ℝ) - 1) / α + 1) = ((n : ℝ) - 1) + α := by field_simp
    have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
    rw [ENNReal.eq_div_iff hα_ne0 ENNReal.ofReal_ne_top]
    rw [← ENNReal.ofReal_mul (by positivity), hmul]
  rw [hdiv_eq]
  refine le_trans (ENNReal.div_le_div_left hOPT_le_α _) ?_
  refine le_trans (ENNReal.div_le_div_right hinf_ge _) ?_
  unfold Mech.PoS
  exact le_trans (le_iSup (fun t' => (⨅ s ∈ M.Q m t', ENNReal.ofReal (M.C m s t')) /
    ENNReal.ofReal (OPT t')) t) (le_iSup (fun m' => ⨆ t', (⨅ s ∈ M.Q m' t',
    ENNReal.ofReal (M.C m' s t')) / ENNReal.ofReal (OPT t')) m)
