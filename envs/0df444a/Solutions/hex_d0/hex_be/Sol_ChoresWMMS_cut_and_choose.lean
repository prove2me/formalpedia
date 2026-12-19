-- Prove2me | solution 1 for ChoresWMMS.cut_and_choose
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:16:29.764667+00:00
-- url     : https://prove2.me/submissions/75319aca-e192-4772-9fe9-2d2a91212113

import Theorems.hex_49.hex_37.Thm_ChoresWMMS_wmms_relaxes_prop

open ChoresWMMS Finset

theorem solution {M : Type} [Fintype M] [DecidableEq M] (I : ChoresWMMS.Instance (Fin 2) M)
    (hV : I.Valid) (hw : I.w 0 = I.w 1) :
    ∃ A : M → Fin 2, IsApproxWMMS I 1 A := by
  have hw0 := hV.1 0
  -- proportional lower bound on WMMS, via rescaling to normalized weights
  have hprop : ∀ i, I.cost i univ / 2 ≤ WMMS I i := by
    intro i
    set c : ℝ := 1 / (2 * I.w 0) with hc
    have hcpos : 0 < c := by positivity
    set J : ChoresWMMS.Instance (Fin 2) M := ⟨fun j => c * I.w j, I.v⟩ with hJ
    have hJV : J.Valid := ⟨fun j => mul_pos hcpos (hV.1 j), hV.2⟩
    have hJN : J.Normalized := by
      unfold Instance.Normalized
      simp only [hJ, Fin.sum_univ_two, ← hw, hc]
      field_simp; ring
    have h1 := (wmms_relaxes_prop J hJV).1 hJN i
    have h4 := (wmms_relaxes_prop I hV).2.2.2 c hcpos i
    have hwi : I.w i = I.w 0 := by fin_cases i <;> simp [hw]
    have hJw : J.w i = 1 / 2 := by
      show c * I.w i = 1 / 2
      rw [hwi, hc]; field_simp
    have hcost : J.cost i univ = I.cost i univ := rfl
    rw [hJw, hcost] at h1
    rw [← h4]
    linarith
  -- a WMMS-defining partition for agent 0
  obtain ⟨B, _, hB0⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → Fin 2))
    (fun A => unfairness I 0 A)
  have hdef : ∀ j, I.cost 0 (bundle B j) ≤ WMMS I 0 := by
    intro j
    have h : I.cost 0 (bundle B j) / I.w j ≤ unfairness I 0 B := by
      unfold unfairness
      exact Finset.le_sup' (fun j => I.cost 0 (bundle B j) / I.w j) (mem_univ j)
    have hW : WMMS I 0 = I.w 0 * unfairness I 0 B := by unfold WMMS; rw [hB0]
    have hwj : I.w j = I.w 0 := by fin_cases j <;> simp [hw]
    rw [hwj, div_le_iff₀ hw0] at h
    rw [hW]; linarith
  have htot : ∀ i (A : M → Fin 2), I.cost i (bundle A 0) + I.cost i (bundle A 1) = I.cost i univ := by
    intro i A
    unfold Instance.cost bundle
    rw [← Fin.sum_univ_two (fun j => ∑ e ∈ univ.filter (fun e => A e = j), I.v i e)]
    exact Finset.sum_fiberwise univ A _
  -- swapped partition
  set σ : Fin 2 → Fin 2 := fun j => if j = 0 then 1 else 0 with hσ
  have hswap : ∀ k, bundle (σ ∘ B) k = bundle B (σ k) := by
    intro k
    unfold bundle
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp, hσ]
    fin_cases k <;> rcases (show B e = 0 ∨ B e = 1 by omega) with h | h <;> simp [h]
  -- agent 1 chooses the cheaper bundle, agent 0 gets the other
  by_cases hle : I.cost 1 (bundle B 0) ≤ I.cost 1 (bundle B 1)
  · refine ⟨σ ∘ B, fun i => ?_⟩
    rw [one_mul, hswap]
    fin_cases i
    · simpa [hσ] using hdef 1
    · have := htot 1 B
      have := hprop 1
      simp only [hσ]
      simp
      linarith
  · refine ⟨B, fun i => ?_⟩
    rw [one_mul]
    fin_cases i
    · exact hdef 0
    · have := htot 1 B
      have := hprop 1
      simp only [Fin.mk_one, Fin.isValue]
      linarith
