-- Prove2me | solution 1 for DualTwoStageRO.inf_weighted_sum_eq_neg_inf_perspConj
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T18:46:09.048534+00:00
-- url     : https://prove2.me/submissions/8d1b02c7-1736-4655-ba4a-722ed003f9d7

import Mathlib
import Definitions.hex_92.hex_f8.Def_DualTwoStageRO_perspConj
import Theorems.hex_b2.hex_b9.Thm_DualTwoStageRO_lagrange_duality_refined_slater

open DualTwoStageRO Matrix

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_neg_iSup {ι : Sort*} (f : ι → EReal) :
    -(⨆ i, f i) = ⨅ i, -f i := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i => EReal.neg_le_neg_iff.mpr (le_iSup f i)
  · rw [← neg_neg (⨅ i, -f i), EReal.neg_le_neg_iff]
    refine iSup_le fun i => ?_
    rw [← neg_neg (f i), EReal.neg_le_neg_iff]
    exact iInf_le (fun j => -f j) i

private lemma ereal_neg_iInf {ι : Sort*} (f : ι → EReal) :
    -(⨅ i, f i) = ⨆ i, -f i := by
  have h := ereal_neg_iSup (fun i => -f i)
  simp only [neg_neg] at h
  rw [← h, neg_neg]

private lemma perspConj_ne_bot {n : ℕ} (g : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (t : ℝ) :
    perspConj g u t ≠ ⊥ := by
  unfold perspConj
  split_ifs with h1 h2
  · have hconj : ((-g 0 : ℝ) : EReal) ≤ conj g (t⁻¹ • u) := by
      unfold conj
      refine le_trans ?_ (le_iSup (fun y : Fin n → ℝ => (((t⁻¹ • u) ⬝ᵥ y - g y : ℝ) : EReal)) 0)
      simp
    have hmul : (t : EReal) * ((-g 0 : ℝ) : EReal) ≤ (t : EReal) * conj g (t⁻¹ • u) :=
      mul_le_mul_of_nonneg_left hconj (EReal.coe_nonneg.mpr (le_of_lt h1))
    rw [← EReal.coe_mul] at hmul
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hmul)
  · exact EReal.zero_ne_bot
  · exact top_ne_bot

private lemma ereal_neg_sum_of_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    -(∑ i ∈ s, f i) = ∑ i ∈ s, -f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nb : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
    have hs_nb : ∀ i ∈ s, f i ≠ ⊥ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nb : ∑ i ∈ s, f i ≠ ⊥ := by
      clear ih ha ha_nb hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact EReal.add_ne_bot_iff.mpr ⟨hs_nb b (Finset.mem_insert_self b t),
          iht (fun i hi => hs_nb i (Finset.mem_insert_of_mem hi))⟩
    rw [EReal.neg_add (Or.inl ha_nb) (Or.inr hsum_nb), sub_eq_add_neg, ih hs_nb]

private lemma iInf_mul_sub_dot_eq_neg_perspConj {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (u : Fin n → ℝ) :
    (⨅ y : Fin n → ℝ, ((t * g y - u ⬝ᵥ y : ℝ) : EReal)) = -perspConj g u t := by
  have hneg_iInf : (⨅ y : Fin n → ℝ, ((t * g y - u ⬝ᵥ y : ℝ) : EReal)) =
      -(⨆ y : Fin n → ℝ, ((u ⬝ᵥ y - t * g y : ℝ) : EReal)) := by
    have h1 : ∀ y : Fin n → ℝ, ((t * g y - u ⬝ᵥ y : ℝ) : EReal) = -((u ⬝ᵥ y - t * g y : ℝ) : EReal) := by
      intro y; rw [← EReal.coe_neg]; congr 1; ring
    simp_rw [h1]
    exact (ereal_neg_iSup _).symm
  rw [hneg_iInf]
  congr 1
  unfold perspConj
  rcases lt_or_eq_of_le ht with hpos | rfl
  · rw [if_pos hpos]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun y => ?_
      have heq : ((u ⬝ᵥ y - t * g y : ℝ) : EReal) =
          (t : EReal) * ((((t⁻¹ • u) ⬝ᵥ y - g y : ℝ) : EReal)) := by
        rw [← EReal.coe_mul]
        congr 1
        simp only [smul_dotProduct, smul_eq_mul]
        field_simp [ne_of_gt hpos]
      rw [heq]
      unfold conj
      exact mul_le_mul_of_nonneg_left
        (le_iSup (fun y' : Fin n → ℝ => (((t⁻¹ • u) ⬝ᵥ y' - g y' : ℝ) : EReal)) y)
        (EReal.coe_nonneg.mpr (le_of_lt hpos))
    · set C : EReal := ⨆ y : Fin n → ℝ, ((u ⬝ᵥ y - t * g y : ℝ) : EReal)
      have hC_gt_bot : ⊥ < C :=
        lt_of_lt_of_le (EReal.bot_lt_coe (u ⬝ᵥ 0 - t * g 0))
          (le_iSup (fun y : Fin n → ℝ => ((u ⬝ᵥ y - t * g y : ℝ) : EReal)) 0)
      cases hC : C with
      | top => exact le_top
      | bot => rw [hC] at hC_gt_bot; exact absurd hC_gt_bot (lt_irrefl _)
      | coe c =>
        have hconj_le : conj g (t⁻¹ • u) ≤ ((c / t : ℝ) : EReal) := by
          unfold conj
          refine iSup_le fun y => ?_
          rw [EReal.coe_le_coe_iff]
          have hy : ((u ⬝ᵥ y - t * g y : ℝ) : EReal) ≤ (c : EReal) := by
            rw [← hC]; exact le_iSup (fun y' : Fin n → ℝ => ((u ⬝ᵥ y' - t * g y' : ℝ) : EReal)) y
          rw [EReal.coe_le_coe_iff] at hy
          simp only [smul_dotProduct, smul_eq_mul]
          rw [le_div_iff₀ hpos]
          have : (t⁻¹ * (u ⬝ᵥ y) - g y) * t = u ⬝ᵥ y - t * g y := by
            field_simp [ne_of_gt hpos]
          linarith
        calc (t : EReal) * conj g (t⁻¹ • u)
            ≤ (t : EReal) * ((c / t : ℝ) : EReal) :=
              mul_le_mul_of_nonneg_left hconj_le (EReal.coe_nonneg.mpr (le_of_lt hpos))
          _ = (c : EReal) := by
              rw [← EReal.coe_mul, mul_div_cancel₀ _ (ne_of_gt hpos)]
  · rw [if_neg (lt_irrefl 0)]
    by_cases hu : u = 0
    · rw [if_pos ⟨rfl, hu⟩]
      subst hu
      simp
    · rw [if_neg (fun h => hu h.2)]
      have hex : ∃ j : Fin n, u j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu (funext hall)
      obtain ⟨j, hj⟩ := hex
      rw [eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
      cases x with
      | top => exact absurd hx (lt_irrefl _)
      | bot => exact bot_le
      | coe M =>
        let y : Fin n → ℝ := Pi.single j (M / u j)
        have hdot : u ⬝ᵥ y = M := by
          simp only [dotProduct, y]
          rw [Finset.sum_eq_single j]
          · simp [mul_div_cancel₀ _ hj]
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        refine le_trans ?_ (le_iSup (fun y' : Fin n → ℝ => ((u ⬝ᵥ y' - 0 * g y' : ℝ) : EReal)) y)
        simp [hdot]

private lemma iInf_sum_prod_eq_sum_iInf {n m : ℕ}
    (h : Fin (m + 1) → (Fin n → ℝ) → ℝ) (v : Fin (m + 1) → ℝ) (u : Fin (m + 1) → Fin n → ℝ) :
    (⨅ Y : Fin (m + 1) → Fin n → ℝ, ((∑ i, (v i * h i (Y i) - u i ⬝ᵥ Y i) : ℝ) : EReal)) =
      ∑ i : Fin (m + 1), ⨅ y : Fin n → ℝ, ((v i * h i y - u i ⬝ᵥ y : ℝ) : EReal) := by
  let a : Fin (m + 1) → EReal := fun i => ⨅ y : Fin n → ℝ, ((v i * h i y - u i ⬝ᵥ y : ℝ) : EReal)
  have ha_lt_top : ∀ i, a i < ⊤ := fun i =>
    lt_of_le_of_lt (iInf_le _ (0 : Fin n → ℝ)) (EReal.coe_lt_top _)
  refine le_antisymm ?_ ?_
  · by_cases hbot : ∃ i0 : Fin (m + 1), a i0 = ⊥
    · obtain ⟨i0, hi0⟩ := hbot
      have hLHS_bot : (⨅ Y : Fin (m + 1) → Fin n → ℝ,
          ((∑ i, (v i * h i (Y i) - u i ⬝ᵥ Y i) : ℝ) : EReal)) = ⊥ := by
        rw [eq_bot_iff]
        refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
        cases x with
        | bot => exact absurd hx (lt_irrefl _)
        | top => exact le_top
        | coe M =>
          let C : ℝ := ∑ i ∈ Finset.univ.erase i0, v i * h i 0
          have hlt : a i0 < ((M - C : ℝ) : EReal) := by
            rw [hi0]; exact EReal.bot_lt_coe _
          have hex : ∃ y0 : Fin n → ℝ, ((v i0 * h i0 y0 - u i0 ⬝ᵥ y0 : ℝ) : EReal) < ((M - C : ℝ) : EReal) := by
            by_contra hno
            push Not at hno
            exact not_lt_of_ge (le_iInf hno) hlt
          obtain ⟨y0, hy0⟩ := hex
          rw [EReal.coe_lt_coe_iff] at hy0
          let Y : Fin (m + 1) → Fin n → ℝ := fun i => if i = i0 then y0 else 0
          refine le_trans (iInf_le _ Y) ?_
          rw [EReal.coe_le_coe_iff]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have hrest : ∑ i ∈ Finset.univ.erase i0, (v i * h i (Y i) - u i ⬝ᵥ Y i) = C := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
            simp [Y, hne]
          rw [hrest]
          simp only [Y, if_pos rfl]
          linarith
      rw [hLHS_bot]
      exact bot_le
    · push Not at hbot
      have hcoe : ∀ i, ∃ r : ℝ, a i = (r : EReal) := by
        intro i
        cases ha : a i with
        | bot => exact absurd ha (hbot i)
        | top => exact absurd ha (ne_of_lt (ha_lt_top i))
        | coe r => exact ⟨r, rfl⟩
      choose r hr using hcoe
      have hsum_r : ∑ i : Fin (m + 1), a i = ((∑ i, r i : ℝ) : EReal) := by
        rw [ereal_coe_sum]
        exact Finset.sum_congr rfl fun i _ => hr i
      rw [hsum_r]
      have h_eps : ∀ ε : ℝ, 0 < ε →
          (⨅ Y : Fin (m + 1) → Fin n → ℝ, ((∑ i, (v i * h i (Y i) - u i ⬝ᵥ Y i) : ℝ) : EReal)) ≤
            ((∑ i, r i + ε : ℝ) : EReal) := by
        intro ε hε
        have hpick : ∀ i : Fin (m + 1), ∃ y : Fin n → ℝ,
            v i * h i y - u i ⬝ᵥ y < r i + ε / ((m + 1 : ℕ) : ℝ) := by
          intro i
          have hlt : a i < ((r i + ε / ((m + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
            rw [hr i, EReal.coe_lt_coe_iff]
            have : 0 < ε / ((m + 1 : ℕ) : ℝ) := by positivity
            linarith
          have hex : ∃ y : Fin n → ℝ,
              ((v i * h i y - u i ⬝ᵥ y : ℝ) : EReal) < ((r i + ε / ((m + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
            by_contra hno
            push Not at hno
            exact not_lt_of_ge (le_iInf hno) hlt
          obtain ⟨y, hy⟩ := hex
          exact ⟨y, EReal.coe_lt_coe_iff.mp hy⟩
        choose Y hY using hpick
        refine le_trans (iInf_le _ Y) ?_
        rw [EReal.coe_le_coe_iff]
        have hsum_lt : ∑ i : Fin (m + 1), (v i * h i (Y i) - u i ⬝ᵥ Y i) <
            ∑ i : Fin (m + 1), (r i + ε / ((m + 1 : ℕ) : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hY i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at hsum_lt
        exact le_of_lt hsum_lt
      by_contra hnot
      set LHS : EReal := ⨅ Y : Fin (m + 1) → Fin n → ℝ, ((∑ i, (v i * h i (Y i) - u i ⬝ᵥ Y i) : ℝ) : EReal)
      have hgt : ((∑ i, r i : ℝ) : EReal) < LHS := lt_of_not_ge hnot
      cases hL : LHS with
      | bot => rw [hL] at hgt; exact not_lt_of_ge bot_le hgt
      | top =>
        have := h_eps 1 zero_lt_one
        rw [hL] at this
        exact not_le_of_gt (EReal.coe_lt_top _) this
      | coe L0 =>
        rw [hL, EReal.coe_lt_coe_iff] at hgt
        have := h_eps ((L0 - ∑ i, r i) / 2) (by linarith)
        rw [hL, EReal.coe_le_coe_iff] at this
        linarith
  · refine le_iInf fun Y => ?_
    rw [ereal_coe_sum]
    exact Finset.sum_le_sum fun i _ => iInf_le _ (Y i)

theorem solution {n m : ℕ} (h : Fin (m + 1) → (Fin n → ℝ) → ℝ)
    (hh : ∀ i, ConvexOn ℝ Set.univ (h i)) (v : Fin (m + 1) → ℝ) (hv : 0 ≤ v)
    (s : Fin n → ℝ) :
    (⨅ y : Fin n → ℝ, ((∑ i, v i * h i y - s ⬝ᵥ y : ℝ) : EReal)) =
      -⨅ u ∈ {u : Fin (m + 1) → Fin n → ℝ | ∑ i, u i = s}, ∑ i, perspConj (h i) (u i) (v i) := by
  let unpack : (Fin ((m + 1) * n) → ℝ) → (Fin (m + 1) → Fin n → ℝ) :=
    fun Y i j => Y (finProdFinEquiv (i, j))
  let pack : (Fin (m + 1) → Fin n → ℝ) → (Fin ((m + 1) * n) → ℝ) :=
    fun Z k => Z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hunpack_pack : ∀ Z, unpack (pack Z) = Z := by
    intro Z; ext i j; dsimp [unpack, pack]
    rw [Equiv.symm_apply_apply]
  have hpack_unpack : ∀ Y, pack (unpack Y) = Y := by
    intro Y; ext k; dsimp [unpack, pack]
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  let φ : (Fin ((m + 1) * n) → ℝ) → ℝ :=
    fun Y => ∑ i : Fin (m + 1), v i * h i (unpack Y i) - s ⬝ᵥ unpack Y 0
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    have hsum_conv : ConvexOn ℝ Set.univ (fun Y : Fin ((m + 1) * n) → ℝ =>
        ∑ i : Fin (m + 1), v i * h i (unpack Y i)) := by
      refine ⟨convex_univ, fun Y1 _ Y2 _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcomp : unpack (a • Y1 + b • Y2) i = a • unpack Y1 i + b • unpack Y2 i := by
        ext j; simp [unpack]
      rw [hcomp]
      have hci := (hh i).2 (Set.mem_univ (unpack Y1 i)) (Set.mem_univ (unpack Y2 i)) ha hb hab
      simp only [smul_eq_mul] at hci
      have hvi : 0 ≤ v i := hv i
      nlinarith
    have hneg_lin : ConvexOn ℝ Set.univ (fun Y : Fin ((m + 1) * n) → ℝ => -(s ⬝ᵥ unpack Y 0)) := by
      refine ⟨convex_univ, fun Y1 _ Y2 _ a b ha hb hab => ?_⟩
      dsimp only
      have hcomp : unpack (a • Y1 + b • Y2) 0 = a • unpack Y1 0 + b • unpack Y2 0 := by
        ext j; simp [unpack]
      rw [hcomp, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      linarith
    have heq : φ = fun Y => (∑ i : Fin (m + 1), v i * h i (unpack Y i)) + (-(s ⬝ᵥ unpack Y 0)) := by
      ext Y; dsimp [φ]; ring
    rw [heq]
    exact hsum_conv.add hneg_lin
  let E : Matrix (Fin (m * n)) (Fin ((m + 1) * n)) ℝ := fun row col =>
    let ij := finProdFinEquiv.symm row
    (if col = finProdFinEquiv (ij.1.succ, ij.2) then (1 : ℝ) else 0) -
    (if col = finProdFinEquiv (0, ij.2) then (1 : ℝ) else 0)
  have hmulVec_E : ∀ (Y : Fin ((m + 1) * n) → ℝ) (i : Fin m) (j : Fin n),
      (E *ᵥ Y) (finProdFinEquiv (i, j)) = unpack Y i.succ j - unpack Y 0 j := by
    intro Y i j
    simp only [Matrix.mulVec, dotProduct, E, Equiv.symm_apply_apply, sub_mul,
      Finset.sum_sub_distrib]
    have h1 : ∑ col : Fin ((m + 1) * n),
        (if col = finProdFinEquiv (i.succ, j) then (1 : ℝ) else 0) * Y col =
        Y (finProdFinEquiv (i.succ, j)) := by
      rw [Finset.sum_eq_single (finProdFinEquiv (i.succ, j))]
      · simp
      · intro col _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : ∑ col : Fin ((m + 1) * n),
        (if col = finProdFinEquiv (0, j) then (1 : ℝ) else 0) * Y col =
        Y (finProdFinEquiv (0, j)) := by
      rw [Finset.sum_eq_single (finProdFinEquiv (0, j))]
      · simp
      · intro col _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2]
  have hE_zero : E *ᵥ (0 : Fin ((m + 1) * n) → ℝ) = 0 := Matrix.mulVec_zero E
  let h0 : Fin 0 → (Fin ((m + 1) * n) → ℝ) → ℝ := fun i => Fin.elim0 i
  have hM1 := DualTwoStageRO.lagrange_duality_refined_slater
    φ h0 E 0 hφ_conv (fun i => Fin.elim0 i) 0
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hE_zero
  have hLHS :
      (⨅ Y ∈ {Y : Fin ((m + 1) * n) → ℝ | (∀ i : Fin 0, h0 i Y ≤ 0) ∧ E *ᵥ Y = 0},
        (φ Y : EReal)) =
      ⨅ y : Fin n → ℝ, ((∑ i, v i * h i y - s ⬝ᵥ y : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun y => ?_
      let Y : Fin ((m + 1) * n) → ℝ := pack (fun _ => y)
      have hEY : E *ᵥ Y = 0 := by
        ext row
        obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective row
        rw [hmulVec_E Y i j]
        simp [Y, hunpack_pack]
      refine le_trans (iInf₂_le Y ⟨fun i => Fin.elim0 i, hEY⟩) ?_
      simp [φ, Y, hunpack_pack]
    · refine le_iInf₂ fun Y hY => ?_
      have hall : ∀ i : Fin (m + 1), unpack Y i = unpack Y 0 := by
        intro i
        refine Fin.cases rfl (fun i' => ?_) i
        ext j
        have hrow := congr_fun hY.2 (finProdFinEquiv (i', j))
        rw [hmulVec_E Y i' j] at hrow
        simp only [Pi.zero_apply] at hrow
        linarith
      refine le_trans (iInf_le _ (unpack Y 0)) ?_
      simp only [φ, hall]
      exact le_rfl
  rw [hLHS] at hM1
  have hRHS_M1 :
      (⨆ μ ∈ {μ : Fin 0 → ℝ | 0 ≤ μ}, ⨆ w : Fin (m * n) → ℝ, ⨅ Y : Fin ((m + 1) * n) → ℝ,
        ((φ Y + ∑ i : Fin 0, μ i * h0 i Y + w ⬝ᵥ (E *ᵥ Y - 0) : ℝ) : EReal)) =
      ⨆ w : Fin (m * n) → ℝ, ⨅ Y : Fin ((m + 1) * n) → ℝ,
        ((φ Y + w ⬝ᵥ (E *ᵥ Y) : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ _ => iSup_le fun w => ?_
      refine le_trans ?_ (le_iSup _ w)
      simp
    · refine iSup_le fun w => ?_
      refine le_trans ?_ (le_iSup₂_of_le (0 : Fin 0 → ℝ) (fun i => Fin.elim0 i) (le_iSup_of_le w le_rfl))
      simp
  rw [hRHS_M1] at hM1
  rw [hM1]
  have hW_to_u : ∀ (w : Fin (m * n) → ℝ),
      let u : Fin (m + 1) → Fin n → ℝ :=
        Fin.cons (s + fun j => ∑ i : Fin m, w (finProdFinEquiv (i, j)))
          (fun i j => -w (finProdFinEquiv (i, j)))
      (∑ i, u i = s) ∧
      (∀ Y : Fin ((m + 1) * n) → ℝ,
        φ Y + w ⬝ᵥ (E *ᵥ Y) = ∑ i : Fin (m + 1), (v i * h i (unpack Y i) - u i ⬝ᵥ unpack Y i)) := by
    intro w u
    constructor
    · ext j
      rw [Finset.sum_apply, Fin.sum_univ_succ]
      simp only [u, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Finset.sum_neg_distrib]
      ring
    · intro Y
      have hwE : w ⬝ᵥ (E *ᵥ Y) =
          ∑ i : Fin m, ∑ j : Fin n, w (finProdFinEquiv (i, j)) * (unpack Y i.succ j - unpack Y 0 j) := by
        simp only [dotProduct]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hmulVec_E Y i j]
      rw [hwE]
      dsimp [φ]
      rw [Finset.sum_sub_distrib]
      have hdot : ∑ i : Fin (m + 1), u i ⬝ᵥ unpack Y i =
          s ⬝ᵥ unpack Y 0 -
            ∑ i : Fin m, ∑ j : Fin n, w (finProdFinEquiv (i, j)) * (unpack Y i.succ j - unpack Y 0 j) := by
        rw [Fin.sum_univ_succ]
        simp only [u, Fin.cons_zero, Fin.cons_succ, dotProduct, Pi.add_apply, add_mul,
          Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
        have h1 : ∑ j : Fin n, (∑ i : Fin m, w (finProdFinEquiv (i, j))) * unpack Y 0 j =
            ∑ i : Fin m, ∑ j : Fin n, w (finProdFinEquiv (i, j)) * unpack Y 0 j := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
        rw [h1]
        have h2 : ∑ i : Fin m, ∑ j : Fin n, w (finProdFinEquiv (i, j)) * (unpack Y i.succ j - unpack Y 0 j) =
            (∑ i : Fin m, ∑ j : Fin n, w (finProdFinEquiv (i, j)) * unpack Y i.succ j) -
            (∑ i : Fin m, ∑ j : Fin n, w (finProdFinEquiv (i, j)) * unpack Y 0 j) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [h2]
        ring
      linarith
  have hsup_eq :
      (⨆ w : Fin (m * n) → ℝ, ⨅ Y : Fin ((m + 1) * n) → ℝ,
        ((φ Y + w ⬝ᵥ (E *ᵥ Y) : ℝ) : EReal)) =
      ⨆ u ∈ {u : Fin (m + 1) → Fin n → ℝ | ∑ i, u i = s},
        ⨅ Z : Fin (m + 1) → Fin n → ℝ,
          ((∑ i, (v i * h i (Z i) - u i ⬝ᵥ Z i) : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun w => ?_
      let u : Fin (m + 1) → Fin n → ℝ :=
        Fin.cons (s + fun j => ∑ i : Fin m, w (finProdFinEquiv (i, j)))
          (fun i j => -w (finProdFinEquiv (i, j)))
      have hwu := hW_to_u w
      refine le_trans ?_ (le_iSup₂_of_le u hwu.1 le_rfl)
      refine le_iInf fun Z => ?_
      refine le_trans (iInf_le _ (pack Z)) ?_
      rw [hwu.2 (pack Z), hunpack_pack Z]
    · refine iSup₂_le fun u hu => ?_
      let w : Fin (m * n) → ℝ := fun k =>
        -(u ((finProdFinEquiv (m := m) (n := n)).symm k).1.succ
          ((finProdFinEquiv (m := m) (n := n)).symm k).2)
      have hwu := hW_to_u w
      have hu_eq : Fin.cons (s + fun j => ∑ i : Fin m, w (finProdFinEquiv (i, j)))
          (fun i j => -w (finProdFinEquiv (i, j))) = u := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Fin.cons_zero, Pi.add_apply, w, Equiv.symm_apply_apply, Finset.sum_neg_distrib]
          have hsumj := congr_fun hu j
          rw [Finset.sum_apply, Fin.sum_univ_succ] at hsumj
          linarith
        · simp only [Fin.cons_succ, w, Equiv.symm_apply_apply, neg_neg]
      refine le_trans ?_ (le_iSup _ w)
      refine le_iInf fun Y => ?_
      refine le_trans (iInf_le _ (unpack Y)) ?_
      have hY := hwu.2 Y
      rw [hu_eq] at hY
      rw [hY]
  rw [hsup_eq]
  have hinner : ∀ u : Fin (m + 1) → Fin n → ℝ,
      (⨅ Z : Fin (m + 1) → Fin n → ℝ, ((∑ i, (v i * h i (Z i) - u i ⬝ᵥ Z i) : ℝ) : EReal)) =
      -(∑ i : Fin (m + 1), perspConj (h i) (u i) (v i)) := by
    intro u
    rw [iInf_sum_prod_eq_sum_iInf h v u]
    simp_rw [iInf_mul_sub_dot_eq_neg_perspConj (h _) (hv _) (u _)]
    rw [← ereal_neg_sum_of_ne_bot Finset.univ (fun i => perspConj (h i) (u i) (v i))
      (fun i _ => perspConj_ne_bot (h i) (u i) (v i))]
  simp_rw [hinner]
  rw [ereal_neg_iInf]
  refine iSup_congr fun u => ?_
  rw [ereal_neg_iInf]
