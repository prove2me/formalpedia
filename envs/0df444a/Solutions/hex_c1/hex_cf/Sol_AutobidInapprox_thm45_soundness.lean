-- Prove2me | solution 1 for AutobidInapprox.thm45_soundness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:48:21.330728+00:00
-- url     : https://prove2.me/submissions/ef70b503-1398-4346-becc-c85c083482b7

import Mathlib
import Definitions.hex_6f.hex_f3.Def_AutobidInapprox_CspInstance
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_e7.hex_67.Thm_AutobidInapprox_csp_restrict_seq
import Theorems.hex_24.hex_cf.Thm_AutobidInapprox_corollary_4_4
import Theorems.hex_d5.hex_40.Thm_AutobidInapprox_seq_revenue_le_welfare
import Theorems.hex_bb.hex_be.Thm_AutobidInapprox_clause_item_round
import Theorems.hex_5c.hex_ff.Thm_AutobidInapprox_sound_round_clauses
import Theorems.hex_b2.hex_79.Thm_AutobidInapprox_sound_rounds_average

noncomputable section
open Classical
open AutobidInapprox

namespace T45S

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

theorem ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

variable (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (cl : ι → Finset (Fin d × L))
  (η M K ε : ℝ)

theorem v_ll (p : Fin d × L) (q : Fin d × Option L) :
    (cspInstance d L ι cl η M K ε).val (Sum.inl p) (Sum.inl q) = (labelGadgets d L η M K).val p q :=
  rfl

theorem v_rl (c : ι) (q : Fin d × Option L) :
    (cspInstance d L ι cl η M K ε).val (Sum.inr c) (Sum.inl q) = 0 := rfl

theorem v_lr (p : Fin d × L) (c : ι) :
    (cspInstance d L ι cl η M K ε).val (Sum.inl p) (Sum.inr c) = if p ∈ cl c then 1 / M else 0 :=
  rfl

theorem v_rr (c c' : ι) :
    (cspInstance d L ι cl η M K ε).val (Sum.inr c) (Sum.inr c') = if c = c' then 1 + ε else 0 := rfl

theorem ho_restrict (m : (Fin d × L) ⊕ ι → ℝ) (p : Fin d × L) (q : Fin d × Option L) :
    (cspInstance d L ι cl η M K ε).highestOther m (Sum.inl p) (Sum.inl q) =
      (labelGadgets d L η M K).highestOther (fun p => m (Sum.inl p)) p q := by
  apply le_antisymm
  · apply ho_le _ _ _ _ (ho_nonneg _ _ _ _)
    rintro (p' | c) hne
    · have hp : p' ≠ p := fun h => hne (by rw [h])
      have := bid_le_ho (labelGadgets d L η M K) (fun p => m (Sum.inl p)) hp q
      simpa [Instance.bid, v_ll] using this
    · simp only [Instance.bid, v_rl, mul_zero]
      exact ho_nonneg _ _ _ _
  · apply ho_le _ _ _ _ (ho_nonneg _ _ _ _)
    intro p' hp
    have hne : (Sum.inl p' : (Fin d × L) ⊕ ι) ≠ Sum.inl p := fun h => hp (Sum.inl_injective h)
    have := bid_le_ho (cspInstance d L ι cl η M K ε) m hne (Sum.inl q)
    simpa [Instance.bid, v_ll] using this

/-- The largest value any label puts on a gadget item. -/
def itemCap (q : Fin d × Option L) : ℝ := Option.elim q.2 (η * K) (fun _ => η * M)

theorem lg_val_le (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (p : Fin d × L) (q : Fin d × Option L) :
    (labelGadgets d L η M K).val p q ≤ itemCap d L η M K q := by
  obtain ⟨i, j⟩ := q
  simp only [labelGadgets, labelGadget, itemCap]
  cases j with
  | none =>
    split_ifs <;> simp <;> positivity
  | some σ =>
    simp only [Option.elim]
    split_ifs <;> nlinarith

theorem lg_round_welfare (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M)
    (xx : Fin d × L → Fin d × Option L → ℝ)
    (hx0 : ∀ p q, 0 ≤ xx p q) (hcol : ∀ q, ∑ p, xx p q = 1) :
    ∑ p, ∑ q, xx p q * (labelGadgets d L η M K).val p q ≤
      η * (d * (Fintype.card L * M + K)) := by
  rw [Finset.sum_comm]
  calc ∑ q, ∑ p, xx p q * (labelGadgets d L η M K).val p q
      ≤ ∑ q, itemCap d L η M K q := by
        apply Finset.sum_le_sum
        intro q _
        calc ∑ p, xx p q * (labelGadgets d L η M K).val p q
            ≤ ∑ p, xx p q * itemCap d L η M K q :=
              Finset.sum_le_sum (fun p _ =>
                mul_le_mul_of_nonneg_left (lg_val_le d L η M K hη hK hM p q) (hx0 p q))
          _ = itemCap d L η M K q := by rw [← Finset.sum_mul, hcol q, one_mul]
    _ = η * (d * (Fintype.card L * M + K)) := by
        rw [Fintype.sum_prod_type]
        simp only [itemCap, Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

theorem avg_const (T : ℕ) (hT : 1 ≤ T) (c : ℝ) :
    (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, c = c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : ((T + 1 - 1 : ℕ) : ℝ) = T := by simp
  rw [this]
  have hT' : (T : ℝ) ≠ 0 := by positivity
  field_simp

end T45S

open T45S in
theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε β lam : ℝ) (hη : 0 < η) (hK : 0 < K) (hM : 1 ≤ M)
    (hε : 0 < ε) (hlam : 1 < lam) (hθ : lam * M * Fintype.card L / K < 1) (hβ : β ≤ η * M)
    (T : ℕ) (m : ℕ → (Fin d × L) ⊕ ι → ℝ)
    (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ)
    (hseq : (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x) :
    ∃ z : Fin d → L, (cspInstance d L ι cl η M K ε).seqRevenue T m x ≤
      η * (d * (Fintype.card L * M + K)) + d * Fintype.card L * β +
        2 * d * Fintype.card ι / lam + 2 * Fintype.card ι / M +
        ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) := by
  have hM0 : 0 < M := by linarith
  obtain ⟨hz1, hz2, hGseq⟩ := csp_restrict_seq d L ι cl η M K ε β hη hK hM hε T m x hseq
  obtain ⟨hT, hauc, _⟩ := hseq
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set I := cspInstance d L ι cl η M K ε with hI
  set G := labelGadgets d L η M K with hG
  set mG : ℕ → Fin d × L → ℝ := fun t p => m t (Sum.inl p) with hmG
  set xG : ℕ → Fin d × L → Fin d × Option L → ℝ := fun t p q => x t (Sum.inl p) (Sum.inl q)
    with hxG
  set CR : ℕ → ι → ℝ :=
    fun t c => ∑ i, x t i (Sum.inr c) * I.highestOther (m t) i (Sum.inr c) with hCR
  set GR : ℕ → ℝ := fun t => ∑ p, ∑ q, xG t p q * G.highestOther (mG t) p q with hGR
  set nC : ℝ := (Fintype.card ι : ℝ) with hnC
  -- Step 1: split the revenue of every round into gadget and clause parts
  have hsplit : ∀ t ∈ Finset.Icc 1 T,
      ∑ i, ∑ j, x t i j * I.highestOther (m t) i j = GR t + ∑ c, CR t c := by
    intro t ht
    have e1 : ∀ i, ∑ j, x t i j * I.highestOther (m t) i j =
        ∑ q, x t i (Sum.inl q) * I.highestOther (m t) i (Sum.inl q) +
          ∑ c, x t i (Sum.inr c) * I.highestOther (m t) i (Sum.inr c) :=
      fun i => Fintype.sum_sum_type _
    have e2 : ∑ i, ∑ c, x t i (Sum.inr c) * I.highestOther (m t) i (Sum.inr c) =
        ∑ c, CR t c := Finset.sum_comm
    have e3 : ∑ i, ∑ q, x t i (Sum.inl q) * I.highestOther (m t) i (Sum.inl q) = GR t := by
      rw [Fintype.sum_sum_type]
      simp only [hz1 t ht, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      rw [hI, ho_restrict]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib, e2, e3]
  -- Step 2: the gadget part is at most η d(|Σ|M + K) + d|Σ|β on average
  have hGpart : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, GR t ≤
      η * (d * (Fintype.card L * M + K)) + d * Fintype.card L * β := by
    have h1 := seq_revenue_le_welfare G T β mG xG hGseq
    have h2 : G.seqWelfare T xG ≤ η * (d * (Fintype.card L * M + K)) := by
      unfold Instance.seqWelfare
      calc (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ p, ∑ q, xG t p q * G.val p q
          ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, η * (d * (Fintype.card L * M + K)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro t ht
            obtain ⟨_, hx, _, hcol⟩ := hGseq.2.1 t ht
            exact lg_round_welfare d L η M K hη.le hK.le hM (xG t) (fun p q => (hx p q).1) hcol
        _ = _ := avg_const T hT _
    have hcard : (Fintype.card (Fin d × L) : ℝ) = d * Fintype.card L := by
      simp [Fintype.card_prod]
    have : G.seqRevenue T mG xG = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, GR t := rfl
    rw [← this]
    rw [hcard] at h1
    linarith
  -- Step 3: per clause item, revenue ≤ 1, and ≤ 2/M unless an active label reaches 2
  have hclause : ∀ t ∈ Finset.Icc 1 T, ∀ c, CR t c ≤ 1 ∧
      CR t c ≤ (if ∃ p ∈ cl c, 2 ≤ m t (Sum.inl p) then 1 else 0) + 2 / M := by
    intro t ht c
    obtain ⟨hm, hx, htop, hcol⟩ := hauc t ht
    set A : Finset ((Fin d × L) ⊕ ι) := (cl c).map ⟨Sum.inl, Sum.inl_injective⟩ with hA
    have hcir := clause_item_round I (Sum.inr c) (Sum.inr c) A ε hε hM
      (by rw [hI, v_rr]; simp) (by simp [hA])
      (by
        intro a ha
        rw [hA, Finset.mem_map] at ha
        obtain ⟨p, hp, rfl⟩ := ha
        show (if p ∈ cl c then 1 / M else 0) = 1 / M
        rw [if_pos hp])
      (by
        rintro (p | c') hne hnA
        · have hp : p ∉ cl c := fun hp => hnA (by rw [hA, Finset.mem_map]; exact ⟨p, hp, rfl⟩)
          show (if p ∈ cl c then 1 / M else 0) = 0
          rw [if_neg hp]
        · have hc : c' ≠ c := fun h => hne (by rw [h])
          show (if c' = c then 1 + ε else 0) = 0
          rw [if_neg hc])
      (m t) hm (fun i => x t i (Sum.inr c)) (fun i => (hx i _).1) (fun i h => htop i _ h)
      (hcol _)
    obtain ⟨_, _, h1, h2⟩ := hcir
    refine ⟨h1, ?_⟩
    split_ifs with hex
    · have : (0 : ℝ) ≤ 2 / M := by positivity
      linarith
    · have hall : ∀ a ∈ A, m t a < 2 := by
        intro a ha
        rw [hA, Finset.mem_map] at ha
        obtain ⟨p, hp, rfl⟩ := ha
        push_neg at hex
        exact hex p hp
      have := h2 hall
      have hIM : I.M = M := rfl
      rw [hIM] at this
      linarith
  -- Step 4: sound rounds (Corollary 4.4) and their hit clauses (≤ OPT)
  set θ : ℝ := lam * M * Fintype.card L / K + 1 with hθdef
  set Ts := (Finset.Icc 1 T).filter (fun t => ∀ i : Fin d,
    secondHighest (fun σ => mG t (i, σ)) ≤ lam * M * Fintype.card L / K + 1) with hTsdef
  have hcor : (T : ℝ) * (1 - 2 * d / lam) ≤ (Ts.card : ℝ) :=
    corollary_4_4 (L := L) d η M K hη hM hK T β mG xG hGseq lam hlam hβ
  have hTsT : Ts.card ≤ T := by
    calc Ts.card ≤ (Finset.Icc 1 T).card := Finset.card_filter_le _ _
      _ = T := by simp
  set satc : (Fin d → L) → ℕ :=
    fun z => (Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card with hsatc
  obtain ⟨zs, _, hzs⟩ := Finset.exists_max_image Finset.univ satc Finset.univ_nonempty
  set hit : ℕ → ℝ := fun t =>
    ((Finset.univ.filter (fun c => ∃ p ∈ cl c, 2 ≤ m t (Sum.inl p))).card : ℝ) with hhit
  have hhitOPT : ∀ t ∈ Ts, hit t ≤ (satc zs : ℝ) := by
    intro t ht
    rw [hTsdef, Finset.mem_filter] at ht
    have hsound : ∀ (i : Fin d) (σ σ' : L), σ ≠ σ' →
        min (m t (Sum.inl (i, σ))) (m t (Sum.inl (i, σ'))) ≤ 1 + lam * M * Fintype.card L / K := by
      intro i σ σ' hne
      have h1 := ht.2 i
      have h2 : min (m t (Sum.inl (i, σ))) (m t (Sum.inl (i, σ'))) ≤
          secondHighest (fun σ => mG t (i, σ)) :=
        (Finset.le_fold_max _).2 (Or.inr ⟨(σ, σ'), by simp [Finset.mem_offDiag, hne], le_rfl⟩)
      linarith
    obtain ⟨z, hz⟩ := sound_round_clauses cl (fun i σ => m t (Sum.inl (i, σ)))
      (lam * M * Fintype.card L / K) hθ hsound
    have h3 : (Finset.univ.filter (fun c => ∃ p ∈ cl c, 2 ≤ m t (Sum.inl p))).card ≤ satc zs :=
      le_trans hz (hzs z (Finset.mem_univ _))
    show ((Finset.univ.filter (fun c => ∃ p ∈ cl c, 2 ≤ m t (Sum.inl p))).card : ℝ) ≤
      (satc zs : ℝ)
    exact_mod_cast h3
  -- Step 5: combine
  have hclauseSum : ∀ t ∈ Finset.Icc 1 T, ∑ c, CR t c ≤ nC ∧
      ∑ c, CR t c ≤ hit t + nC * (2 / M) := by
    intro t ht
    constructor
    · calc ∑ c, CR t c ≤ ∑ _c : ι, (1 : ℝ) := Finset.sum_le_sum (fun c _ => (hclause t ht c).1)
        _ = nC := by simp [hnC]
    · calc ∑ c, CR t c ≤ ∑ c, ((if ∃ p ∈ cl c, 2 ≤ m t (Sum.inl p) then (1 : ℝ) else 0) + 2 / M) :=
            Finset.sum_le_sum (fun c _ => (hclause t ht c).2)
        _ = hit t + nC * (2 / M) := by
            rw [Finset.sum_add_distrib, Finset.sum_boole]
            simp [hhit, hnC]
  set Tn := (Finset.Icc 1 T).filter (fun t => ¬ ∀ i : Fin d,
    secondHighest (fun σ => mG t (i, σ)) ≤ lam * M * Fintype.card L / K + 1) with hTndef
  have hsplitC : ∑ t ∈ Ts, ∑ c, CR t c + ∑ t ∈ Tn, ∑ c, CR t c =
      ∑ t ∈ Finset.Icc 1 T, ∑ c, CR t c :=
    Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T)
      (fun t => ∀ i : Fin d,
        secondHighest (fun σ => mG t (i, σ)) ≤ lam * M * Fintype.card L / K + 1)
      (fun t => ∑ c, CR t c)
  have hcardC : Ts.card + Tn.card = (Finset.Icc 1 T).card :=
    Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 T)
      (fun t => ∀ i : Fin d,
        secondHighest (fun σ => mG t (i, σ)) ≤ lam * M * Fintype.card L / K + 1)
  rw [Nat.card_Icc] at hcardC
  have hTn : (Tn.card : ℝ) = T - Ts.card := by
    have : Tn.card = T - Ts.card := by omega
    rw [this, Nat.cast_sub hTsT]
  have hS1 : ∑ t ∈ Ts, ∑ c, CR t c ≤ ∑ t ∈ Ts, hit t + Ts.card * (nC * (2 / M)) := by
    calc ∑ t ∈ Ts, ∑ c, CR t c ≤ ∑ t ∈ Ts, (hit t + nC * (2 / M)) :=
          Finset.sum_le_sum (fun t ht =>
            (hclauseSum t (Finset.mem_of_mem_filter t ht)).2)
      _ = ∑ t ∈ Ts, hit t + Ts.card * (nC * (2 / M)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hS2 : ∑ t ∈ Tn, ∑ c, CR t c ≤ Tn.card * nC := by
    calc ∑ t ∈ Tn, ∑ c, CR t c ≤ ∑ _t ∈ Tn, nC :=
          Finset.sum_le_sum (fun t ht => (hclauseSum t (Finset.mem_of_mem_filter t ht)).1)
      _ = Tn.card * nC := by rw [Finset.sum_const, nsmul_eq_mul]
  have hnC0 : 0 ≤ nC := by positivity
  have hsra := sound_rounds_average T d hT Ts hit nC (satc zs) lam hnC0 (by linarith) hhitOPT
    (by exact_mod_cast hTsT) hcor
  have hmax : max (satc zs : ℝ) 0 = satc zs := max_eq_left (by positivity)
  rw [hmax] at hsra
  -- the revenue identity
  have hrev : I.seqRevenue T m x = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, GR t +
      (1 / (T : ℝ)) * (∑ t ∈ Ts, ∑ c, CR t c + ∑ t ∈ Tn, ∑ c, CR t c) := by
    unfold Instance.seqRevenue
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add, hsplitC]
  refine ⟨zs, ?_⟩
  rw [hrev]
  have hB : 0 ≤ nC * (2 / M) := by positivity
  have hfrac : (Ts.card : ℝ) / T ≤ 1 := by
    rw [div_le_one hTpos]; exact_mod_cast hTsT
  have hkey : (1 / (T : ℝ)) * (∑ t ∈ Ts, hit t + Ts.card * (nC * (2 / M)) + Tn.card * nC) =
      (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t + ((Ts.card : ℝ) / T) * (nC * (2 / M)) +
        (1 - (Ts.card : ℝ) / T) * nC := by
    rw [hTn]; field_simp
  have hC : (1 / (T : ℝ)) * (∑ t ∈ Ts, ∑ c, CR t c + ∑ t ∈ Tn, ∑ c, CR t c) ≤
      (1 / (T : ℝ)) * (∑ t ∈ Ts, hit t + Ts.card * (nC * (2 / M)) + Tn.card * nC) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfB : ((Ts.card : ℝ) / T) * (nC * (2 / M)) ≤ nC * (2 / M) := by
    calc ((Ts.card : ℝ) / T) * (nC * (2 / M)) ≤ 1 * (nC * (2 / M)) :=
          mul_le_mul_of_nonneg_right hfrac hB
      _ = nC * (2 / M) := one_mul _
  have hgoal2 : 2 * (d : ℝ) * Fintype.card ι / lam = 2 * d * nC / lam := by rw [hnC]
  have hgoal3 : 2 * (Fintype.card ι : ℝ) / M = nC * (2 / M) := by rw [hnC]; ring
  rw [hgoal2, hgoal3]
  change _ ≤ _ + _ + _ + _ + (satc zs : ℝ)
  linarith
