-- Prove2me | solution 1 for AutobidInapprox.thm49_soundness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:01:02.508514+00:00
-- url     : https://prove2.me/submissions/5a112285-0654-4201-a1ba-0faab9647a2e

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_c5.hex_d3.Thm_AutobidInapprox_thm49_clause_19
import Theorems.hex_12.hex_27.Thm_AutobidInapprox_wcsp_restrict_seq
import Theorems.hex_24.hex_cf.Thm_AutobidInapprox_corollary_4_4
import Theorems.hex_5c.hex_ff.Thm_AutobidInapprox_sound_round_clauses
import Theorems.hex_b2.hex_79.Thm_AutobidInapprox_sound_rounds_average

noncomputable section
open Classical
open AutobidInapprox

namespace T49S

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

variable (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (cl : ι → Finset (Fin d × L))
  (η M K ε : ℝ)

abbrev NN := (Fin d × L) ⊕ (ι × Fin 2)
abbrev SS := (Fin d × Option L) ⊕ (ι × Fin 2)

/-- The largest value any label puts on a gadget item. -/
def itemCap (q : Fin d × Option L) : ℝ := Option.elim q.2 (η * K) (fun _ => η * M)

theorem itemCap_nonneg (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (q : Fin d × Option L) :
    0 ≤ itemCap d L η M K q := by
  obtain ⟨i, j⟩ := q
  cases j with
  | none => simp only [itemCap, Option.elim]; positivity
  | some σ => simp only [itemCap, Option.elim]; nlinarith

theorem val_g_le (hη : 0 ≤ η) (hK : 0 ≤ K) (hM : 1 ≤ M) (i : NN d L ι) (q : Fin d × Option L) :
    (wcspInstance d L ι cl η M K ε).val i (Sum.inl q) ≤ itemCap d L η M K q := by
  rcases i with p | b
  · show (labelGadgets d L η M K).val p q ≤ _
    obtain ⟨i, j⟩ := q
    simp only [labelGadgets, labelGadget, itemCap]
    cases j with
    | none => split_ifs <;> simp <;> positivity
    | some σ => simp only [Option.elim]; split_ifs <;> nlinarith
  · show (0 : ℝ) ≤ _
    exact itemCap_nonneg d L η M K hη hK hM q

theorem val_c0_le (hM : 1 ≤ M) (hε : 0 ≤ ε) (i : NN d L ι) (c : ι) :
    (wcspInstance d L ι cl η M K ε).val i (Sum.inr (c, 0)) ≤ 1 + ε := by
  rcases i with p | ⟨c', a⟩
  · show (if (0 : Fin 2) = 0 ∧ p ∈ cl c then 1 / M else 0) ≤ 1 + ε
    split_ifs
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · linarith
  · show (if c' = c then (if a = 0 then (if (0 : Fin 2) = 0 then 1 + ε else (1 + ε) / M)
      else (if (0 : Fin 2) = 0 then 0 else 1)) else 0) ≤ 1 + ε
    simp only [if_true]
    split_ifs <;> linarith

theorem val_c1_le (hε : 0 ≤ ε) (hεM : 1 + ε < M) (i : NN d L ι) (c : ι) :
    (wcspInstance d L ι cl η M K ε).val i (Sum.inr (c, 1)) ≤ 1 := by
  rcases i with p | ⟨c', a⟩
  · show (if (1 : Fin 2) = 0 ∧ p ∈ cl c then 1 / M else 0) ≤ 1
    rw [if_neg (by simp)]; norm_num
  · show (if c' = c then (if a = 0 then (if (1 : Fin 2) = 0 then 1 + ε else (1 + ε) / M)
      else (if (1 : Fin 2) = 0 then 0 else 1)) else 0) ≤ 1
    have h1 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [h1, if_false]
    split_ifs
    · rw [div_le_one (by linarith)]; linarith
    · norm_num
    · norm_num

theorem val_c1_C (c : ι) :
    (wcspInstance d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c, 1)) = (1 + ε) / M := by
  show (if c = c then (if (0 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then 1 + ε else (1 + ε) / M)
      else (if (1 : Fin 2) = 0 then 0 else 1)) else 0) = _
  simp

/-- Column bound: an item is worth at most `cap` to every bidder, so its round welfare is `≤ cap`. -/
theorem col_le (xx : NN d L ι → ℝ) (v : NN d L ι → ℝ) (cap : ℝ) (hx0 : ∀ i, 0 ≤ xx i)
    (hcol : ∑ i, xx i = 1) (hv : ∀ i, v i ≤ cap) : ∑ i, xx i * v i ≤ cap := by
  calc ∑ i, xx i * v i ≤ ∑ i, xx i * cap :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (hx0 i))
    _ = cap := by rw [← Finset.sum_mul, hcol, one_mul]

theorem col_c1 (hε : 0 ≤ ε) (hεM : 1 + ε < M) (c : ι) (xx : NN d L ι → ℝ) (hx0 : ∀ i, 0 ≤ xx i)
    (hcol : ∑ i, xx i = 1) :
    ∑ i, xx i * (wcspInstance d L ι cl η M K ε).val i (Sum.inr (c, 1)) ≤
      xx (Sum.inr (c, 0)) * ((1 + ε) / M) + (1 - xx (Sum.inr (c, 0))) := by
  have hmem : (Sum.inr (c, 0) : NN d L ι) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem, val_c1_C]
  have hcol' := hcol
  rw [← Finset.add_sum_erase _ _ hmem] at hcol'
  have : ∑ i ∈ Finset.univ.erase (Sum.inr (c, 0)), xx i *
      (wcspInstance d L ι cl η M K ε).val i (Sum.inr (c, 1)) ≤
      ∑ i ∈ Finset.univ.erase (Sum.inr (c, 0)), xx i :=
    Finset.sum_le_sum (fun i _ => by
      have := val_c1_le d L ι cl η M K ε hε hεM i c
      nlinarith [hx0 i])
  linarith

/-- The price of the clause item of `c` is at most `1`, and at most `2/M` unless a label active in
`c` has multiplier at least `2`. -/
theorem price_le (hM : 1 ≤ M) (c : ι) (mm : NN d L ι → ℝ) (hm : ∀ i, 1 ≤ mm i ∧ mm i ≤ M) :
    (wcspInstance d L ι cl η M K ε).highestOther mm (Sum.inr (c, 0)) (Sum.inr (c, 0)) ≤
      (if ∃ p ∈ cl c, 2 ≤ mm (Sum.inl p) then 1 else 0) + 2 / M := by
  have hM0 : 0 < M := by linarith
  have hbid : ∀ i', i' ≠ (Sum.inr (c, 0) : NN d L ι) →
      (wcspInstance d L ι cl η M K ε).bid mm i' (Sum.inr (c, 0)) =
        (match i' with
         | Sum.inl p => if p ∈ cl c then mm (Sum.inl p) / M else 0
         | Sum.inr _ => 0) := by
    rintro (p | ⟨c', a⟩) hne
    · show mm (Sum.inl p) * (if (0 : Fin 2) = 0 ∧ p ∈ cl c then 1 / M else 0) = _
      simp only [true_and]
      split_ifs <;> simp [div_eq_mul_inv]
    · show mm (Sum.inr (c', a)) * (if c' = c then (if a = 0 then (if (0 : Fin 2) = 0 then 1 + ε
        else (1 + ε) / M) else (if (0 : Fin 2) = 0 then 0 else 1)) else 0) = 0
      by_cases h1 : c' = c
      · by_cases h2 : a = 0
        · exact absurd (by rw [h1, h2]) hne
        · simp [h1, h2]
      · simp [h1]
  have hnn : (0 : ℝ) ≤ 2 / M := by positivity
  split_ifs with hex
  · apply ho_le _ _ _ _ (by linarith)
    intro i' hne
    rw [hbid i' hne]
    rcases i' with p | b
    · simp only
      split_ifs
      · have := (hm (Sum.inl p)).2
        have : mm (Sum.inl p) / M ≤ 1 := by rw [div_le_one hM0]; exact this
        linarith
      · linarith
    · simp only; linarith
  · push_neg at hex
    apply ho_le _ _ _ _ (by linarith)
    intro i' hne
    rw [hbid i' hne]
    rcases i' with p | b
    · simp only
      split_ifs with hp
      · have := hex p hp
        rw [zero_add]; exact div_le_div_of_nonneg_right this.le hM0.le
      · linarith
    · simp only; linarith

end T49S

open T49S in
theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ c s lam : ℝ) (hη : 0 < η) (hK : 0 < K)
    (hε : 0 < ε) (hεM : 1 + ε < M) (hμε : μ = ε ^ 2) (hμ : μ < 1) (hβε : β ≤ ε ^ 2)
    (hβη : β ≤ η * M) (hα : 0 ≤ α) (hs : 0 < s)
    (hcs : 1 + c * s = (1 + ε) / (1 - μ))
    (hcM : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M) (hlam : 1 < lam)
    (hθ : lam * M * Fintype.card L / K < 1) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x)
    (h3 : ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
      min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) :
    ∃ z : Fin d → L, (wcspInstance d L ι cl η M K ε).seqWelfare T x ≤
      η * (d * (Fintype.card L * M + K)) +
        Fintype.card ι * ((1 + ε) + (1 + ε) / M +
          ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α) + 1 / (T : ℝ) + s) +
        (1 + s) * (2 * d * Fintype.card ι / lam + 2 * Fintype.card ι / M) +
        ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hseq := hresp.1
  obtain ⟨hz1, hz2, hGseq⟩ := wcsp_restrict_seq d L ι cl η M K ε β hη hK hM1 hε T m x hseq
  have hT : 1 ≤ T := hseq.1
  have hauc := hseq.2.1
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hE0 : 0 ≤ (1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α := by linarith
  have hr0 : 0 ≤ 1 - (1 + ε) / M := by
    rw [sub_nonneg, div_le_one hM0]; linarith
  have hr1 : 1 - (1 + ε) / M ≤ 1 := by
    have : 0 ≤ (1 + ε) / M := by positivity
    linarith
  -- Step 1: welfare of one round
  have hcapsum : ∑ q : Fin d × Option L, itemCap d L η M K q =
      η * (d * (Fintype.card L * M + K)) := by
    rw [Fintype.sum_prod_type]
    simp only [itemCap, Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hround : ∀ t ∈ Finset.Icc 1 T,
      ∑ i, ∑ j, x t i j * (wcspInstance d L ι cl η M K ε).val i j ≤
        η * (d * (Fintype.card L * M + K)) +
          ∑ c, ((1 + ε) + (1 - (1 - (1 + ε) / M) * x t (Sum.inr (c, 0)) (Sum.inr (c, 1)))) := by
    intro t ht
    obtain ⟨hm, hx, htop, hcol⟩ := hauc t ht
    rw [Finset.sum_comm, Fintype.sum_sum_type]
    have h1 : ∑ q, ∑ i, x t i (Sum.inl q) * (wcspInstance d L ι cl η M K ε).val i (Sum.inl q) ≤
        η * (d * (Fintype.card L * M + K)) := by
      rw [← hcapsum]
      exact Finset.sum_le_sum (fun q _ => col_le d L ι (fun i => x t i (Sum.inl q)) _ _
        (fun i => (hx i _).1) (hcol _) (fun i => val_g_le d L ι cl η M K ε hη.le hK.le hM1 i q))
    have h2 : ∑ b : ι × Fin 2, ∑ i, x t i (Sum.inr b) *
          (wcspInstance d L ι cl η M K ε).val i (Sum.inr b) ≤
        ∑ c, ((1 + ε) + (1 - (1 - (1 + ε) / M) * x t (Sum.inr (c, 0)) (Sum.inr (c, 1)))) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro c _
      rw [Fin.sum_univ_two]
      have ha := col_le d L ι (fun i => x t i (Sum.inr (c, 0))) _ _ (fun i => (hx i _).1) (hcol _)
        (fun i => val_c0_le d L ι cl η M K ε hM1 hε.le i c)
      have hb := col_c1 d L ι cl η M K ε hε.le hεM c (fun i => x t i (Sum.inr (c, 1)))
        (fun i => (hx i _).1) (hcol _)
      linarith
    linarith
  -- Step 2: inequality (19) for every clause, summed over the rounds
  have hper : ∀ C, ∑ t ∈ Finset.Icc 1 T,
      ((1 + ε) + (1 - (1 - (1 + ε) / M) * x t (Sum.inr (C, 0)) (Sum.inr (C, 1)))) ≤
      T * ((1 + ε) + (1 + ε) / M + ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α)) + 1 +
        (1 + s) * ∑ t ∈ Finset.Icc 1 T,
          (wcspInstance d L ι cl η M K ε).highestOther (m t) (Sum.inr (C, 0)) (Sum.inr (C, 0)) := by
    intro C
    have h19 := thm49_clause_19 d L ι cl η M K ε α β μ c s hη hK hε hεM hμε hμ hβε hα hs hcs hcM
      T m x hresp h3 C
    have hsum : ∑ t ∈ Finset.Icc 1 T,
        ((1 + ε) + (1 - (1 - (1 + ε) / M) * x t (Sum.inr (C, 0)) (Sum.inr (C, 1)))) =
        T * (1 + ε) + T - (1 - (1 + ε) / M) *
          ∑ t ∈ Finset.Icc 1 T, x t (Sum.inr (C, 0)) (Sum.inr (C, 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        ← Finset.mul_sum, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    rw [hsum]
    have hP0 : 0 ≤ ∑ t ∈ Finset.Icc 1 T,
        (wcspInstance d L ι cl η M K ε).highestOther (m t) (Sum.inr (C, 0)) (Sum.inr (C, 0)) :=
      Finset.sum_nonneg (fun t _ => (Finset.le_fold_max _).2 (Or.inl le_rfl))
    set SP := ∑ t ∈ Finset.Icc 1 T,
        (wcspInstance d L ι cl η M K ε).highestOther (m t) (Sum.inr (C, 0)) (Sum.inr (C, 0))
    set SX := ∑ t ∈ Finset.Icc 1 T, x t (Sum.inr (C, 0)) (Sum.inr (C, 1))
    set E := (1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α
    set r := 1 - (1 + ε) / M with hrdef
    have hY : 0 ≤ (1 + s) * SP + E * T + 1 := by
      have : 0 ≤ (1 + s) * SP := mul_nonneg (by linarith) hP0
      have : 0 ≤ E * T := mul_nonneg hE0 hTpos.le
      linarith
    have k1 : r * ((T : ℝ) - (1 + s) * SP - E * T - 1) ≤ r * SX :=
      mul_le_mul_of_nonneg_left h19 hr0
    have k2 : r * ((1 + s) * SP + E * T + 1) ≤ (1 + s) * SP + E * T + 1 :=
      mul_le_of_le_one_left hY hr1
    have k3 : (T : ℝ) - r * T = T * ((1 + ε) / M) := by rw [hrdef]; ring
    linarith
  -- Step 3: clause prices and sound rounds
  set mG : ℕ → Fin d × L → ℝ := fun t p => m t (Sum.inl p) with hmG
  set xG : ℕ → Fin d × L → Fin d × Option L → ℝ := fun t p q => x t (Sum.inl p) (Sum.inl q)
    with hxG
  set PR : ℕ → ℝ := fun t => ∑ c,
    (wcspInstance d L ι cl η M K ε).highestOther (m t) (Sum.inr (c, 0)) (Sum.inr (c, 0)) with hPR
  set hit : ℕ → ℝ := fun t =>
    ((Finset.univ.filter (fun c => ∃ p ∈ cl c, 2 ≤ m t (Sum.inl p))).card : ℝ) with hhit
  have hPRt : ∀ t ∈ Finset.Icc 1 T, PR t ≤ hit t + (Fintype.card ι : ℝ) * (2 / M) := by
    intro t ht
    obtain ⟨hm, _, _, _⟩ := hauc t ht
    calc PR t ≤ ∑ c, ((if ∃ p ∈ cl c, 2 ≤ m t (Sum.inl p) then (1 : ℝ) else 0) + 2 / M) :=
          Finset.sum_le_sum (fun c _ => price_le d L ι cl η M K ε hM1 c (m t) hm)
      _ = hit t + (Fintype.card ι : ℝ) * (2 / M) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole]
          simp [hhit]
  have hhitC : ∀ t, hit t ≤ (Fintype.card ι : ℝ) := by
    intro t
    simp only [hhit]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  set Ts := (Finset.Icc 1 T).filter (fun t => ∀ i : Fin d,
    secondHighest (fun σ => mG t (i, σ)) ≤ lam * M * Fintype.card L / K + 1) with hTsdef
  set Tn := (Finset.Icc 1 T).filter (fun t => ¬ ∀ i : Fin d,
    secondHighest (fun σ => mG t (i, σ)) ≤ lam * M * Fintype.card L / K + 1) with hTndef
  have hcor : (T : ℝ) * (1 - 2 * d / lam) ≤ (Ts.card : ℝ) :=
    corollary_4_4 (L := L) d η M K hη hM1 hK T β mG xG hGseq lam hlam hβη
  have hTsT : Ts.card ≤ T := by
    calc Ts.card ≤ (Finset.Icc 1 T).card := Finset.card_filter_le _ _
      _ = T := by simp
  set satc : (Fin d → L) → ℕ :=
    fun z => (Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card with hsatc
  obtain ⟨zs, _, hzs⟩ := Finset.exists_max_image Finset.univ satc Finset.univ_nonempty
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
    have h3' : (Finset.univ.filter (fun c => ∃ p ∈ cl c, 2 ≤ m t (Sum.inl p))).card ≤ satc zs :=
      le_trans hz (hzs z (Finset.mem_univ _))
    show ((Finset.univ.filter (fun c => ∃ p ∈ cl c, 2 ≤ m t (Sum.inl p))).card : ℝ) ≤
      (satc zs : ℝ)
    exact_mod_cast h3'
  have hOPTC : (satc zs : ℝ) ≤ (Fintype.card ι : ℝ) := by
    simp only [hsatc]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hsplitP : ∑ t ∈ Ts, PR t + ∑ t ∈ Tn, PR t = ∑ t ∈ Finset.Icc 1 T, PR t :=
    Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T)
      (fun t => ∀ i : Fin d,
        secondHighest (fun σ => mG t (i, σ)) ≤ lam * M * Fintype.card L / K + 1) PR
  have hcardC : Ts.card + Tn.card = (Finset.Icc 1 T).card :=
    Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 T)
      (fun t => ∀ i : Fin d,
        secondHighest (fun σ => mG t (i, σ)) ≤ lam * M * Fintype.card L / K + 1)
  rw [Nat.card_Icc] at hcardC
  have hTn : (Tn.card : ℝ) = T - Ts.card := by
    have : Tn.card = T - Ts.card := by omega
    rw [this, Nat.cast_sub hTsT]
  have hS1 : ∑ t ∈ Ts, PR t ≤ ∑ t ∈ Ts, hit t + Ts.card * ((Fintype.card ι : ℝ) * (2 / M)) := by
    calc ∑ t ∈ Ts, PR t ≤ ∑ t ∈ Ts, (hit t + (Fintype.card ι : ℝ) * (2 / M)) :=
          Finset.sum_le_sum (fun t ht => hPRt t (Finset.mem_of_mem_filter t ht))
      _ = ∑ t ∈ Ts, hit t + Ts.card * ((Fintype.card ι : ℝ) * (2 / M)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hS2 : ∑ t ∈ Tn, PR t ≤ Tn.card * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) * (2 / M)) := by
    calc ∑ t ∈ Tn, PR t ≤ ∑ _t ∈ Tn, ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) * (2 / M)) :=
          Finset.sum_le_sum (fun t ht => by
            have := hPRt t (Finset.mem_of_mem_filter t ht)
            linarith [hhitC t])
      _ = Tn.card * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) * (2 / M)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hnCnn : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have hsra := sound_rounds_average T d hT Ts hit (Fintype.card ι : ℝ) (satc zs) lam hnCnn (by linarith) hhitOPT
    (by exact_mod_cast hTsT) hcor
  have hmax : max (satc zs : ℝ) 0 = satc zs := max_eq_left (by positivity)
  rw [hmax] at hsra
  have hsraT : (T - Ts.card) * (Fintype.card ι : ℝ) + ∑ t ∈ Ts, hit t ≤
      T * (2 * d * (Fintype.card ι : ℝ) / lam + satc zs) := by
    have := mul_le_mul_of_nonneg_left hsra hTpos.le
    have e : (T : ℝ) * ((1 - (Ts.card : ℝ) / T) * (Fintype.card ι : ℝ) + (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t) =
        (T - Ts.card) * (Fintype.card ι : ℝ) + ∑ t ∈ Ts, hit t := by
      field_simp
    linarith
  have hPtot : ∑ t ∈ Finset.Icc 1 T, PR t ≤
      T * (2 * d * (Fintype.card ι : ℝ) / lam + satc zs) + T * ((Fintype.card ι : ℝ) * (2 / M)) := by
    have hB : 0 ≤ (Fintype.card ι : ℝ) * (2 / M) := by positivity
    rw [← hsplitP]
    rw [hTn] at hS2
    linarith
  -- Step 4: combine
  refine ⟨zs, ?_⟩
  unfold Instance.seqWelfare
  refine le_of_mul_le_mul_left ?_ hTpos
  rw [show ∀ y : ℝ, (T : ℝ) * (1 / T * y) = y from fun y => by field_simp]
  have hW : ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * (wcspInstance d L ι cl η M K ε).val i j ≤
      T * (η * (d * (Fintype.card L * M + K))) + ∑ t ∈ Finset.Icc 1 T,
        ∑ c, ((1 + ε) + (1 - (1 - (1 + ε) / M) * x t (Sum.inr (c, 0)) (Sum.inr (c, 1)))) := by
    calc _ ≤ ∑ t ∈ Finset.Icc 1 T, (η * (d * (Fintype.card L * M + K)) +
        ∑ c, ((1 + ε) + (1 - (1 - (1 + ε) / M) * x t (Sum.inr (c, 0)) (Sum.inr (c, 1))))) :=
          Finset.sum_le_sum hround
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            Nat.add_sub_cancel]
  have hW2 : ∑ t ∈ Finset.Icc 1 T,
        ∑ c, ((1 + ε) + (1 - (1 - (1 + ε) / M) * x t (Sum.inr (c, 0)) (Sum.inr (c, 1)))) ≤
      ∑ c, (T * ((1 + ε) + (1 + ε) / M + ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α)) + 1 +
        (1 + s) * ∑ t ∈ Finset.Icc 1 T,
          (wcspInstance d L ι cl η M K ε).highestOther (m t) (Sum.inr (c, 0)) (Sum.inr (c, 0))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun c _ => hper c)
  have hW3 : ∑ c, (T * ((1 + ε) + (1 + ε) / M + ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α)) +
        1 + (1 + s) * ∑ t ∈ Finset.Icc 1 T,
          (wcspInstance d L ι cl η M K ε).highestOther (m t) (Sum.inr (c, 0)) (Sum.inr (c, 0))) =
      (Fintype.card ι : ℝ) *
          (T * ((1 + ε) + (1 + ε) / M + ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α))) +
        (Fintype.card ι : ℝ) + (1 + s) * ∑ t ∈ Finset.Icc 1 T, PR t := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, mul_one]
    congr 2
    rw [Finset.sum_comm]
  have hsO : s * T * (satc zs : ℝ) ≤ s * T * (Fintype.card ι : ℝ) :=
    mul_le_mul_of_nonneg_left hOPTC (by positivity)
  have hs1 : (1 + s) * ∑ t ∈ Finset.Icc 1 T, PR t ≤
      (1 + s) * (T * (2 * d * (Fintype.card ι : ℝ) / lam + satc zs) +
        T * ((Fintype.card ι : ℝ) * (2 / M))) :=
    mul_le_mul_of_nonneg_left hPtot (by linarith)
  have hexp : (T : ℝ) * (η * (d * (Fintype.card L * M + K)) +
        Fintype.card ι * ((1 + ε) + (1 + ε) / M +
          ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α) + 1 / (T : ℝ) + s) +
        (1 + s) * (2 * d * Fintype.card ι / lam + 2 * Fintype.card ι / M) +
        (satc zs : ℝ)) =
      T * (η * (d * (Fintype.card L * M + K))) +
        (Fintype.card ι : ℝ) *
          (T * ((1 + ε) + (1 + ε) / M + ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α))) +
        (Fintype.card ι : ℝ) + s * T * (Fintype.card ι : ℝ) +
        (1 + s) * (T * (2 * d * (Fintype.card ι : ℝ) / lam) + T * ((Fintype.card ι : ℝ) * (2 / M))) +
        T * satc zs := by
    field_simp; ring
  change _ ≤ (T : ℝ) * (η * (d * (Fintype.card L * M + K)) +
        Fintype.card ι * ((1 + ε) + (1 + ε) / M +
          ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α) + 1 / (T : ℝ) + s) +
        (1 + s) * (2 * d * Fintype.card ι / lam + 2 * Fintype.card ι / M) +
        (satc zs : ℝ))
  rw [hexp]
  linarith
