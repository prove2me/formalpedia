-- Prove2me | solution 1 for DynStrings.Supplement.persistent_wordram_dominated_costs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T15:24:10.098678+00:00
-- url     : https://prove2.me/submissions/58b693de-34fb-4e73-b499-ad9bdbbc3c09
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8c.hex_c3.Thm_DynStrings_Supplement_lemma_7_5_relative_order_entries
import Theorems.hex_af.hex_72.Thm_DynStrings_Supplement_lemma_11_2_order_entries

import Definitions.hex_ff.hex_b0.Def_DynStrings_Supplement_MachineAudit
import Theorems.hex_e3.hex_d8.Thm_DynStrings_Supplement_wordram_cost_measurable
import Theorems.hex_ac.hex_c2.Thm_DynStrings_Supplement_persistent_wordram_machine_audit

open DynStrings DynStrings.Supplement MeasureTheory ProbabilityTheory

private theorem lg_lower (x : ℝ) : 1 ≤ lg x := by
  rw [lg, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)

private theorem lg_mono : Monotone lg := by
  intro x y h
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity : 0 < max 2 x)
    (max_le_max_left 2 h)

private theorem maxRatio_nonneg (f : ℕ → ℕ) (N : ℕ) : 0 ≤ maxRatio f N := by
  exact (by positivity : 0 ≤ (f 1 : ℝ) / (1 : ℕ)).trans
    (Finset.le_sup' (s := Finset.Icc 1 (max 1 N)) (fun i => (f i : ℝ) / i)
      (b := 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩))

private theorem enov_beyond (X : List ℕ) (W : Multiset (List ℕ)) {r : ℕ}
    (hr : X.length < r) : enov r X W = 0 := by
  have hz : X.length + 1 - r = 0 := by omega
  simp [enov, subs, hz]

private theorem novelty_ratio_le (X : List ℕ) (W : Multiset (List ℕ)) {r : ℕ}
    (hr : 1 ≤ r) : (enov r X W : ℝ) / r ≤ deltaRel X W := by
  by_cases h : r ≤ X.length
  · exact Finset.le_sup' (s := Finset.Icc 1 (max 1 X.length)) (fun j => (enov j X W : ℝ) / j)
      (b := r) (Finset.mem_Icc.mpr ⟨hr, h.trans (le_max_right _ _)⟩)
  · rw [enov_beyond X W (lt_of_not_ge h), Nat.cast_zero, zero_div]
    exact maxRatio_nonneg (fun r => enov r X W) X.length

private theorem lam_pos (X : List ℕ) (W : Multiset (List ℕ)) : 0 < Lam X W := by
  unfold Lam
  apply Finset.sum_pos'
  · intro j _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by positivity⟩

private theorem lam_le (X : List ℕ) (W : Multiset (List ℕ)) :
    Lam X W ≤ 3 * (1 + deltaRel X W) * lg X.length := by
  let b := lg (X.length : ℝ)
  let L := ⌈b⌉₊ + 1
  let γ := 1 + deltaRel X W
  have hb := lg_lower (X.length : ℝ)
  have hL : (L : ℝ) ≤ 3 * b := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ b by change 1 ≤ b at hb; linarith)
    dsimp [L]
    push_cast
    linarith only [hc, hb]
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith [show 0 ≤ deltaRel X W from maxRatio_nonneg (fun j => enov j X W) X.length]
  calc
    _ ≤ ∑ _p ∈ Finset.range L, γ := by
      unfold Lam
      apply Finset.sum_le_sum
      intro p _
      refine add_le_add le_rfl ?_
      exact_mod_cast novelty_ratio_le X W (r := 2 ^ p) (Nat.one_le_pow _ _ (by decide))
    _ = (L : ℝ) * γ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      change (L : ℝ) * γ ≤ 3 * γ * b
      calc
        _ ≤ (3 * b) * γ := mul_le_mul_of_nonneg_right hL hγ
        _ = _ := by ring

private theorem tau_parts (m : ℝ) {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    lg m ≤ tau m η := by
  have hs : 0 ≤ Real.logb 2 (1 / η) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hη).2 (by linarith))
  exact le_add_of_nonneg_right (div_nonneg hs ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _)))

private theorem tau_length_mono {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    Monotone (fun m => tau m η) := by
  intro n m hnm
  let s := Real.logb 2 (1 / η)
  have hs : 0 ≤ s := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hη).2 (by linarith))
  have hn : 0 < lg n := (by norm_num : (0 : ℝ) < 1).trans_le (lg_lower _)
  have hb : lg n ≤ lg m := lg_mono hnm
  have hd : s / lg m ≤ s / lg n := div_le_div_of_nonneg_left hs hn hb
  have h₁ : lg (s / lg m) ≤ lg (s / lg n) := lg_mono hd
  have h₂ : s / lg (s / lg n) ≤ s / lg (s / lg m) :=
    div_le_div_of_nonneg_left hs (lt_of_lt_of_le (by norm_num) (lg_lower _)) h₁
  exact add_le_add hb h₂

private theorem card_le_DColl (W : Multiset (List ℕ)) : (W.card : ℝ) ≤ DColl W := by
  by_cases he : W = 0
  · simp [he, DColl]
  · rw [DColl, if_neg he]
    have hq : (W.card : ℝ) ≤ DeltaColl W := le_max_left _ _
    exact hq.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hq) (lg_lower _))

/-- The dictionary bookkeeping and handle charges of Section 11 are bounded by the
space parameter and the base deletion time scale, respectively. -/
private theorem overhead_accounting :
    ∃ K : ℝ, 0 < K ∧
      (∀ (lt : ℕ → StrSym ℕ → StrSym ℕ → Prop), IsOrderFamily lt →
        ∀ (W : Multiset (List ℕ)), (∀ X ∈ W, X ≠ []) →
          (W.card : ℝ) + (neededPairs lt W).ncard ≤ K * DColl W) ∧
      (∀ (lt : ℕ → StrSym ℕ → StrSym ℕ → Prop), IsOrderFamily lt →
        ∀ (X : List ℕ) (C : Multiset (List ℕ)), X ≠ [] →
        ∀ η : ℝ, 0 < η → η < 1 →
          1 + ((neededPairs lt (X ::ₘ C) \ neededPairs lt C).ncard : ℝ) +
            (enov 1 X C : ℝ) * tau 1 η ≤ K * ((1 + deltaRel X C) * tau X.length η)) := by
  obtain ⟨A, hA, hspace⟩ := lemma_11_2_order_entries
  obtain ⟨B, hB, hdelete⟩ := lemma_7_5_relative_order_entries
  let K := max (1 + A) (2 + 3 * B)
  have hKA : 1 + A ≤ K := le_max_left _ _
  have hKB : 2 + 3 * B ≤ K := le_max_right _ _
  refine ⟨K, by linarith, ?_, ?_⟩
  · intro lt hlt W hW
    have hp := (hspace lt hlt W hW).2.2
    have hq := card_le_DColl W
    have hD : 0 ≤ DColl W := (Nat.cast_nonneg _).trans hq
    calc
      _ ≤ DColl W + A * DColl W := add_le_add hq hp
      _ = (1 + A) * DColl W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKA hD
  · intro lt hlt X C hX η hη hη₁
    let γ := 1 + deltaRel X C
    let T := tau X.length η
    have hδ : 0 ≤ deltaRel X C := maxRatio_nonneg _ _
    have hγ : 1 ≤ γ := by dsimp [γ]; linarith
    have hγ₀ : 0 ≤ γ := (by norm_num : (0 : ℝ) ≤ 1).trans hγ
    have hT : 1 ≤ T := (lg_lower _).trans (tau_parts _ hη hη₁)
    have hT₀ : 0 ≤ T := (by norm_num : (0 : ℝ) ≤ 1).trans hT
    have hscale : 1 ≤ γ * T :=
      le_mul_of_one_le_right hγ₀ hT |>.trans' hγ
    have hXpos : (1 : ℝ) ≤ X.length := by exact_mod_cast List.length_pos_of_ne_nil hX
    have hchar : (enov 1 X C : ℝ) ≤ γ := by
      have h := novelty_ratio_le X C (r := 1) le_rfl
      simp only [Nat.cast_one, div_one] at h
      dsimp [γ]
      linarith
    have hz : 0 ≤ tau 1 η := ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _)).trans
      (tau_parts _ hη hη₁)
    have hc : (enov 1 X C : ℝ) * tau 1 η ≤ γ * T :=
      mul_le_mul hchar (tau_length_mono hη hη₁ hXpos) hz hγ₀
    have hr : ((neededPairs lt (X ::ₘ C) \ neededPairs lt C).ncard : ℝ) ≤ (3 * B) * (γ * T) := calc
      _ ≤ B * Lam X C := (hdelete ℕ lt hlt X C hX).2
      _ ≤ B * (3 * γ * lg X.length) := mul_le_mul_of_nonneg_left (lam_le X C) hB.le
      _ ≤ B * (3 * γ * T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tau_parts _ hη hη₁) (by positivity)) hB.le
      _ = _ := by ring
    calc
      _ ≤ γ * T + (3 * B) * (γ * T) + γ * T := add_le_add (add_le_add hscale hr) hc
      _ = (2 + 3 * B) * (γ * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKB (mul_nonneg hγ₀ hT₀)

private theorem collnonempty (σ : List Op) (s : ℕ) : ∀ Z ∈ coll σ s, Z ≠ [] := by
  classical
  intro Z hZ
  change Z ∈ (liveRefs σ s).map (str σ) at hZ
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hZ
  unfold liveRefs at hr
  exact (of_decide_eq_true (List.mem_filter.mp hr).2).1


private theorem timeBound_nonneg (σ : List Op) (s : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η < 1)
    (o : Op) : 0 ≤ timeBound σ s η o := by
  have ht (m : ℝ) : 0 ≤ tau m η :=
    (by norm_num : (0 : ℝ) ≤ 1).trans ((lg_lower m).trans (tau_parts m hη hη₁))
  cases o <;> simp only [timeBound]
  · exact add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (ht _))
  · exact ht _
  · exact ht _
  · apply mul_nonneg _ (ht _)
    exact add_nonneg (by norm_num) (maxRatio_nonneg _ _)
  · positivity
  · norm_num
  · exact ht _
  · exact ht _


private theorem level_empty (lt : ℕ → StrSym ℕ → StrSym ℕ → Prop) (k : ℕ) :
    level lt [] k = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [level, ih]
    unfold DynStrings.round
    split <;> simp [runRound, blockRound, blockIntervals, cuts, IsCut]

private theorem orderEntries_empty (lt : ℕ → StrSym ℕ → StrSym ℕ → Prop)
    (W : Multiset (List ℕ)) : neededPairs lt ([] ::ₘ W) = neededPairs lt W := by
  ext a
  constructor
  · rintro ⟨hk, hk₂, ha, X, hX, hlen, hmem⟩
    rcases Multiset.mem_cons.mp hX with rfl | hX
    · simp [level_empty] at hmem
    · exact ⟨hk, hk₂, ha, X, hX, hlen, hmem⟩
  · rintro ⟨hk, hk₂, ha, X, hX, hlen, hmem⟩
    exact ⟨hk, hk₂, ha, X, Multiset.mem_cons_of_mem hX, hlen, hmem⟩

/-- Transfer the raw space and deletion ledger to the statement used by Theorem 6.1. -/
theorem costs_from_machine_audit {chargeLaw : (Coins → ENNReal) → (Coins → ENNReal) → Prop}
    (D : DataStructure) (audit : MachineAudit D chargeLaw) :
    ∃ D : DataStructure,
      (∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
        Admissible w σ → ∀ ω : Coins,
          (initState D junk ω).isSome ∧
          ∀ (s : ℕ) (o : Op), σ[s]? = some o →
            ∃ r, opResult D junk σ ω s = some r ∧ AnswerOK D σ r o) ∧
      IsRandomOrders coinLaw (fun k ω => D.orders ω k) ∧
      (∃ A : ℝ, 0 < A ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ s ≤ σ.length,
            AEMeasurable (fun ω => resident D junk σ ω s) coinLaw ∧
            ∃ g : Coins → ENNReal,
              chargeLaw g (fun ω => (unionSize D σ s ω : ENNReal)) ∧
              ∀ ω, resident D junk σ ω s ≤
                ENNReal.ofReal A * (1 + ENNReal.ofReal (DColl (coll σ s)) + g ω)) ∧
      ∀ C : ℝ, 1 ≤ C → ∃ M : ℝ, 0 < M ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ η : ℝ, (2 : ℝ) ^ (-((w : ℝ) ^ C)) ≤ η → η < 1 →
            ∀ (s : ℕ) (o : Op), σ[s]? = some o →
              ((∀ x, o = .delete x →
                ∃ g : Coins → ENNReal,
                  chargeLaw g (fun ω => (Grel (D.orders ω) (str σ x) (coll σ (s + 1)) : ENNReal)) ∧
                  coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) + ENNReal.ofReal M * g ω <
                    max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤
                    ENNReal.ofReal (η / 2)) ∧
              ((∀ x, o ≠ .delete x) →
                coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) <
                  max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤ ENNReal.ofReal η) ∧
              (∀ x, o = .get x → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal (M * (1 + (str σ x).length)) ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal (M * lg (str σ x).length)) ∧
              (∀ x y, o = .equal x y → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal M ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal M)) := by
  obtain ⟨K, hK, hwords, hdeletion⟩ := overhead_accounting
  let K' := max 1 K
  have hK' : (1 : ℝ) ≤ K' := le_max_left _ _
  have hKK : K ≤ K' := le_max_right _ _
  have hK₀ : 0 ≤ K' := le_trans (by norm_num) hK'
  refine ⟨D, audit.correct, audit.staticOrders, ?_, ?_⟩
  · obtain ⟨A, hA, hSlots⟩ := audit.residentSlots
    refine ⟨A * K', by positivity, ?_⟩
    intro w hw junk σ hσ hadm s hs
    let g (ω : Coins) : ENNReal := snapshotGrammarWeight audit.ord w junk σ s ω
    refine ⟨(wordram_cost_measurable w D junk σ s).1.aemeasurable,
      g, audit.unionLaw w hw junk σ hσ hadm s hs, ?_⟩
    intro ω
    let W := coll σ s
    let p := (neededPairs (audit.ord w junk σ s ω) W).ncard
    have hW : (W.card : ℝ) + (p : ℝ) ≤ K * DColl W :=
      hwords _ (audit.valid w junk σ s ω) W (collnonempty σ s)
    have hD : 0 ≤ DColl W := (Nat.cast_nonneg _).trans (card_le_DColl W)
    have hq : (W.card : ENNReal) + (p : ENNReal) ≤ ENNReal.ofReal K' * ENNReal.ofReal (DColl W) := by
      have hj := hW.trans (mul_le_mul_of_nonneg_right hKK hD)
      simpa only [ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul hK₀] using ENNReal.ofReal_le_ofReal hj
    have hL : (1 : ENNReal) ≤ ENNReal.ofReal K' := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK'
    have hh : 1 + (W.card : ENNReal) + p + g ω ≤
        ENNReal.ofReal K' * (1 + ENNReal.ofReal (DColl W) + g ω) := by
      rw [mul_add, mul_add, mul_one, add_assoc (1 : ENNReal)]
      exact add_le_add (add_le_add hL hq) (le_mul_of_one_le_left' hL)
    have hmul : ENNReal.ofReal A * (1 + (W.card : ENNReal) + p + g ω) ≤
        ENNReal.ofReal A * (ENNReal.ofReal K' * (1 + ENNReal.ofReal (DColl W) + g ω)) := by gcongr
    have hbound := (hSlots w hw junk σ hσ hadm s hs ω).trans hmul
    rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le] at hbound
    exact hbound
  · intro C hC
    obtain ⟨M, hM, hWork⟩ := audit.operationCosts C hC
    have hcoeff : M ≤ M * K' := le_mul_of_one_le_right hM.le hK'
    have hc := ENNReal.ofReal_le_ofReal hcoeff
    refine ⟨M * K', by positivity, ?_⟩
    intro w hw junk σ hσ hadm η hη hη₁ s o hs
    have hpos : 0 < η := (by positivity : 0 < (2 : ℝ) ^ (-((w : ℝ) ^ C))).trans_le hη
    obtain ⟨hd, hn, hg, he⟩ := hWork w hw junk σ hσ hadm η hη hη₁ s o hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      subst o
      let g (ω : Coins) : ENNReal := snapshotRelease audit.ord w junk σ s x ω
      refine ⟨g, audit.releaseLaw w hw junk σ hσ hadm s x hs, ?_⟩
      refine (measure_mono ?_).trans (hd x rfl)
      intro ω hω
      let X := str σ x
      let W := coll σ (s + 1)
      let lt := audit.ord w junk σ s ω
      let raw := 1 + (removedOrderEntries audit.ord w junk σ s x ω : ℝ) + (enov 1 X W : ℝ) * tau 1 η
      have ht : 0 ≤ timeBound σ s η (.delete x) := timeBound_nonneg σ s hpos hη₁ _
      have hraw : raw ≤ K' * timeBound σ s η (.delete x) := by
        by_cases hX : X = []
        · have hentries : removedOrderEntries audit.ord w junk σ s x ω = 0 := by
            change (neededPairs lt (X ::ₘ W) \ neededPairs lt W).ncard = 0
            simp [hX, orderEntries_empty]
          have hn : enov 1 X W = 0 := by simp [hX, enov, subs, frag]
          have hT : 1 ≤ tau X.length η := (lg_lower _).trans (tau_parts _ hpos hη₁)
          have hγ : 1 ≤ 1 + deltaRel X W := le_add_of_nonneg_right (maxRatio_nonneg _ _)
          have hTb : 1 ≤ timeBound σ s η (.delete x) := by
            have hnum := mul_le_mul hγ hT (show (0 : ℝ) ≤ 1 by norm_num)
              ((by norm_num : (0 : ℝ) ≤ 1).trans hγ)
            simpa [timeBound, X, W] using hnum
          exact (show raw ≤ 1 by simp [raw, hentries, hn]).trans
            (le_trans hTb (le_mul_of_one_le_left ht hK'))
        · exact (hdeletion lt (audit.valid w junk σ s ω) X W hX η hpos hη₁).trans
            (mul_le_mul_of_nonneg_right hKK ht)
      have hrs : M * raw ≤ (M * K') * timeBound σ s η (.delete x) :=
        (mul_le_mul_of_nonneg_left hraw hM.le).trans_eq (by ring)
      have hmul : ENNReal.ofReal M * g ω ≤ ENNReal.ofReal (M * K') * g ω := by gcongr
      have hab := add_le_add (ENNReal.ofReal_le_ofReal hrs) hmul
      exact hab.trans_lt hω
    · intro hnd
      refine (measure_mono ?_).trans (hn hnd)
      intro ω hω
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff
        (timeBound_nonneg σ s hpos hη₁ o))).trans_lt hω
    · intro x hx ω
      obtain ⟨ht, hs⟩ := hg x hx ω
      refine ⟨ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff (by positivity))),
        hs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff
          ((by norm_num : (0 : ℝ) ≤ 1).trans (lg_lower _))))⟩
    · intro x y hx ω
      obtain ⟨ht, hs⟩ := he x y hx ω
      exact ⟨ht.trans hc, hs.trans hc⟩

theorem solution :
    ∃ D : DataStructure,
      (∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
        Admissible w σ → ∀ ω : Coins,
          (initState D junk ω).isSome ∧
          ∀ (s : ℕ) (o : Op), σ[s]? = some o →
            ∃ r, opResult D junk σ ω s = some r ∧ AnswerOK D σ r o) ∧
      IsRandomOrders coinLaw (fun k ω => D.orders ω k) ∧
      (∃ A : ℝ, 0 < A ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ s ≤ σ.length,
            AEMeasurable (fun ω => resident D junk σ ω s) coinLaw ∧
            ∃ g : Coins → ENNReal,
              (AEMeasurable g coinLaw ∧ AEMeasurable (fun ω => (unionSize D σ s ω : ENNReal)) coinLaw ∧
                  coinLaw.map g ≤ (4 : ENNReal) • coinLaw.map (fun ω => (unionSize D σ s ω : ENNReal))) ∧
              ∀ ω, resident D junk σ ω s ≤
                ENNReal.ofReal A * (1 + ENNReal.ofReal (DColl (coll σ s)) + g ω)) ∧
      ∀ C : ℝ, 1 ≤ C → ∃ M : ℝ, 0 < M ∧
        ∀ w : ℕ, 2 ≤ w → ∀ (junk : ℕ → ℕ → BitVec w) (σ : List Op), WellFormed σ →
          Admissible w σ → ∀ η : ℝ, (2 : ℝ) ^ (-((w : ℝ) ^ C)) ≤ η → η < 1 →
            ∀ (s : ℕ) (o : Op), σ[s]? = some o →
              ((∀ x, o = .delete x →
                ∃ g : Coins → ENNReal,
                  (AEMeasurable g coinLaw ∧ AEMeasurable (fun ω => (Grel (D.orders ω) (str σ x) (coll σ (s + 1)) : ENNReal)) coinLaw ∧
                  coinLaw.map g ≤ (4 : ENNReal) • coinLaw.map (fun ω => (Grel (D.orders ω) (str σ x) (coll σ (s + 1)) : ENNReal))) ∧
                  coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) + ENNReal.ofReal M * g ω <
                    max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤
                    ENNReal.ofReal (η / 2)) ∧
              ((∀ x, o ≠ .delete x) →
                coinLaw {ω | ENNReal.ofReal (M * timeBound σ s η o) <
                  max (opTime D junk σ ω s) (opTransient D junk σ ω s)} ≤ ENNReal.ofReal η) ∧
              (∀ x, o = .get x → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal (M * (1 + (str σ x).length)) ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal (M * lg (str σ x).length)) ∧
              (∀ x y, o = .equal x y → ∀ ω,
                opTime D junk σ ω s ≤ ENNReal.ofReal M ∧
                opTransient D junk σ ω s ≤ ENNReal.ofReal M)) := by
  obtain ⟨D, ⟨audit⟩⟩ := persistent_wordram_machine_audit
  exact costs_from_machine_audit D audit
