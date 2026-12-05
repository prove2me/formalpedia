-- Prove2me | solution 1 for StableFees.UserGain.expected_gain_le
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:02:53.482128+00:00
-- url     : https://prove2.me/submissions/01fa8572-47b2-4059-b865-e69d7ed8af93

import Mathlib
import Definitions.hex_3e.hex_f6.Def_StableFees_UserGain_Model

open MeasureTheory StableFees.UserGain

noncomputable def sfMinOn {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℝ) : ℝ :=
  if h : S.Nonempty then S.inf' h x else 0

lemma sf_mem {m k : ℕ} (x : Fin m → ℝ) (S : Finset (Fin m)) (hS : S.card = k) (h : S.Nonempty) :
    S.inf' h x ∈ {t : ℝ | k ≤ (Finset.univ.filter (fun j => t ≤ x j)).card} := by
  show k ≤ _
  rw [← hS]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Finset.inf'_le _ hj

lemma sf_bdd {m k : ℕ} (hk : 1 ≤ k) (x : Fin m → ℝ) :
    BddAbove {t : ℝ | k ≤ (Finset.univ.filter (fun j => t ≤ x j)).card} := by
  refine ⟨∑ j, |x j|, fun t ht => ?_⟩
  simp only [Set.mem_ofPred_eq] at ht
  have : 0 < (Finset.univ.filter (fun j => t ≤ x j)).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp this
  simp only [Finset.mem_filter] at hj
  exact hj.2.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |x j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)))

lemma sf_ne {m k : ℕ} (hkm : k ≤ m) : (Finset.univ.powersetCard k : Finset (Finset (Fin m))).Nonempty :=
  Finset.powersetCard_nonempty.mpr (by simpa using hkm)

lemma sf_kth_eq {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (x : Fin m → ℝ) :
    kthHighest x k = (Finset.univ.powersetCard k).sup' (sf_ne hkm) (fun S => sfMinOn S x) := by
  have key : ∀ S ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin m))),
      ∃ h : S.Nonempty, sfMinOn S x = S.inf' h x := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have h : S.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨h, by simp [sfMinOn, h]⟩
  unfold kthHighest
  apply le_antisymm
  · obtain ⟨S0, hS0⟩ := sf_ne (m := m) hkm
    obtain ⟨h0, e0⟩ := key S0 hS0
    apply csSup_le ⟨_, sf_mem x S0 (Finset.mem_powersetCard.mp hS0).2 h0⟩
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq ht
    have hSmem : S ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin m))) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    obtain ⟨h, e⟩ := key S hSmem
    refine le_trans ?_ (Finset.le_sup' (fun S => sfMinOn S x) hSmem)
    rw [e]
    apply Finset.le_inf'
    intro j hj
    have := hSsub hj
    simp only [Finset.mem_filter] at this
    exact this.2
  · apply Finset.sup'_le
    intro S hS
    obtain ⟨h, e⟩ := key S hS
    rw [e]
    exact le_csSup (sf_bdd hk x) (sf_mem x S (Finset.mem_powersetCard.mp hS).2 h)

lemma sf_meas {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    Measurable (fun x : Fin m → ℝ => kthHighest x k) := by
  have hF : ∀ S : Finset (Fin m), Measurable (fun x : Fin m → ℝ => sfMinOn S x) := by
    intro S
    unfold sfMinOn
    by_cases h : S.Nonempty
    · simp only [h, dite_true]
      have : Measurable (S.inf' h (fun j (x : Fin m → ℝ) => x j)) :=
        Finset.inf'_induction h _ (fun _f hf _g hg => hf.inf hg) fun j _ => measurable_pi_apply j
      convert this using 1
      ext x
      simp [Finset.inf'_apply]
    · simp only [h, dite_false]
      exact measurable_const
  have := Finset.measurable_sup' (sf_ne hkm) (f := fun S (x : Fin m → ℝ) => sfMinOn S x)
    (fun S _ => hF S)
  convert this using 1
  ext x
  rw [sf_kth_eq hk hkm x, Finset.sup'_apply]

lemma sf_bounds {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (Vbar : ℝ) (x : Fin m → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc 0 Vbar) : 0 ≤ kthHighest x k ∧ kthHighest x k ≤ Vbar := by
  rw [sf_kth_eq hk hkm x]
  have hS : ∀ S ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin m))),
      0 ≤ sfMinOn S x ∧ sfMinOn S x ≤ Vbar := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have h : S.Nonempty := Finset.card_pos.mp (by omega)
    simp only [sfMinOn, h, dite_true]
    obtain ⟨j, hj⟩ := h
    exact ⟨Finset.le_inf' _ _ (fun i _ => (hx i).1), (Finset.inf'_le _ hj).trans (hx j).2⟩
  obtain ⟨S0, hS0⟩ := sf_ne (m := m) hkm
  exact ⟨(hS S0 hS0).1.trans (Finset.le_sup' (fun S => sfMinOn S x) hS0),
    Finset.sup'_le _ _ (fun S hS' => (hS S hS').2)⟩

theorem solution (K m : ℕ) (hK : 2 ≤ K) (hm : K ≤ m)
    (Vbar : ℝ) (g : ℝ → ℝ) (ε : ℝ) (hg : ValueDensity Vbar g ε)
    (v : ℝ) (hv : v ∈ Set.Icc 0 Vbar) :
    (∀ b ∈ Set.Icc 0 Vbar, Integrable (fun x : Fin m → ℝ => payoff K v b x)
      (Measure.pi fun _ : Fin m => valueLaw Vbar g)) ∧
    Integrable (fun x : Fin m → ℝ => kthHighest x (K - 1) - kthHighest x K)
      (Measure.pi fun _ : Fin m => valueLaw Vbar g) ∧
    expectedGain K Vbar (valueLaw Vbar g) m v ≤
      ∫ x, (kthHighest x (K - 1) - kthHighest x K)
        ∂(Measure.pi fun _ : Fin m => valueLaw Vbar g) := by
  obtain ⟨hVbar, hcont, -, -, -⟩ := hg
  have : IsFiniteMeasure (valueLaw Vbar g) := by
    unfold valueLaw
    exact isFiniteMeasure_withDensity_ofReal (hcont.integrableOn_Icc).hasFiniteIntegral
  set μ := Measure.pi fun _ : Fin m => valueLaw Vbar g with hμ
  have hae1 : ∀ᵐ y ∂(valueLaw Vbar g), y ∈ Set.Icc 0 Vbar :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
  have hae : ∀ᵐ x ∂μ, ∀ j, x j ∈ Set.Icc 0 Vbar := by
    rw [Filter.eventually_all]
    intro j
    exact Measure.tendsto_eval_ae_ae.eventually hae1
  have hp := sf_meas (m := m) (k := K) (by omega) hm
  have hq := sf_meas (m := m) (k := K - 1) (by omega) (by omega)
  have hpb := fun x hx => sf_bounds (m := m) (k := K) (by omega) hm Vbar x hx
  have hqb := fun x hx => sf_bounds (m := m) (k := K - 1) (by omega) (by omega) Vbar x hx
  have hint : ∀ b ∈ Set.Icc 0 Vbar, Integrable (fun x : Fin m → ℝ => payoff K v b x) μ := by
    intro b hb
    refine Integrable.of_bound (C := Vbar) ?_ ?_
    · unfold payoff
      exact (Measurable.ite (measurableSet_lt hp measurable_const)
        (measurable_const.sub (measurable_const.min hq)) measurable_const).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      have := hqb x hx
      unfold payoff
      split_ifs
      · rw [Real.norm_eq_abs, abs_le]
        constructor
        · have := min_le_left b (kthHighest x (K - 1)); linarith [hv.1, hb.2]
        · have := le_min hb.1 this.1; linarith [hv.2]
      · simp [hVbar.le]
  have hsp : Integrable (fun x : Fin m → ℝ => kthHighest x (K - 1) - kthHighest x K) μ := by
    refine Integrable.of_bound (C := Vbar) (hq.sub hp).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    have := hqb x hx
    have := hpb x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine ⟨hint, hsp, ?_⟩
  unfold expectedGain
  have : Nonempty (Set.Icc (0 : ℝ) Vbar) := ⟨⟨0, le_refl 0, hVbar.le⟩⟩
  have hsup : (⨆ b : Set.Icc (0 : ℝ) Vbar, ∫ x, payoff K v (b : ℝ) x ∂μ) ≤
      (∫ x, payoff K v v x ∂μ) + ∫ x, (kthHighest x (K - 1) - kthHighest x K) ∂μ := by
    apply ciSup_le
    rintro ⟨b, hb⟩
    rw [← sub_le_iff_le_add', ← integral_sub (hint b hb) (hint v hv)]
    apply integral_mono_ae ((hint b hb).sub (hint v hv)) hsp
    filter_upwards [hae] with x hx
    -- pointwise bound
    have hpq : kthHighest x K ≤ kthHighest x (K - 1) := by
      unfold kthHighest
      apply csSup_le_csSup
      · exact sf_bdd (by omega) x
      · refine ⟨0, ?_⟩
        simp only [Set.mem_ofPred_eq]
        rw [Finset.filter_true_of_mem (fun j _ => (hx j).1), Finset.card_univ, Fintype.card_fin]
        exact hm
      · intro t ht
        simp only [Set.mem_ofPred_eq] at ht ⊢
        omega
    set p := kthHighest x K
    set q := kthHighest x (K - 1)
    have hbound : payoff K v b x ≤ max 0 (v - p) := by
      unfold payoff
      split_ifs with h
      · have : p ≤ min b q := le_min h.le hpq
        exact le_max_of_le_right (by linarith)
      · exact le_max_left _ _
    show payoff K v b x - payoff K v v x ≤ q - p
    have : max 0 (v - p) - payoff K v v x ≤ q - p := by
      unfold payoff
      split_ifs with h
      · rw [max_eq_right (by linarith)]
        have := min_le_right v q
        linarith
      · rw [max_eq_left (by linarith)]
        linarith
    linarith
  linarith
