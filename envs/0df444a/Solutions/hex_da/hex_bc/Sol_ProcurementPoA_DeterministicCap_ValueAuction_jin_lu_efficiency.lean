-- Prove2me | solution 1 for ProcurementPoA.DeterministicCap.ValueAuction.jin_lu_efficiency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:45:05.78761+00:00
-- url     : https://prove2.me/submissions/11957fb6-69e1-41ad-af84-bd6e15fccc7c

import Mathlib
import Definitions.hex_39.hex_16.Def_ProcurementPoA_DeterministicCap_ValueAuction
import Definitions.hex_c0.hex_2e.Def_ProcurementPoA_DeterministicCap_CapFormula
import Theorems.hex_97.hex_f9.Thm_JLPot_fw_bound

open MeasureTheory ProbabilityTheory

namespace CNAux
open ProcurementPoA.DeterministicCap

/-! ### Abstract tie-rule facts -/

section abstract
variable {n : ℕ} (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)

lemma sel_le_one (hn : ∀ b j, 0 ≤ sel b j) (hs : ∀ b, ∑ j, sel b j = 1) (b) (j) :
    sel b j ≤ 1 := by
  rw [← hs b]
  exact Finset.single_le_sum (fun k _ => hn b k) (Finset.mem_univ j)

lemma sel_eq_one (hn : ∀ b j, 0 ≤ sel b j) (hs : ∀ b, ∑ j, sel b j = 1)
    (hh : ∀ b j, 0 < sel b j → ∀ k, b k ≤ b j) (b) (j) (hj : ∀ k, k ≠ j → b k < b j) :
    sel b j = 1 := by
  rw [← hs b, Finset.sum_eq_single j]
  · intro k _ hk
    rcases (hn b k).lt_or_eq with h | h
    · have := hh b k h j
      have := hj k hk
      linarith
    · exact h.symm
  · intro h; exact absurd (Finset.mem_univ j) h

lemma sel_upd_mono (hn : ∀ b j, 0 ≤ sel b j) (hs : ∀ b, ∑ j, sel b j = 1)
    (hh : ∀ b j, 0 < sel b j → ∀ k, b k ≤ b j) (bs : Fin (n + 1) → ℝ) (j) {a a' : ℝ}
    (haa : a ≤ a') :
    sel (Function.update bs j a) j ≤ sel (Function.update bs j a') j := by
  rcases haa.lt_or_eq with hlt | heq
  · rcases (hn (Function.update bs j a) j).lt_or_eq with h | h
    · have hall := hh _ j h
      have : sel (Function.update bs j a') j = 1 := by
        apply sel_eq_one sel hn hs hh
        intro k hk
        have := hall k
        simp only [Function.update_self, Function.update_of_ne hk] at this ⊢
        linarith
      rw [this]; exact sel_le_one sel hn hs _ _
    · rw [← h]; exact hn _ _
  · rw [heq]

variable (μ : Fin (n + 1) → Measure (ℝ × ℝ))

lemma winProb_nonneg (hn : ∀ b j, 0 ≤ sel b j) (j) (a : ℝ) : 0 ≤ JLPot.winProb μ sel j a := by
  unfold JLPot.winProb
  split_ifs
  · exact integral_nonneg fun _ => hn _ _
  · exact le_rfl

lemma winProb_mono [∀ k, IsProbabilityMeasure (μ k)] (hm : ∀ j, Measurable fun b => sel b j)
    (hn : ∀ b j, 0 ≤ sel b j) (hs : ∀ b, ∑ j, sel b j = 1)
    (hh : ∀ b j, 0 < sel b j → ∀ k, b k ≤ b j) (j) : Monotone (JLPot.winProb μ sel j) := by
  intro a a' haa
  have hint : ∀ c : ℝ, Integrable (fun bs => sel (Function.update bs j c) j)
      (Measure.pi fun k => (μ k).map Prod.snd) := by
    intro c
    have : ∀ k, IsProbabilityMeasure ((μ k).map Prod.snd) := fun k =>
      Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
    refine Integrable.of_bound ((hm j).comp (by fun_prop)).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun bs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn _ _)]; exact sel_le_one sel hn hs _ _
  unfold JLPot.winProb
  by_cases ha : 0 ≤ a
  · rw [if_pos ha, if_pos (ha.trans haa)]
    exact integral_mono (hint a) (hint a') fun bs => sel_upd_mono sel hn hs hh bs j haa
  · rw [if_neg ha]
    split_ifs
    · exact integral_nonneg fun _ => hn _ _
    · exact le_rfl

/-- Rational best response upgrades to real best response. -/
lemma br_of_rat (W : ℝ → ℝ) (hW : Monotone W) (hW0 : ∀ a, 0 ≤ W a) (x y : ℝ) (hyx : y ≤ x)
    (hq : ∀ q : ℚ, (x - q) * W q ≤ (x - y) * W y) (a : ℝ) :
    (x - a) * W a ≤ (x - y) * W y := by
  have hR : 0 ≤ (x - y) * W y := mul_nonneg (by linarith) (hW0 y)
  by_cases hxa : x - a ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hxa (hW0 a)) hR
  push Not at hxa
  by_contra hcon
  push Not at hcon
  have hWa : 0 < W a := by
    by_contra h0
    have : W a = 0 := le_antisymm (not_lt.mp h0) (hW0 a)
    rw [this, mul_zero] at hcon; linarith
  set δ := ((x - a) * W a - (x - y) * W y) / W a with hδ
  have hδpos : 0 < δ := div_pos (by linarith) hWa
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < min x (a + δ) from lt_min (by linarith) (by linarith))
  have hqx : (q : ℝ) < x := lt_of_lt_of_le hq2 (min_le_left _ _)
  have hqd : (q : ℝ) < a + δ := lt_of_lt_of_le hq2 (min_le_right _ _)
  have h1 := hq q
  have h2 : (x - q) * W a ≤ (x - q) * W q := mul_le_mul_of_nonneg_left (hW hq1.le) (by linarith)
  have h3 : (q - a) * W a < δ * W a := mul_lt_mul_of_pos_right (by linarith) hWa
  have h4 : δ * W a = (x - a) * W a - (x - y) * W y := by
    rw [hδ]; field_simp
  nlinarith
end abstract


/-! ### The model in value–bid form -/

section model
variable {n : ℕ}

noncomputable def selR (τ : ValueAuction.TieRule n) (b : Suppliers n → ℝ) (j : Suppliers n) : ℝ :=
  (τ.select b {j}).toReal

noncomputable def mu (D : IndependentTypes n) (σ : MixedProfile n) (v : Suppliers n → ℝ → ℝ)
    (j : Suppliers n) : Measure (ℝ × ℝ) :=
  (D.law j ⊗ₘ σ.bid j).map (fun p => (v j p.1, p.2))

lemma selR_meas (τ : ValueAuction.TieRule n) (j : Suppliers n) : Measurable fun b => selR τ b j :=
  (τ.select.measurable_coe (measurableSet_singleton j)).ennreal_toReal

lemma selR_nonneg (τ : ValueAuction.TieRule n) (b) (j) : 0 ≤ selR τ b j := ENNReal.toReal_nonneg

lemma selR_sum (τ : ValueAuction.TieRule n) (b) : ∑ j, selR τ b j = 1 := by
  unfold selR
  rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _), sum_measure_singleton]
  simp

lemma selR_highest (τ : ValueAuction.TieRule n) (b) (j) (h : 0 < selR τ b j) :
    ∀ k, b k ≤ b j := by
  by_contra hc
  have h0 : τ.select b {j} = 0 := by
    have := τ.highest_only b
    rw [ae_iff] at this
    refine measure_mono_null ?_ this
    intro i hi
    rw [Set.mem_singleton_iff] at hi
    subst hi
    exact hc
  simp [selR, h0] at h

lemma mu_prob (D : IndependentTypes n) (σ : MixedProfile n) (v : Suppliers n → ℝ → ℝ)
    (hvm : ∀ i, Measurable (v i)) (j) : IsProbabilityMeasure (mu D σ v j) :=
  Measure.isProbabilityMeasure_map (((hvm j).comp measurable_fst).prodMk measurable_snd).aemeasurable

lemma mu_snd (D : IndependentTypes n) (σ : MixedProfile n) (v : Suppliers n → ℝ → ℝ)
    (hvm : ∀ i, Measurable (v i)) (j) : (mu D σ v j).map Prod.snd = marginalBidLaw D σ j := by
  unfold mu marginalBidLaw
  have hψ : Measurable (fun p : ℝ × ℝ => (v j p.1, p.2)) :=
    ((hvm j).comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map measurable_snd hψ, ← Measure.snd_compProd]
  rfl

lemma winProb_eq (D : IndependentTypes n) (τ : ValueAuction.TieRule n) (σ : MixedProfile n)
    (v : Suppliers n → ℝ → ℝ) (hvm : ∀ i, Measurable (v i)) (j) (a : ℝ) :
    JLPot.winProb (mu D σ v) (selR τ) j a = (ValueAuction.interimWin D τ σ j a).toReal := by
  unfold JLPot.winProb ValueAuction.interimWin
  split_ifs
  · have : (fun k => (mu D σ v k).map Prod.snd) = marginalBidLaw D σ := funext (mu_snd D σ v hvm)
    rw [this]
    unfold selR
    rw [integral_toReal]
    · exact ((τ.select.measurable_coe (measurableSet_singleton j)).comp (by fun_prop)).aemeasurable
    · exact Filter.Eventually.of_forall fun _ => measure_lt_top _ _
  · simp


lemma good (D : IndependentTypes n) (τ : ValueAuction.TieRule n) (σ : MixedProfile n)
    (v : Suppliers n → ℝ → ℝ) (V : ℝ) (hvm : ∀ i, Measurable (v i))
    (hv : ∀ i, ∀ c ∈ D.types i, v i c ∈ Set.Icc 0 V) (heq : ValueAuction.IsBNE D τ σ v) (j) :
    ∀ᵐ p ∂(mu D σ v j), 0 ≤ p.1 ∧ p.1 ≤ V ∧ p.2 ≤ p.1 ∧
      ∀ a, (p.1 - a) * JLPot.winProb (mu D σ v) (selR τ) j a ≤
        (p.1 - p.2) * JLPot.winProb (mu D σ v) (selR τ) j p.2 := by
  have := mu_prob D σ v hvm
  have hWm : Monotone (JLPot.winProb (mu D σ v) (selR τ) j) :=
    winProb_mono (selR τ) (mu D σ v) (selR_meas τ) (selR_nonneg τ) (selR_sum τ) (selR_highest τ) j
  have hW0 : ∀ a, 0 ≤ JLPot.winProb (mu D σ v) (selR τ) j a :=
    winProb_nonneg (selR τ) (mu D σ v) (selR_nonneg τ) j
  have hWmeas : Measurable (JLPot.winProb (mu D σ v) (selR τ) j) := hWm.measurable
  have hψ : Measurable (fun p : ℝ × ℝ => (v j p.1, p.2)) :=
    ((hvm j).comp measurable_fst).prodMk measurable_snd
  let P : ℝ × ℝ → Prop := fun p => 0 ≤ p.1 ∧ p.1 ≤ V ∧ p.2 ≤ p.1 ∧
    ∀ q : ℚ, (p.1 - q) * JLPot.winProb (mu D σ v) (selR τ) j q ≤
      (p.1 - p.2) * JLPot.winProb (mu D σ v) (selR τ) j p.2
  have hPm : MeasurableSet {p | P p} := by
    simp only [P, Set.ofPred_and, Set.ofPred_forall]
    refine (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_snd measurable_fst).inter
      (MeasurableSet.iInter fun q => measurableSet_le (by fun_prop)
        ((measurable_fst.sub measurable_snd).mul (hWmeas.comp measurable_snd)))))
  have hP : ∀ᵐ p ∂(mu D σ v j), P p := by
    unfold mu
    rw [ae_map_iff hψ.aemeasurable hPm]
    apply Measure.ae_compProd_of_ae_ae (p := fun x => P (v j x.1, x.2)) (hψ hPm)
    have hT : ∀ᵐ c ∂(D.law j), c ∈ D.types j := by
      rw [ae_iff]; exact D.concentrated j
    filter_upwards [hT] with c hc
    filter_upwards [heq.1 j c hc, heq.2 j c hc] with b hb hbr
    refine ⟨(hv j c hc).1, (hv j c hc).2, hb, fun q => ?_⟩
    have := hbr q
    simp only [ValueAuction.utility, ← winProb_eq D τ σ v hvm] at this
    exact this
  filter_upwards [hP] with p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, br_of_rat _ hWm hW0 p.1 p.2 hp.2.2.1 hp.2.2.2⟩

lemma ofReal_max0 (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

lemma welfare_le (τ : ValueAuction.TieRule n) (v : Suppliers n → ℝ → ℝ)
    (x : Suppliers n → ℝ × ℝ) :
    ENNReal.ofReal (JLPot.welfare (selR τ) (fun i => (v i (x i).1, (x i).2))) ≤
      ValueAuction.welfare τ v x := by
  unfold JLPot.welfare ValueAuction.welfare
  dsimp only
  refine le_trans (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => le_max_left _ (0:ℝ))) ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ofReal_max0]
  split_ifs
  · unfold selR
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · simp

lemma maxVal_meas : Measurable (JLPot.maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (JLPot.maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j (x : Fin (n + 1) → ℝ × ℝ) => (x j).1) := by
    funext x; simp [JLPot.maxVal, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ fun j _ => measurable_fst.comp (measurable_pi_apply j)

lemma welfare_meas (τ : ValueAuction.TieRule n) :
    Measurable (JLPot.welfare (selR τ) : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  unfold JLPot.welfare
  refine Finset.measurable_sum _ fun j _ => Measurable.ite
    (measurableSet_le measurable_const (measurable_snd.comp (measurable_pi_apply j)))
    ((measurable_fst.comp (measurable_pi_apply j)).mul ((selR_meas τ j).comp
      (measurable_pi_lambda _ fun k => measurable_snd.comp (measurable_pi_apply k))))
    measurable_const

end model

end CNAux

open CNAux in
theorem solution
    {n : ℕ} (D : ProcurementPoA.DeterministicCap.IndependentTypes n)
    (τ : ProcurementPoA.DeterministicCap.ValueAuction.TieRule n)
    (σ : ProcurementPoA.DeterministicCap.MixedProfile n) (V : ℝ)
    (v : ProcurementPoA.DeterministicCap.Suppliers n → ℝ → ℝ) (hV : 0 ≤ V)
    (hvmeas : ∀ i, Measurable (v i))
    (hv : ∀ i, ∀ c ∈ D.types i, v i c ∈ Set.Icc 0 V)
    (heq : ProcurementPoA.DeterministicCap.ValueAuction.IsBNE D τ σ v) :
    ENNReal.ofReal (1 - ProcurementPoA.DeterministicCap.epsilon) *
        ∫⁻ c, ENNReal.ofReal (ProcurementPoA.DeterministicCap.ValueAuction.highest
          (fun i => v i (c i))) ∂(ProcurementPoA.DeterministicCap.typeLaw D) ≤
      ∫⁻ x, ProcurementPoA.DeterministicCap.ValueAuction.welfare τ v x
        ∂(ProcurementPoA.DeterministicCap.playLaw D σ) := by
  open ProcurementPoA.DeterministicCap in
  have := mu_prob D σ v hvmeas
  have hFP : JLPot.FPEq (mu D σ v) (selR τ) V :=
    { prob := mu_prob D σ v hvmeas
      sel_meas := selR_meas τ
      sel_nonneg := selR_nonneg τ
      sel_sum := selR_sum τ
      sel_highest := selR_highest τ
      good := good D τ σ v V hvmeas hv heq }
  have key := JLPot.fw_bound (mu D σ v) (selR τ) V hFP
  have hψ : ∀ i, Measurable (fun p : ℝ × ℝ => (v i p.1, p.2)) := fun i =>
    ((hvmeas i).comp measurable_fst).prodMk measurable_snd
  have hΦ : Measurable (fun x : Suppliers n → ℝ × ℝ => fun i => (v i (x i).1, (x i).2)) :=
    measurable_pi_lambda _ fun i => (hψ i).comp (measurable_pi_apply i)
  have hπ : Measurable (fun x : Suppliers n → ℝ × ℝ => fun i => (x i).1) :=
    measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)
  have hs1 : ∀ i, SigmaFinite ((D.law i ⊗ₘ σ.bid i).map (fun p : ℝ × ℝ => (v i p.1, p.2))) :=
    fun i => by have := mu_prob D σ v hvmeas i; unfold mu at this; infer_instance
  have hs2 : ∀ i, SigmaFinite ((D.law i ⊗ₘ σ.bid i).map (fun p : ℝ × ℝ => p.1)) := fun i => by
    have : IsProbabilityMeasure ((D.law i ⊗ₘ σ.bid i).map (fun p : ℝ × ℝ => p.1)) :=
      Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    infer_instance
  have hpi : Measure.pi (mu D σ v) = (playLaw D σ).map (fun x i => (v i (x i).1, (x i).2)) := by
    unfold playLaw
    rw [Measure.pi_map_pi (f := fun i (p : ℝ × ℝ) => (v i p.1, p.2)) (fun i => (hψ i).aemeasurable)]
    rfl
  have htype : typeLaw D = (playLaw D σ).map (fun x i => (x i).1) := by
    unfold playLaw typeLaw
    rw [Measure.pi_map_pi (f := fun _ (p : ℝ × ℝ) => p.1) (fun i => measurable_fst.aemeasurable)]
    congr 1; funext i; exact (Measure.fst_compProd _ _).symm
  have hae : ∀ᵐ x ∂(Measure.pi (mu D σ v)), ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ V := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ q ∂(mu D σ v i), 0 ≤ q.1 ∧ q.1 ≤ V := (hFP.good i).mono fun q hq => ⟨hq.1, hq.2.1⟩
    exact (Measure.tendsto_eval_ae_ae (μ := mu D σ v) (i := i)).eventually h1
  have hmax_nn : ∀ᵐ x ∂(Measure.pi (mu D σ v)), 0 ≤ JLPot.maxVal x ∧ JLPot.maxVal x ≤ V := by
    filter_upwards [hae] with x hx
    refine ⟨le_trans (hx 0).1 (Finset.le_sup' (fun j => (x j).1) (Finset.mem_univ 0)), ?_⟩
    exact Finset.sup'_le _ _ fun i _ => (hx i).2
  have hint : Integrable JLPot.maxVal (Measure.pi (mu D σ v)) := by
    refine Integrable.of_bound maxVal_meas.aestronglyMeasurable V ?_
    filter_upwards [hmax_nn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
  have hL : ∫⁻ c, ENNReal.ofReal (ValueAuction.highest (fun i => v i (c i))) ∂(typeLaw D) =
      ENNReal.ofReal (∫ x, JLPot.maxVal x ∂(Measure.pi (mu D σ v))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (hmax_nn.mono fun x hx => hx.1), hpi,
      lintegral_map maxVal_meas.ennreal_ofReal hΦ, htype,
      lintegral_map (Measurable.ennreal_ofReal ?_) hπ]
    · rfl
    · have : (fun c : Suppliers n → ℝ => ValueAuction.highest (fun i => v i (c i))) =
          Finset.univ.sup' Finset.univ_nonempty (fun j (c : Suppliers n → ℝ) => v j (c j)) := by
        funext c; simp [ValueAuction.highest, Finset.sup'_apply]
      rw [this]
      exact Finset.measurable_sup' _ fun j _ => (hvmeas j).comp (measurable_pi_apply j)
  have hwel_nn : ∀ᵐ x ∂(Measure.pi (mu D σ v)), 0 ≤ JLPot.welfare (selR τ) x := by
    filter_upwards [hae] with x hx
    unfold JLPot.welfare
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact mul_nonneg (hx i).1 (selR_nonneg τ _ _)
    · exact le_rfl
  have hR : ENNReal.ofReal (∫ x, JLPot.welfare (selR τ) x ∂(Measure.pi (mu D σ v))) ≤
      ∫⁻ x, ValueAuction.welfare τ v x ∂(playLaw D σ) := by
    calc ENNReal.ofReal (∫ x, JLPot.welfare (selR τ) x ∂(Measure.pi (mu D σ v)))
        ≤ ∫⁻ x, ENNReal.ofReal (JLPot.welfare (selR τ) x) ∂(Measure.pi (mu D σ v)) := by
          by_cases hi : Integrable (JLPot.welfare (selR τ)) (Measure.pi (mu D σ v))
          · rw [ofReal_integral_eq_lintegral_ofReal hi hwel_nn]
          · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le
      _ = ∫⁻ x, ENNReal.ofReal (JLPot.welfare (selR τ) (fun i => (v i (x i).1, (x i).2)))
            ∂(playLaw D σ) := by
          rw [hpi, lintegral_map (welfare_meas τ).ennreal_ofReal hΦ]
      _ ≤ _ := lintegral_mono fun x => welfare_le τ v x
  have hε : 0 ≤ 1 - epsilon := by
    unfold epsilon
    have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  rw [hL, ← ENNReal.ofReal_mul hε]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hR
  exact key
