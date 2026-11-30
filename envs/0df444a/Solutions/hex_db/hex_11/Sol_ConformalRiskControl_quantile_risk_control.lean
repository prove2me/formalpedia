-- Prove2me | solution 1 for ConformalRiskControl.quantile_risk_control
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:05:23.559173+00:00
-- url     : https://prove2.me/submissions/838a96e1-74b7-4d0d-a419-e7d4f3aadffa

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

open MeasureTheory ProbabilityTheory Filter

namespace ConformalRiskControl

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (Λ : Set ℝ) (hΛ : IsCompact Λ)
    (hΛne : Λ.Nonempty) (B α : ℝ) (hαB : α < B) (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (L : Fin (n + 1) → Ω → ℝ → ℝ)
    (hexch : IsExchangeable P Λ L) (hanti : ∀ i ω, AntitoneOn (L i ω) Λ)
    (hrc : ∀ i ω, IsRightContOn Λ (L i ω)) (h5 : ∀ᵐ ω ∂P, ∀ i, LossBounds Λ B α (L i ω)) :
    quantile P (fun ω =>
        L (Fin.last n) ω (lhatQuantile Λ α β (fun i : Fin n => L i.castSucc ω))) β ≤ α := by
  classical
  have hantiBad (i : Fin (n+1)) (ω : Ω) : AntitoneOn (fun x => if α < L i ω x then (1:ℝ) else 0) Λ := by
    intro x hx y hy hxy
    have H := hanti i ω hx hy hxy
    dsimp only
    split_ifs <;> linarith
  have hrcBad (i : Fin (n+1)) (ω : Ω) : IsRightContOn Λ (fun x => if α < L i ω x then (1:ℝ) else 0) := by
    intro x hx
    by_cases H : α < L i ω x
    · apply (continuousWithinAt_const (b := (1:ℝ))).congr_of_eventuallyEq
      · filter_upwards [(hrc i ω x hx).tendsto.eventually (lt_mem_nhds H)] with y hy
        exact if_pos hy
      · exact if_pos H
    · apply (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact if_neg (not_lt.mpr ((hanti i ω hx hy.1 hy.2).trans (not_lt.mp H)))
      · exact if_neg H
  have control (B α : ℝ) (hαB : α < B) (L : Fin (n + 1) → Ω → ℝ → ℝ)
    (hexch : IsExchangeable P Λ L) (hanti : ∀ i ω, AntitoneOn (L i ω) Λ)
    (hrc : ∀ i ω, IsRightContOn Λ (L i ω)) (h5 : ∀ᵐ ω ∂P, ∀ i, LossBounds Λ B α (L i ω)) :
      ENNReal.ofReal (B-α) ≤ ∫⁻ ω, ENNReal.ofReal (B - L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω))) ∂P := by
    classical
    have attain (f : ℝ → ℝ) (hr : IsRightContOn Λ f) (S : Set ℝ)
        (hS : S = {x ∈ Λ | f x ≤ α}) (hne : S.Nonempty) : sInf S ∈ S := by
      have sub : S ⊆ Λ := fun x hx => (hS ▸ hx : x ∈ {x ∈ Λ | f x ≤ α}).1
      have bd := hΛ.bddBelow.mono sub
      have hcl := csInf_mem_closure hne bd
      have hx := (closure_minimal sub hΛ.isClosed) hcl
      have hc := (hr _ hx).mono (show S ⊆ Λ ∩ Set.Ici (sInf S) from
        fun x h => ⟨sub h, csInf_le bd h⟩)
      nth_rw 1 [hS]
      exact ⟨hx, hc.closure_le hcl continuousWithinAt_const (fun x h => (hS ▸ h : x ∈ {x ∈ Λ | f x ≤ α}).2)⟩
    have hcomp (ω : Ω) (hb : ∀ i, LossBounds Λ B α (L i ω)) (x : ℝ) (hx : x ∈ Λ) :
        empRisk (fun i => L i ω) x ≤ (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x+B/(n+1) := by
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have H := (hb (Fin.last n)).1 x hx
      unfold empRisk
      rw [Fin.sum_univ_castSucc]
      push_cast
      field_simp [hn']
      nlinarith
    let full (ω : Ω) := {x ∈ Λ | empRisk (fun i => L i ω) x ≤ α}
    have hdet (ω : Ω) (hb : ∀ i, LossBounds Λ B α (L i ω)) :
        sInf (full ω) ∈ full ω ∧
        L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω)) ≤
          L (Fin.last n) ω (sInf (full ω)) := by
      have htop := hΛ.sSup_mem hΛne
      have hne : (full ω).Nonempty := by
        refine ⟨sSup Λ,htop,?_⟩
        apply (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).2
        calc
          _ ≤ ∑ _ : Fin (n+1), α := Finset.sum_le_sum fun i _ => (hb i).2
          _ = _ := by simp [mul_comm]
      have hrcF : IsRightContOn Λ (empRisk (fun i => L i ω)) := by
        intro x hx
        apply ContinuousWithinAt.div_const
        exact tendsto_finsetSum _ (fun i _ => (hrc i ω x hx).tendsto)
      have hmin := attain _ hrcF (full ω) rfl hne
      refine ⟨hmin, ?_⟩
      let S := {x ∈ Λ | (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x + B/(n+1) ≤ α}
      have sub : S ⊆ full ω := fun x hx => ⟨hx.1,(hcomp ω hb x hx.1).trans hx.2⟩
      have subΛ : full ω ⊆ Λ := fun _ h => h.1
      change L (Fin.last n) ω (infOrMax Λ S) ≤ _
      unfold infOrMax
      split_ifs with hs
      · have H := csInf_mem_closure hs (hΛ.bddBelow.mono (sub.trans subΛ))
        apply hanti _ _ hmin.1 (closure_minimal (sub.trans subΛ) hΛ.isClosed H)
        exact le_csInf hs fun x hx => csInf_le (hΛ.bddBelow.mono subΛ) (sub hx)
      · exact hanti _ _ hmin.1 htop (le_csSup hΛ.bddAbove hmin.1)
    have htop : sSup Λ ∈ Λ := hΛ.sSup_mem hΛne
    let top : Λ := ⟨sSup Λ, htop⟩
    let d (q : ℚ) : Λ :=
      if hq : (Λ ∩ Set.Iic (q : ℝ)).Nonempty then
        ⟨sSup (Λ ∩ Set.Iic (q : ℝ)), ((hΛ.inter_right isClosed_Iic).sSup_mem hq).1⟩
      else
        top
    have hd_sandwich {x : ℝ} (hx : x ∈ Λ) {q : ℚ} (hxq : x ≤ (q : ℝ)) :
        x ≤ (d q : ℝ) ∧ (d q : ℝ) ≤ (q : ℝ) := by
      have hne_q : (Λ ∩ Set.Iic (q : ℝ)).Nonempty := ⟨x, hx, hxq⟩
      have hcomp_q : IsCompact (Λ ∩ Set.Iic (q : ℝ)) := hΛ.inter_right isClosed_Iic
      have hd_eq : (d q : ℝ) = sSup (Λ ∩ Set.Iic (q : ℝ)) := by dsimp [d]; rw [dif_pos hne_q]
      rw [hd_eq]
      exact ⟨le_csSup hcomp_q.bddAbove ⟨hx, hxq⟩, (hcomp_q.sSup_mem hne_q).2⟩
    let Φ (i : Fin (n + 1)) (z : Fin (n + 1) → Λ → ℝ) : ENNReal :=
      ⨅ q : ℚ,
        if (∑ j : Fin (n + 1), z j (d q)) / ((n + 1 : ℕ) : ℝ) ≤ α then
          ENNReal.ofReal (B - z i (d q))
        else
          ENNReal.ofReal (B - z i top)
    have hmeas_eval (j : Fin (n + 1)) (x : Λ) :
        Measurable fun z : Fin (n + 1) → Λ → ℝ => z j x :=
      (measurable_pi_apply x).comp (measurable_pi_apply j)
    have hmeas_Φ (i : Fin (n + 1)) : Measurable (Φ i) := by
      refine Measurable.iInf fun q => Measurable.ite ?_ ?_ ?_
      · exact measurableSet_le
          ((Finset.univ.measurable_sum fun j _ => hmeas_eval j (d q)).div_const _)
          measurable_const
      · exact (measurable_const.sub (hmeas_eval i (d q))).ennreal_ofReal
      · exact (measurable_const.sub (hmeas_eval i top)).ennreal_ofReal
    let Z_map (ω : Ω) : Fin (n + 1) → Λ → ℝ := fun j (x : Λ) => L j ω x
    have hmeas_Z : Measurable Z_map :=
      measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 j x.1 x.2
    have hmeas_Z_perm (σ : Equiv.Perm (Fin (n + 1))) :
        Measurable (fun ω j (x : Λ) => L (σ j) ω x) :=
      measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 (σ j) x.1 x.2
    have hΦ_eq (ω : Ω) (hb : ∀ j, LossBounds Λ B α (L j ω)) (i : Fin (n + 1)) :
        Φ i (Z_map ω) = ENNReal.ofReal (B - L i ω (sInf (full ω))) := by
      have hmin := (hdet ω hb).1
      refine le_antisymm ?_ ?_
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        let x := sInf (full ω)
        obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.1 (hrc i ω x hmin.1) _ hε'
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+δ by linarith)
        have hd := hd_sandwich hmin.1 hq.le
        have hdist : dist (d q : ℝ) x < δ := by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd.1)]; linarith [hd.2]
        have hv := H ⟨(d q).2,hd.1⟩ hdist
        rw [Real.dist_eq, abs_lt] at hv
        have hf : (∑ j, Z_map ω j (d q)) / ((n+1:ℕ):ℝ) ≤ α :=
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hanti j ω hmin.1 (d q).2 hd.1) (by positivity)).trans hmin.2
        unfold Φ
        refine (iInf_le _ q).trans ?_
        rw [if_pos hf]
        calc
          _ ≤ ENNReal.ofReal ((B - L i ω x) + (ε:ℝ)) := ENNReal.ofReal_le_ofReal (by change B - L i ω (d q) ≤ _; linarith [hv.1])
          _ ≤ _ := by simpa [x] using ENNReal.ofReal_add_le (p := B-L i ω x) (q := (ε:ℝ))
      · apply le_iInf
        intro q
        split_ifs with hf
        · apply ENNReal.ofReal_le_ofReal
          exact sub_le_sub_left (hanti i ω hmin.1 (d q).2 (csInf_le (hΛ.bddBelow.mono (fun _ h => h.1 : full ω ⊆ Λ)) ⟨(d q).2,hf⟩)) B
        · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hanti i ω hmin.1 htop (le_csSup hΛ.bddAbove hmin.1)) B)
    let D (i : Fin (n+1)) := ∫⁻ ω, Φ i (Z_map ω) ∂P
    have heq (i : Fin (n+1)) : D i = D (Fin.last n) := by
      let σ := Equiv.swap (Fin.last n) i
      have hs (ω : Ω) : Φ (Fin.last n) (fun j x => L (σ j) ω x) = Φ i (Z_map ω) := by
        unfold Φ
        congr 1
        funext q
        simp only [Z_map, σ, Equiv.swap_apply_left]
        rw [Equiv.sum_comp (Equiv.swap (Fin.last n) i) (fun j => L j ω (d q))]
      unfold D
      simp_rw [← hs]
      rw [← lintegral_map (hmeas_Φ _) (hmeas_Z_perm σ), hexch.2 σ, lintegral_map (hmeas_Φ _) hmeas_Z]
    let k : ENNReal := (n+1:ℕ)
    let c := ENNReal.ofReal (B-α)
    have hsum : ∀ᵐ ω ∂P, k*c ≤ ∑ i, Φ i (Z_map ω) := by
      filter_upwards [h5] with ω hb
      simp_rw [hΦ_eq ω hb]
      let x := sInf (full ω)
      have hm := (hdet ω hb).1
      have H := (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).1 hm.2
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 ((hb i).1 _ hm.1))]
      have R : ((n+1:ℕ):ℝ)*(B-α) ≤ ∑ i, (B - L i ω (sInf (full ω))) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      simpa only [k,c, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity : 0 ≤ ((n+1:ℕ):ℝ))] using ENNReal.ofReal_le_ofReal R
    have H := lintegral_mono_ae hsum
    rw [lintegral_const, measure_univ, mul_one, lintegral_finsetSum Finset.univ (f := fun i ω => Φ i (Z_map ω)) (fun i _ => (hmeas_Φ i).comp hmeas_Z)] at H
    change k*c ≤ ∑ i, D i at H
    have H' : c ≤ D (Fin.last n) := by
      apply (ENNReal.mul_le_mul_iff_right (a := k) (by simp [k]) (by simp [k])).1
      calc
        _ ≤ _ := H
        _ = _ := by simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, k]
    let X (ω : Ω) := L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω))
    have HH : c ≤ ∫⁻ ω, ENNReal.ofReal (B-X ω) ∂P := by
      refine H'.trans (lintegral_mono_ae ?_)
      filter_upwards [h5] with ω hb
      rw [hΦ_eq ω hb]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hdet ω hb).2 B)
    exact HH
  let I (i : Fin (n+1)) (ω : Ω) (x : ℝ) : ℝ := if α < L i ω x then 1 else 0
  let F (z : Fin (n+1) → Λ → ℝ) (i : Fin (n+1)) (x : Λ) : ℝ := if α < z i x then 1 else 0
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro x
    exact measurable_const.ite (measurableSet_lt measurable_const ((measurable_pi_apply x).comp (measurable_pi_apply i))) measurable_const
  have he : IsExchangeable P Λ I := by
    constructor
    · intro i x hx
      exact measurable_const.ite (measurableSet_lt measurable_const (hexch.1 i x hx)) measurable_const
    · intro σ
      have hm (s : Equiv.Perm (Fin (n+1))) : Measurable (fun ω i (x : Λ) => L (s i) ω x) :=
        measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun x => hexch.1 _ _ x.2
      have H := congrArg (Measure.map F) (hexch.2 σ)
      rw [Measure.map_map hF (hm σ), Measure.map_map hF (show Measurable (fun ω i (x : Λ) => L i ω x) from hm 1)] at H
      exact H
  have hb : ∀ᵐ ω ∂P, ∀ i, LossBounds Λ 1 (1-β) (I i ω) := by
    filter_upwards [h5] with ω h i
    constructor
    · intro x hx
      dsimp only [I]
      split <;> norm_num
    · simp [I, not_lt.mpr (h i).2, hβ₁]
  let t (ω : Ω) := lhatQuantile Λ α β (fun i : Fin n => L i.castSucc ω)
  have ht (ω : Ω) : lhat Λ 1 (1-β) (fun i : Fin n => I i.castSucc ω) = t ω := by
    unfold t lhatQuantile lhat empRisk
    congr 1
    ext x
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Set.mem_setOf_eq, I]
    have eqc (v : ℝ) : (n:ℝ)/(n+1)*(v/n) = 1/(n+1)*v := by
      field_simp [hn'] <;> ring
    rw [eqc]
  let X (ω : Ω) := L (Fin.last n) ω (t ω)
  have H := control 1 (1-β) (by linarith) I he hantiBad hrcBad hb
  simp only [ht, sub_sub_cancel] at H
  have hprob : ENNReal.ofReal β ≤ P {ω | X ω ≤ α} := by
    refine H.trans ((lintegral_mono fun ω => ?_).trans (lintegral_indicator_one_le {ω | X ω ≤ α}))
    change ENNReal.ofReal (1 - (if α < X ω then (1:ℝ) else 0)) ≤ _
    by_cases hx : X ω ≤ α
    · simp [hx, not_lt.mpr hx, Set.indicator]
    · simp [hx, lt_of_not_ge hx, Set.indicator]
  let Y (ω : Ω) := L (Fin.last n) ω (sSup Λ)
  have hm : Measurable Y := hexch.1 _ _ (hΛ.sSup_mem hΛne)
  have hYX (ω : Ω) : Y ω ≤ X ω := by
    have hmem (S : Set ℝ) (hs : S ⊆ Λ) : infOrMax Λ S ∈ Λ := by
      unfold infOrMax
      split_ifs with h
      · exact closure_minimal hs hΛ.isClosed (csInf_mem_closure h (hΛ.bddBelow.mono hs))
      · exact hΛ.sSup_mem hΛne
    have ht' : t ω ∈ Λ := hmem _ (fun _ h => h.1)
    exact hanti _ _ ht' (hΛ.sSup_mem hΛne) (le_csSup hΛ.bddAbove ht')
  haveI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hm.aemeasurable
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot (P.map Y)).eventually (gt_mem_nhds hβ₀)).exists
  apply csInf_le
  · refine ⟨a, fun x hx => le_of_not_gt fun hxa => ?_⟩
    change β ≤ (P {ω | X ω ≤ x}).toReal at hx
    change cdf (P.map Y) a < β at ha
    rw [cdf_eq_real, Measure.real, Measure.map_apply hm measurableSet_Iic] at ha
    exact ha.not_ge (hx.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hw => ((hYX ω).trans hw).trans hxa.le)))
  · exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hprob

end ConformalRiskControl
