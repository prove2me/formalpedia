-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_8_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:08:15.38131+00:00
-- url     : https://prove2.me/submissions/b57ad732-b0ef-4875-af4e-0e8136001e12

import Mathlib
import Definitions.hex_83.hex_9d.Def_BauerleRiederMDP_PDMDP_DecisionRule
import Definitions.hex_6b.hex_20.Def_BauerleRiederMDP_PDMDP_RateModel
import Definitions.hex_a6.hex_e3.Def_BauerleRiederMDP_PDMDP_StageModel
import Definitions.hex_fd.hex_e4.Def_BauerleRiederMDP_PDMDP_FiniteChain
import Definitions.hex_2b.hex_2c.Def_BauerleRiederMDP_LQ_Supplement_finiteChainEmbStage
import Definitions.hex_da.hex_ad.Def_BauerleRiederMDP_LQ_Supplement_finiteChainEmbJinf
import Definitions.hex_ae.hex_e0.Def_BauerleRiederMDP_LQ_Supplement_finiteChainIntegrabilityA

open BauerleRiederMDP.PDMDP

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 8.3.2** (Bäuerle & Rieder, *Markov Decision Processes with Applications to Finance*
(2011), Theorem 8.3.2, p.259, PDF 270, finite-horizon chain of pp.258–259, PDF 269–270). For a
Markov policy `π = (f_n)` we have `V_π(t, x) = J_{∞(f_n)}(t, x)`, `(t, x) ∈ E′ = [0, T] × E`.
Moreover, `V = J_∞`.

**Formalization Note.** The chain is the published `PDMDP.FiniteChain` (countable `E`), with
`V_π` and `V` the published `FiniteChain.Vpi` and `FiniteChain.V` (from the path law, a supremum
over Markov policies), under the Integrability Assumption (A) of p.258. The embedded model
(8.13)–(8.14) is `finiteChainEmbStage` and `J_∞` is `finiteChainEmbJinf`. Both assertions are stated for every
`t ∈ [0, T]`, including `t = T`, where both sides are `g(x)`. -/
theorem solution {E U : Type*} [MeasurableSpace E] [Countable E]
    [MeasurableSingletonClass E] [MeasurableSpace U] (C : FiniteChain E U)
    (hA : finiteChainIntegrabilityA C) :
    (∀ (π : ℕ → DecisionRule (ℝ × E) U) (t : ℝ), t ∈ Set.Icc 0 C.horizon → ∀ x : E,
      C.Vpi π t x = (finiteChainEmbStage C).Jinf (fun n => (π n).control) (t, x)) ∧
    ∀ t : ℝ, t ∈ Set.Icc 0 C.horizon → ∀ x : E, C.V t x = finiteChainEmbJinf C (t, x) := by
      open MeasureTheory ProbabilityTheory Finset in
      · let ap : (E × U → ℝ) → (E → ℝ) → (ℕ → DecisionRule (ℝ × E) U) → ℕ → ℝ × E → ℝ × E → ENNReal :=
          fun ρ γ σ k p y => (∫⁻ s, ({s | p.1 < s ∧ s ≤ C.horizon ∧ s < y.1}).indicator
            (fun s => ENNReal.ofReal (ρ (p.2, (σ k).1 (s - p.1, p)))) s) +
            (if p.1 ≤ C.horizon ∧ C.horizon < y.1 then ENNReal.ofReal (γ p.2) else 0)
        let Wa : (E × U → ℝ) → (E → ℝ) → (ℕ → DecisionRule (ℝ × E) U) → ℕ → ℕ → ℝ × E → ENNReal :=
          fun ρ γ σ n => Nat.rec (motive := fun _ => ℕ → ℝ × E → ENNReal) (fun _ _ => 0)
            (fun _ W m p => ∫⁻ y, ap ρ γ σ m p y + W (m + 1) y ∂(C.step (σ m) p)) n
        have ap_meas : ∀ (ρ : E × U → ℝ) (hρ : Measurable ρ) (γ : E → ℝ) (hγ : Measurable γ) (σ : ℕ → DecisionRule (ℝ × E) U) (k : ℕ), Measurable (fun q : (ℝ × E) × (ℝ × E) => ap ρ γ σ k q.1 q.2) := by
          intro ρ hρ γ hγ σ k
          unfold ap
          refine Measurable.add ?_ ?_
          · have hS : MeasurableSet {z : ((ℝ × E) × (ℝ × E)) × ℝ | z.1.1.1 < z.2 ∧ z.2 ≤ C.horizon ∧ z.2 < z.1.2.1} := by
              refine (measurableSet_lt (f := fun z : ((ℝ × E) × (ℝ × E)) × ℝ => z.1.1.1) (by fun_prop) (by fun_prop)).inter
                ((measurableSet_le (f := fun z : ((ℝ × E) × (ℝ × E)) × ℝ => z.2) (by fun_prop) (by fun_prop)).inter (measurableSet_lt (f := fun z : ((ℝ × E) × (ℝ × E)) × ℝ => z.2) (by fun_prop) (by fun_prop)))
            have hm : Measurable (fun z : ((ℝ × E) × (ℝ × E)) × ℝ =>
                ENNReal.ofReal (ρ (z.1.1.2, (σ k).1 (z.2 - z.1.1.1, z.1.1)))) := by
              refine ENNReal.measurable_ofReal.comp (hρ.comp ?_)
              exact (by fun_prop : Measurable fun z : ((ℝ × E) × (ℝ × E)) × ℝ => z.1.1.2).prodMk
                ((σ k).2.comp (by fun_prop))
            exact (hm.indicator hS).lintegral_prod_right'
          · refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp (hγ.comp (by fun_prop))) measurable_const
            exact (measurableSet_le (f := fun q : (ℝ × E) × (ℝ × E) => q.1.1) (by fun_prop) (by fun_prop)).inter (measurableSet_lt (f := fun q : (ℝ × E) × (ℝ × E) => C.horizon) (by fun_prop) (by fun_prop))
        have step_lintegral : ∀ (f : DecisionRule (ℝ × E) U) (p : ℝ × E) (φ : ℝ × E → ENNReal) (hφ : Measurable φ), ∫⁻ y, φ y ∂(C.step f p) = ∫⁻ s, ∫⁻ y, φ (p.1 + s, y) ∂(C.Q (p.2, f.1 (s, p))) ∂(ProbabilityTheory.expMeasure C.lam) := by
          intro f p φ hφ
          unfold FiniteChain.step jumpStep
          rw [ProbabilityTheory.Kernel.lintegral_map _ (by fun_prop) _ hφ, ProbabilityTheory.Kernel.lintegral_prod _ _ _ (by fun_prop)]
          simp only [ProbabilityTheory.Kernel.id_apply, MeasureTheory.lintegral_dirac]
          have := ProbabilityTheory.isProbabilityMeasure_expMeasure C.lam_pos
          rw [ProbabilityTheory.Kernel.lintegral_compProd _ _ _ (by fun_prop)]
          simp [ProbabilityTheory.Kernel.const_apply, ProbabilityTheory.Kernel.comap_apply]
        have Wa_meas : ∀ (ρ : E × U → ℝ) (hρ : Measurable ρ) (γ : E → ℝ) (hγ : Measurable γ) (σ : ℕ → DecisionRule (ℝ × E) U), ∀ n m, Measurable (Wa ρ γ σ n m) := by
          intro ρ hρ γ hγ σ
          intro n
          induction n with
          | zero => intro m; exact measurable_const
          | succ n ih =>
            intro m
            have h2 : Measurable (fun q : (ℝ × E) × (ℝ × E) => ap ρ γ σ m q.1 q.2 + Wa ρ γ σ n (m+1) q.2) :=
              (ap_meas ρ hρ γ hγ σ m).add ((ih (m+1)).comp measurable_snd)
            exact h2.lintegral_kernel_prod_right'
        have step_ge : ∀ (f : DecisionRule (ℝ × E) U) (p : ℝ × E), ∀ᵐ y ∂(C.step f p), p.1 ≤ y.1 := by
          intro f p
          have := ProbabilityTheory.isProbabilityMeasure_expMeasure C.lam_pos
          rw [MeasureTheory.ae_iff]
          have hm : MeasurableSet {y : ℝ × E | ¬ p.1 ≤ y.1} := (measurableSet_le (f := fun y : ℝ × E => p.1) (by fun_prop) (by fun_prop)).compl
          rw [← MeasureTheory.lintegral_indicator_one hm, step_lintegral f p _ (measurable_one.indicator hm)]
          have : ∀ᵐ s ∂(ProbabilityTheory.expMeasure C.lam), 0 ≤ s := by
            unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
            have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 C.lam) := (ProbabilityTheory.measurable_gammaPDFReal 1 C.lam).ennreal_ofReal
            refine (MeasureTheory.ae_withDensity_iff hmeas).mpr ?_
            refine Filter.Eventually.of_forall fun s hs => ?_
            by_contra h
            exact hs (ProbabilityTheory.gammaPDF_of_neg (by linarith))
          refine (MeasureTheory.lintegral_congr_ae ?_).trans MeasureTheory.lintegral_zero
          filter_upwards [this] with s hs
          simp [Set.indicator, hs]
        have exp_lintegral : ∀ (ψ : ℝ → ENNReal) (hψ : Measurable ψ), ∫⁻ s, ψ s ∂(ProbabilityTheory.expMeasure C.lam) = ∫⁻ s, (Set.Ici (0:ℝ)).indicator
            (fun s => ENNReal.ofReal C.lam * ENNReal.ofReal (Real.exp (-C.lam * s)) * ψ s) s := by
          intro ψ hψ
          have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 C.lam) := (ProbabilityTheory.measurable_gammaPDFReal 1 C.lam).ennreal_ofReal
          unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
          rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hmeas hψ]
          refine MeasureTheory.lintegral_congr fun s => ?_
          have h := ProbabilityTheory.exponentialPDF_eq C.lam s
          unfold ProbabilityTheory.exponentialPDF ProbabilityTheory.exponentialPDFReal at h
          simp only [Pi.mul_apply, ProbabilityTheory.gammaPDF, h, Set.indicator, Set.mem_Ici]
          split_ifs with hs
          · rw [ENNReal.ofReal_mul C.lam_pos.le]; ring_nf
          · simp
        have kern_lintegral : ∀ (p : ℝ × E) (α : ControlFn U) (φ : ℝ × E → ENNReal) (hφ : Measurable φ), ∫⁻ y, φ y ∂((finiteChainEmbStage C).kern p α) = ENNReal.ofReal C.lam *
            ∫⁻ s in Set.Ioc 0 (C.horizon - p.1), ENNReal.ofReal (Real.exp (-C.lam * s)) *
              ∫⁻ y, φ (p.1 + s, y) ∂(C.Q (p.2, α.1 s)) := by
          intro p α φ hφ
          simp only [finiteChainEmbStage]
          rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.Measure.lintegral_bind (ProbabilityTheory.Kernel.aemeasurable _) hφ.aemeasurable,
            MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)]
          · congr 1
            refine MeasureTheory.lintegral_congr fun s => ?_
            simp only [Pi.mul_apply]
            congr 1
            rw [ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.deterministic_apply, MeasureTheory.Measure.dirac_prod, MeasureTheory.lintegral_map hφ (by fun_prop),
              ProbabilityTheory.Kernel.comap_apply]
          · exact Measurable.lintegral_kernel hφ
        have meas_inner : ∀ (f : DecisionRule (ℝ × E) U) (p : ℝ × E) (F : ℝ × E → ENNReal) (hF : Measurable F), Measurable fun s => ∫⁻ y, F (p.1 + s, y) ∂C.Q (p.2, f.1 (s, p)) := by
          intro f p F hF
          have hg : Measurable fun s : ℝ => (p.2, f.1 (s, p)) := measurable_const.prodMk (f.2.comp (measurable_id.prodMk measurable_const))
          have := (hF.comp (by fun_prop : Measurable fun z : ℝ × E => (p.1 + z.1, z.2))).lintegral_kernel_prod_right' (κ := C.Q.comap _ hg)
          simpa [ProbabilityTheory.Kernel.comap_apply] using this
        have ae_ne0 : ∀ᵐ s : ℝ, s ≠ 0 := by
          rw [MeasureTheory.ae_iff]; simp
        have kern_eq : ∀ (f : DecisionRule (ℝ × E) U) (p : ℝ × E), (finiteChainEmbStage C).kern p (f.control p) = (C.step f p).restrict {y | y.1 ≤ C.horizon} := by
          intro f p
          have hD : MeasurableSet {y : ℝ × E | y.1 ≤ C.horizon} := measurableSet_le (f := fun y : ℝ × E => y.1) (by fun_prop) (by fun_prop)
          ext B hB
          rw [← MeasureTheory.lintegral_indicator_one hB, kern_lintegral p _ _ (measurable_one.indicator hB),
            MeasureTheory.Measure.restrict_apply hB, ← MeasureTheory.lintegral_indicator_one (hB.inter hD),
            step_lintegral f p _ (measurable_one.indicator (hB.inter hD)), exp_lintegral _ ?_]
          · rw [← MeasureTheory.lintegral_indicator measurableSet_Ioc, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine MeasureTheory.lintegral_congr_ae ?_
            filter_upwards [ae_ne0] with s hs
            have hc : ∀ u, (f.control p).1 u = f.1 (u, p) := fun u => rfl
            simp only [hc]
            by_cases h1 : 0 < s
            · by_cases h2 : s ≤ C.horizon - p.1
              · have : p.1 + s ≤ C.horizon := by linarith
                have h3 : s ∈ Set.Ioc 0 (C.horizon - p.1) := ⟨h1, h2⟩
                have h4 : s ∈ Set.Ici (0:ℝ) := le_of_lt h1
                rw [Set.indicator_of_mem h3, Set.indicator_of_mem h4]
                rw [mul_assoc]; congr 2
                refine MeasureTheory.lintegral_congr fun y => ?_
                by_cases hy : (p.1 + s, y) ∈ B
                · simp [Set.indicator, hy, this]
                · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy h.1)]
              · have : ¬ p.1 + s ≤ C.horizon := by intro h; exact h2 (by linarith)
                have h3 : s ∉ Set.Ioc 0 (C.horizon - p.1) := fun h => h2 h.2
                rw [Set.indicator_of_notMem h3, mul_zero]
                symm
                apply Set.indicator_apply_eq_zero.2
                intro _
                have h0 : ∀ y : E, (B ∩ {y : ℝ × E | y.1 ≤ C.horizon}).indicator 1 (p.1 + s, y) = (0 : ENNReal) :=
                  fun y => Set.indicator_of_notMem (fun h => this h.2) _
                simp [h0]
            · have h3 : s ∉ Set.Ioc 0 (C.horizon - p.1) := fun h => h1 h.1
              have h4 : s ∉ Set.Ici (0:ℝ) := fun h => h1 (lt_of_le_of_ne h (Ne.symm hs))
              rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h4, mul_zero]
          · exact meas_inner f p _ (measurable_one.indicator (hB.inter hD))
        have exp_Ioi : ∀ (v : ℝ) (hv : 0 ≤ v), ProbabilityTheory.expMeasure C.lam (Set.Ioi v) = ENNReal.ofReal (Real.exp (-C.lam * v)) := by
          intro v hv
          have := ProbabilityTheory.isProbabilityMeasure_expMeasure C.lam_pos
          rw [← Set.compl_Iic, MeasureTheory.prob_compl_eq_one_sub measurableSet_Iic, ← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq C.lam_pos,
            if_pos hv]
          have he : Real.exp (-C.lam * v) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [C.lam_pos])
          refine ENNReal.sub_eq_of_eq_add ENNReal.ofReal_ne_top ?_
          rw [show -(C.lam * v) = -C.lam * v by ring, ← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
          simp
        have ap_step : ∀ (ρ : E × U → ℝ) (hρ : Measurable ρ) (γ : E → ℝ) (hγ : Measurable γ) (σ : ℕ → DecisionRule (ℝ × E) U) (m : ℕ) (p : ℝ × E) (hp : p.1 ≤ C.horizon), ∫⁻ y, ap ρ γ σ m p y ∂(C.step (σ m) p) =
            (∫⁻ u in Set.Ioc 0 (C.horizon - p.1), ENNReal.ofReal (Real.exp (-C.lam * u)) *
              ENNReal.ofReal (ρ (p.2, (σ m).1 (u, p)))) +
            ENNReal.ofReal (Real.exp (-C.lam * (C.horizon - p.1))) * ENNReal.ofReal (γ p.2) := by
          intro ρ hρ γ hγ σ m p hp
          have := ProbabilityTheory.isProbabilityMeasure_expMeasure C.lam_pos
          have hap := ap_meas ρ hρ γ hγ σ m
          have hφ : Measurable (ap ρ γ σ m p) := hap.comp (measurable_const.prodMk measurable_id)
          rw [step_lintegral _ p _ hφ]
          have hQ : ∀ q, (C.Q q) Set.univ = 1 := fun q => MeasureTheory.measure_univ
          have h1 : ∀ s, ∫⁻ y, ap ρ γ σ m p (p.1 + s, y) ∂C.Q (p.2, (σ m).1 (s,p)) =
              (∫⁻ u, ({u | p.1 < u ∧ u ≤ C.horizon ∧ u < p.1 + s}).indicator
                (fun u => ENNReal.ofReal (ρ (p.2, (σ m).1 (u - p.1, p)))) u) +
              (if p.1 ≤ C.horizon ∧ C.horizon < p.1 + s then ENNReal.ofReal (γ p.2) else 0) := by
            intro s
            have : (fun y => ap ρ γ σ m p (p.1 + s, y)) = fun _ => ap ρ γ σ m p (p.1 + s, p.2) := rfl
            rw [this, MeasureTheory.lintegral_const, hQ, mul_one]
          rw [MeasureTheory.lintegral_congr h1]
          have hS : MeasurableSet {z : ℝ × ℝ | p.1 < z.2 ∧ z.2 ≤ C.horizon ∧ z.2 < p.1 + z.1} := by
            refine (measurableSet_lt (f := fun z : ℝ × ℝ => p.1) (by fun_prop) (by fun_prop)).inter
              ((measurableSet_le (f := fun z : ℝ × ℝ => z.2) (by fun_prop) (by fun_prop)).inter
                (measurableSet_lt (f := fun z : ℝ × ℝ => z.2) (by fun_prop) (by fun_prop)))
          have hh : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (ρ (p.2, (σ m).1 (z.2 - p.1, p)))) :=
            ENNReal.measurable_ofReal.comp (hρ.comp (measurable_const.prodMk ((σ m).2.comp (by fun_prop))))
          rw [MeasureTheory.lintegral_add_left]
          swap
          · exact (hh.indicator hS).lintegral_prod_right'
          congr 1
          · rw [MeasureTheory.lintegral_lintegral_swap (by exact (hh.indicator hS).aemeasurable)]
            have hpt : ∀ u, ∫⁻ S, ({w | p.1 < w ∧ w ≤ C.horizon ∧ w < p.1 + S}).indicator
                (fun u => ENNReal.ofReal (ρ (p.2, (σ m).1 (u - p.1, p)))) u ∂(ProbabilityTheory.expMeasure C.lam) =
                (Set.Ioc p.1 C.horizon).indicator (fun u => ENNReal.ofReal (ρ (p.2, (σ m).1 (u - p.1, p))) *
                  ENNReal.ofReal (Real.exp (-C.lam * (u - p.1)))) u := by
              intro u
              by_cases hu : p.1 < u ∧ u ≤ C.horizon
              · have : (fun S => ({w | p.1 < w ∧ w ≤ C.horizon ∧ w < p.1 + S}).indicator
                    (fun u => ENNReal.ofReal (ρ (p.2, (σ m).1 (u - p.1, p)))) u) =
                    (Set.Ioi (u - p.1)).indicator (fun _ => ENNReal.ofReal (ρ (p.2, (σ m).1 (u - p.1, p)))) := by
                  funext S
                  by_cases hS' : u - p.1 < S
                  · rw [Set.indicator_of_mem (show S ∈ Set.Ioi (u - p.1) from hS'),
                      Set.indicator_of_mem (show u ∈ {w | p.1 < w ∧ w ≤ C.horizon ∧ w < p.1 + S} from ⟨hu.1, hu.2, by linarith⟩)]
                  · rw [Set.indicator_of_notMem (show S ∉ Set.Ioi (u - p.1) from hS'),
                      Set.indicator_of_notMem (show u ∉ {w | p.1 < w ∧ w ≤ C.horizon ∧ w < p.1 + S} from fun h => hS' (by linarith [h.2.2]))]
                rw [this, MeasureTheory.lintegral_indicator_const measurableSet_Ioi, exp_Ioi _ (by linarith),
                  Set.indicator_of_mem (show u ∈ Set.Ioc p.1 C.horizon from hu)]
              · rw [Set.indicator_of_notMem (show u ∉ Set.Ioc p.1 C.horizon from hu)]
                have : (fun S => ({w | p.1 < w ∧ w ≤ C.horizon ∧ w < p.1 + S}).indicator
                    (fun u => ENNReal.ofReal (ρ (p.2, (σ m).1 (u - p.1, p)))) u) = fun _ => 0 := by
                  funext S
                  exact Set.indicator_of_notMem (fun h => hu ⟨h.1, h.2.1⟩) _
                rw [this, MeasureTheory.lintegral_zero]
            rw [MeasureTheory.lintegral_congr hpt, ← MeasureTheory.lintegral_add_left_eq_self _ p.1, ← MeasureTheory.lintegral_indicator measurableSet_Ioc]
            refine MeasureTheory.lintegral_congr fun v => ?_
            by_cases hv : 0 < v ∧ v ≤ C.horizon - p.1
            · rw [Set.indicator_of_mem (show p.1 + v ∈ Set.Ioc p.1 C.horizon from ⟨by linarith, by linarith⟩),
                Set.indicator_of_mem (show v ∈ Set.Ioc 0 (C.horizon - p.1) from hv), add_sub_cancel_left, mul_comm]
            · rw [Set.indicator_of_notMem (show p.1 + v ∉ Set.Ioc p.1 C.horizon from fun h => hv ⟨by linarith [h.1], by linarith [h.2]⟩),
                Set.indicator_of_notMem (show v ∉ Set.Ioc 0 (C.horizon - p.1) from hv)]
          · have : (fun S : ℝ => if p.1 ≤ C.horizon ∧ C.horizon < p.1 + S then ENNReal.ofReal (γ p.2) else 0) =
                (Set.Ioi (C.horizon - p.1)).indicator (fun _ => ENNReal.ofReal (γ p.2)) := by
              funext S
              by_cases hS' : C.horizon - p.1 < S
              · rw [Set.indicator_of_mem (show S ∈ Set.Ioi (C.horizon - p.1) from hS'), if_pos ⟨hp, by linarith⟩]
              · rw [Set.indicator_of_notMem (show S ∉ Set.Ioi (C.horizon - p.1) from hS'), if_neg (fun h => hS' (by linarith [h.2]))]
            rw [this, MeasureTheory.lintegral_indicator_const measurableSet_Ioi, exp_Ioi _ (by linarith), mul_comm]
        have E2 : ∀ (P N A B : ENNReal) (hP : P ≠ ⊤) (hA : A ≠ ⊤), ((P : EReal) - N) + ((A : EReal) - B) = ((P + A : ENNReal) : EReal) - ((N + B : ENNReal) : EReal) := by
          intro P N A B hP hA
          by_cases hN : N = ⊤
          · subst hN
            simp only [EReal.coe_ennreal_top, top_add, EReal.coe_ennreal_add]
            rw [EReal.sub_top, EReal.bot_add, EReal.sub_top]
          by_cases hB : B = ⊤
          · subst hB
            simp only [EReal.coe_ennreal_top, add_top, EReal.coe_ennreal_add]
            rw [EReal.sub_top, EReal.add_bot, EReal.sub_top]
          lift P to NNReal using hP
          lift A to NNReal using hA
          lift N to NNReal using hN
          lift B to NNReal using hB
          simp only [← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real]
          rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub]
          congr 1; push_cast; ring
        have coe_max' : ∀ (a b : ℝ), ((max a b : ℝ) : EReal) = max (a : EReal) b := fun a b =>

          Monotone.map_max EReal.coe_strictMono.monotone
        have Ereal_split : ∀ (x : ℝ), ((x : ℝ) : EReal) = ((ENNReal.ofReal x : ENNReal) : EReal) - ((ENNReal.ofReal (-x) : ENNReal) : EReal) := by
          intro x
          rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, ← EReal.coe_sub]
          congr 1
          rcases le_total 0 x with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        have toENN_coe : ∀ (x : ℝ), (((x : ℝ) : EReal) ⊔ 0).toENNReal = ENNReal.ofReal x := by
          intro x
          rw [← EReal.coe_zero, ← coe_max', EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
            ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le)]
        have sub_pos_part : ∀ (a b : ENNReal) (ha : a ≠ ⊤), ((((a : EReal) - b) ⊔ 0).toENNReal) = a - b := by
          intro a b ha
          by_cases hb : b = ⊤
          · subst hb; simp [EReal.sub_top]
          lift a to NNReal using ha
          lift b to NNReal using hb
          simp only [EReal.coe_nnreal_eq_coe_real]
          rw [← EReal.coe_sub, toENN_coe]
          rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
        have sub_neg_part : ∀ (a b : ENNReal) (ha : a ≠ ⊤), (((-((a : EReal) - b)) ⊔ 0).toENNReal) = b - a := by
          intro a b ha
          by_cases hb : b = ⊤
          · subst hb; simp [EReal.sub_top, ENNReal.top_sub ha]
          lift a to NNReal using ha
          lift b to NNReal using hb
          simp only [EReal.coe_nnreal_eq_coe_real]
          rw [← EReal.coe_sub, ← EReal.coe_neg, toENN_coe, neg_sub]
          rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
        have E1 : ∀ {X : Type u_1} [MeasurableSpace X] (ν : MeasureTheory.Measure X) (a b : X → ENNReal) (ha : Measurable a) (hb : Measurable b) (hfin : ∫⁻ x, a x ∂ν ≠ ⊤), MDPFinance.PDMDP.erealIntegral ν (fun y => ((a y : ENNReal) : EReal) - ((b y : ENNReal) : EReal)) =
            ((∫⁻ x, a x ∂ν : ENNReal) : EReal) - ((∫⁻ x, b x ∂ν : ENNReal) : EReal) := by
          intro X _ ν a b ha hb hfin
          unfold MDPFinance.PDMDP.erealIntegral
          have hae : ∀ᵐ x ∂ν, a x ≠ ⊤ := MeasureTheory.ae_lt_top ha hfin |>.mono fun x hx => hx.ne
          rw [MeasureTheory.lintegral_congr_ae (hae.mono fun x hx => sub_pos_part (a x) (b x) hx),
            MeasureTheory.lintegral_congr_ae (hae.mono fun x hx => sub_neg_part (a x) (b x) hx)]
          have h1 : ∫⁻ x, a x ∂ν = ∫⁻ x, a x - b x ∂ν + ∫⁻ x, min (a x) (b x) ∂ν := by
            rw [← MeasureTheory.lintegral_add_left (μ := ν) (f := fun x => a x - b x) (ha.sub hb)]; congr 1; funext x; exact tsub_add_min.symm
          have h2 : ∫⁻ x, b x ∂ν = ∫⁻ x, b x - a x ∂ν + ∫⁻ x, min (a x) (b x) ∂ν := by
            rw [← MeasureTheory.lintegral_add_left (μ := ν) (f := fun x => b x - a x) (hb.sub ha)]; congr 1; funext x; rw [min_comm]; exact tsub_add_min.symm
          rw [h1, h2, ← E2]
          · have hM : ∫⁻ x, min (a x) (b x) ∂ν ≠ ⊤ := ne_top_of_le_ne_top hfin (MeasureTheory.lintegral_mono fun x => min_le_left _ _)
            lift (∫⁻ x, min (a x) (b x) ∂ν) to NNReal using hM with M
            rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, sub_self, EReal.coe_zero, add_zero]
            rfl
          · exact ne_top_of_le_ne_top hfin (MeasureTheory.lintegral_mono fun x => tsub_le_self)
          · exact ne_top_of_le_ne_top hfin (MeasureTheory.lintegral_mono fun x => min_le_left _ _)
        have ereal_real : ∀ (ν : MeasureTheory.Measure ℝ) (φ : ℝ → ℝ), MDPFinance.PDMDP.erealIntegral ν (fun y => ((φ y : ℝ) : EReal)) =
            ((∫⁻ x, ENNReal.ofReal (φ x) ∂ν : ENNReal) : EReal) - ((∫⁻ x, ENNReal.ofReal (-φ x) ∂ν : ENNReal) : EReal) := by
          intro ν φ
          unfold MDPFinance.PDMDP.erealIntegral
          simp only [← EReal.coe_neg, toENN_coe]
          rfl
        have rew_eq : ∀ (σ : ℕ → DecisionRule (ℝ × E) U) (m : ℕ) (p : ℝ × E) (hp : p.1 ≤ C.horizon) (hfin : ∫⁻ y, ap C.r C.g σ m p y ∂(C.step (σ m) p) ≠ ⊤), (finiteChainEmbStage C).rew p ((σ m).control p) =
            ((∫⁻ y, ap C.r C.g σ m p y ∂(C.step (σ m) p) : ENNReal) : EReal) -
            ((∫⁻ y, ap (fun z => - C.r z) (fun z => - C.g z) σ m p y ∂(C.step (σ m) p) : ENNReal) : EReal) := by
          intro σ m p hp hfin
          rw [ap_step _ C.r_measurable _ C.g_measurable σ m p hp] at hfin ⊢
          rw [ap_step (fun z => - C.r z) C.r_measurable.neg (fun z => - C.g z) C.g_measurable.neg σ m p hp]
          show MDPFinance.PDMDP.erealIntegral _ _ + _ = _
          rw [ereal_real, Ereal_split]
          have e1 : ∀ s : ℝ, ENNReal.ofReal (Real.exp (-C.lam * s) * C.r (p.2, ((σ m).control p).1 s)) =
              ENNReal.ofReal (Real.exp (-C.lam * s)) * ENNReal.ofReal (C.r (p.2, (σ m).1 (s, p))) :=
            fun s => ENNReal.ofReal_mul (Real.exp_pos _).le
          have e2 : ∀ s : ℝ, ENNReal.ofReal (-(Real.exp (-C.lam * s) * C.r (p.2, ((σ m).control p).1 s))) =
              ENNReal.ofReal (Real.exp (-C.lam * s)) * ENNReal.ofReal (- C.r (p.2, (σ m).1 (s, p))) :=
            fun s => by rw [← mul_neg]; exact ENNReal.ofReal_mul (Real.exp_pos _).le
          have e3 : ENNReal.ofReal (Real.exp (-C.lam * (C.horizon - p.1)) * C.g p.2) =
              ENNReal.ofReal (Real.exp (-C.lam * (C.horizon - p.1))) * ENNReal.ofReal (C.g p.2) := ENNReal.ofReal_mul (Real.exp_pos _).le
          have e4 : ENNReal.ofReal (-(Real.exp (-C.lam * (C.horizon - p.1)) * C.g p.2)) =
              ENNReal.ofReal (Real.exp (-C.lam * (C.horizon - p.1))) * ENNReal.ofReal (- C.g p.2) := by
            rw [← mul_neg]; exact ENNReal.ofReal_mul (Real.exp_pos _).le
          simp only [e1, e2, e3, e4]
          rw [E2]
          · exact ne_top_of_le_ne_top hfin le_self_add
          · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        have Wa_zero_of : ∀ (ρ : E × U → ℝ) (γ : E → ℝ) (σ : ℕ → DecisionRule (ℝ × E) U), ∀ n m (y : ℝ × E), C.horizon < y.1 → Wa ρ γ σ n m y = 0 := by
          intro ρ γ σ
          intro n
          induction n with
          | zero => intro m y _; rfl
          | succ n ih =>
            intro m y hy
            show ∫⁻ z, ap ρ γ σ m y z + Wa ρ γ σ n (m + 1) z ∂(C.step (σ m) y) = 0
            refine (MeasureTheory.lintegral_congr_ae ?_).trans MeasureTheory.lintegral_zero
            filter_upwards [step_ge (σ m) y] with z hz
            rw [ih (m+1) z (by linarith)]
            have h1 : (if y.1 ≤ C.horizon ∧ C.horizon < z.1 then ENNReal.ofReal (γ y.2) else 0) = 0 :=
              if_neg (fun h => by linarith [h.1])
            have h2 : ∀ s, ({s | y.1 < s ∧ s ≤ C.horizon ∧ s < z.1}).indicator
                (fun s => ENNReal.ofReal (ρ (y.2, (σ m).1 (s - y.1, y)))) s = 0 :=
              fun s => Set.indicator_of_notMem (fun h => by linarith [h.1, h.2.1]) _
            show (∫⁻ s, ({s | y.1 < s ∧ s ≤ C.horizon ∧ s < z.1}).indicator
                (fun s => ENNReal.ofReal (ρ (y.2, (σ m).1 (s - y.1, y)))) s) +
              (if y.1 ≤ C.horizon ∧ C.horizon < z.1 then ENNReal.ofReal (γ y.2) else 0) + 0 = 0
            simp only [h1, h2, MeasureTheory.lintegral_zero, add_zero]
        have ereal_congr : ∀ {X : Type u_1} [MeasurableSpace X] (ν : MeasureTheory.Measure X) (f g : X → EReal) (h : ∀ᵐ x ∂ν, f x = g x), MDPFinance.PDMDP.erealIntegral ν f = MDPFinance.PDMDP.erealIntegral ν g := by
          intro X _ ν f g h
          unfold MDPFinance.PDMDP.erealIntegral
          have h1 : ∫⁻ x, (f x ⊔ 0).toENNReal ∂ν = ∫⁻ x, (g x ⊔ 0).toENNReal ∂ν :=
            MeasureTheory.lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
          have h2 : ∫⁻ x, (-f x ⊔ 0).toENNReal ∂ν = ∫⁻ x, (-g x ⊔ 0).toENNReal ∂ν :=
            MeasureTheory.lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
          rw [h1, h2]
        have main_J : ∀ (σ : ℕ → DecisionRule (ℝ × E) U), ∀ n m (p : ℝ × E), p.1 ≤ C.horizon →
          Wa C.r C.g σ n m p ≠ ⊤ →
          (finiteChainEmbStage C).J n (fun k => (σ (k + m)).control) p =
            ((Wa C.r C.g σ n m p : ENNReal) : EReal) -
            ((Wa (fun z => - C.r z) (fun z => - C.g z) σ n m p : ENNReal) : EReal) := by
          intro σ
          intro n
          induction n with
          | zero => intro m p _ _; simp [StageModel.J, Wa]
          | succ n ih =>
            intro m p hp hfin
            have hD : MeasurableSet {y : ℝ × E | y.1 ≤ C.horizon} := measurableSet_le (f := fun y : ℝ × E => y.1) (by fun_prop) (by fun_prop)
            have hapm : ∀ (ρ : E × U → ℝ) (hρ : Measurable ρ) (γ : E → ℝ) (hγ : Measurable γ), Measurable (ap ρ γ σ m p) :=
              fun ρ hρ γ hγ => (ap_meas ρ hρ γ hγ σ m).comp (measurable_const.prodMk measurable_id)
            have hWa : ∀ (ρ : E × U → ℝ) (hρ : Measurable ρ) (γ : E → ℝ) (hγ : Measurable γ),
                Wa ρ γ σ (n+1) m p = ∫⁻ y, ap ρ γ σ m p y ∂(C.step (σ m) p) + ∫⁻ y, Wa ρ γ σ n (m+1) y ∂(C.step (σ m) p) :=
              fun ρ hρ γ hγ => MeasureTheory.lintegral_add_left (hapm ρ hρ γ hγ) _
            have hA := hWa C.r C.r_measurable C.g C.g_measurable
            have hB := hWa (fun z => - C.r z) C.r_measurable.neg (fun z => - C.g z) C.g_measurable.neg
            rw [hA] at hfin
            have hfin1 : ∫⁻ y, ap C.r C.g σ m p y ∂(C.step (σ m) p) ≠ ⊤ := ne_top_of_le_ne_top hfin le_self_add
            have hfin2 : ∫⁻ y, Wa C.r C.g σ n (m+1) y ∂(C.step (σ m) p) ≠ ⊤ := ne_top_of_le_ne_top hfin le_add_self
            have hJ : (finiteChainEmbStage C).J (n+1) (fun k => (σ (k + m)).control) p =
                (finiteChainEmbStage C).rew p ((σ m).control p) + MDPFinance.PDMDP.erealIntegral
                  ((finiteChainEmbStage C).kern p ((σ m).control p))
                  ((finiteChainEmbStage C).J n (fun k => (σ (k + (m+1))).control)) := by
              show (finiteChainEmbStage C).L _ p _ = _
              unfold StageModel.L
              simp only [zero_add]
              congr 3
              funext k; congr 2; omega
            rw [hJ, rew_eq σ m p hp hfin1, kern_eq]
            have hWm : ∀ (ρ : E × U → ℝ) (hρ : Measurable ρ) (γ : E → ℝ) (hγ : Measurable γ),
                Measurable (Wa ρ γ σ n (m+1)) := fun ρ hρ γ hγ => Wa_meas ρ hρ γ hγ σ n (m+1)
            rw [ereal_congr _ _ (fun y => ((Wa C.r C.g σ n (m+1) y : ENNReal) : EReal) -
              ((Wa (fun z => - C.r z) (fun z => - C.g z) σ n (m+1) y : ENNReal) : EReal))]
            · rw [E1 _ (Wa C.r C.g σ n (m+1)) (Wa (fun z => - C.r z) (fun z => - C.g z) σ n (m+1))
                (hWm C.r C.r_measurable C.g C.g_measurable) (hWm (fun z => - C.r z) C.r_measurable.neg (fun z => - C.g z) C.g_measurable.neg)]
              · have hsupp : ∀ (ρ : E × U → ℝ) (γ : E → ℝ), ∫⁻ y in {y : ℝ × E | y.1 ≤ C.horizon}, Wa ρ γ σ n (m+1) y ∂(C.step (σ m) p) =
                    ∫⁻ y, Wa ρ γ σ n (m+1) y ∂(C.step (σ m) p) := by
                  intro ρ γ
                  refine MeasureTheory.setLIntegral_eq_of_support_subset ?_
                  intro y hy
                  by_contra h
                  exact hy (Wa_zero_of ρ γ σ n (m+1) y (lt_of_not_ge h))
                rw [hsupp C.r C.g, hsupp (fun z => - C.r z) (fun z => - C.g z), E2 _ _ _ _ hfin1 hfin2, hA, hB]
              · rw [MeasureTheory.setLIntegral_eq_of_support_subset]; exact hfin2
                intro y hy
                by_contra h
                exact hy (Wa_zero_of _ _ σ n (m+1) y (lt_of_not_ge h))
            · have h1 := MeasureTheory.ae_restrict_mem (μ := C.step (σ m) p) hD
              have h2 := MeasureTheory.ae_restrict_of_ae (s := {y : ℝ × E | y.1 ≤ C.horizon})
                (MeasureTheory.ae_lt_top (hWm C.r C.r_measurable C.g C.g_measurable) hfin2)
              filter_upwards [h1, h2] with y hy1 hy2
              exact ih (m+1) y hy1 hy2.ne
        have OS : ∀ (K : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, (ℝ × E)) (ℝ × E)) [∀ n, ProbabilityTheory.IsMarkovKernel (K n)] (m : ℕ) (h : Π _ : Finset.Iic m, (ℝ × E)) (G : (ℕ → (ℝ × E)) → ENNReal) (hG : Measurable G), ∫⁻ ω, G ω ∂(ProbabilityTheory.Kernel.traj (X := fun _ => (ℝ × E)) K m h) =
            ∫⁻ y, ∫⁻ ω, G ω ∂(ProbabilityTheory.Kernel.traj (X := fun _ => (ℝ × E)) K (m+1) (IicProdIoc (X := fun _ => (ℝ × E)) m (m+1) (h, MeasurableEquiv.piSingleton (X := fun _ => (ℝ × E)) m y))) ∂(K m h) := by
          intro K _ m h G hG
          rw [← ProbabilityTheory.Kernel.traj_comp_partialTraj (by omega : m ≤ m + 1), ProbabilityTheory.Kernel.lintegral_comp _ _ _ hG, ProbabilityTheory.Kernel.partialTraj_succ_self,
            ProbabilityTheory.Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => (ℝ × E)) (m := m) (n := m+1)),
            MeasureTheory.lintegral_map (Measurable.lintegral_kernel hG) (measurable_IicProdIoc (X := fun _ => (ℝ × E)) (m := m) (n := m+1)),
            ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply, MeasureTheory.Measure.dirac_prod,
            MeasureTheory.lintegral_map (f := fun a => ∫⁻ b, G b ∂(ProbabilityTheory.Kernel.traj (X := fun _ => (ℝ × E)) K (m+1) (IicProdIoc (X := fun _ => (ℝ × E)) m (m+1) a)))
              ((Measurable.lintegral_kernel hG).comp (measurable_IicProdIoc (X := fun _ => (ℝ × E)) (m := m) (n := m+1))) (by fun_prop),
            ProbabilityTheory.Kernel.map_apply _ (MeasurableEquiv.measurable _),
            MeasureTheory.lintegral_map (f := fun a => ∫⁻ b, G b ∂(ProbabilityTheory.Kernel.traj (X := fun _ => (ℝ × E)) K (m+1) (IicProdIoc (X := fun _ => (ℝ × E)) m (m+1) (h, a))))
              (((Measurable.lintegral_kernel hG).comp (measurable_IicProdIoc (X := fun _ => (ℝ × E)) (m := m) (n := m+1))).comp (measurable_prodMk_left)) (MeasurableEquiv.measurable _)]
        have ext_m : ∀ (m : ℕ) (h : Π _ : Finset.Iic m, (ℝ × E)) (y : (ℝ × E)), IicProdIoc (X := fun _ => (ℝ × E)) m (m+1) (h, MeasurableEquiv.piSingleton (X := fun _ => (ℝ × E)) m y) ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩ = h ⟨m, Finset.mem_Iic.2 le_rfl⟩ := by
          intro m h y
          simp [IicProdIoc]
        have ext_m1 : ∀ (m : ℕ) (h : Π _ : Finset.Iic m, (ℝ × E)) (y : (ℝ × E)), IicProdIoc (X := fun _ => (ℝ × E)) m (m+1) (h, MeasurableEquiv.piSingleton (X := fun _ => (ℝ × E)) m y) ⟨m+1, Finset.mem_Iic.2 le_rfl⟩ = y := by
          intro m h y
          simp [IicProdIoc, MeasurableEquiv.piSingleton]
        have EV : ∀ (K : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, (ℝ × E)) (ℝ × E)) [∀ n, ProbabilityTheory.IsMarkovKernel (K n)] (m : ℕ) (h : Π _ : Finset.Iic m, (ℝ × E)) (φ : (ℝ × E) × (ℝ × E) → ENNReal) (hφ : Measurable φ), ∫⁻ ω, φ (ω m, ω (m+1)) ∂(ProbabilityTheory.Kernel.traj (X := fun _ => (ℝ × E)) K m h) = ∫⁻ y, φ (h ⟨m, Finset.mem_Iic.2 le_rfl⟩, y) ∂(K m h) := by
          intro K _ m h φ hφ
          rw [OS K m h (fun ω => φ (ω m, ω (m+1))) (hφ.comp ((measurable_pi_apply m).prodMk (measurable_pi_apply (m+1))))]
          refine MeasureTheory.lintegral_congr fun y => ?_
          rw [ProbabilityTheory.Kernel.lintegral_traj (X := fun _ => (ℝ × E)) (κ := K) _ (f := fun ω => φ (ω m, ω (m+1))) (hφ.comp ((measurable_pi_apply m).prodMk (measurable_pi_apply (m+1))))]
          have e1 : ∀ ω : ℕ → (ℝ × E), Function.updateFinset ω (Finset.Iic (m+1)) (IicProdIoc (X := fun _ => (ℝ × E)) m (m+1) (h, MeasurableEquiv.piSingleton (X := fun _ => (ℝ × E)) m y)) m = h ⟨m, Finset.mem_Iic.2 le_rfl⟩ := by
            intro ω
            rw [Function.updateFinset, dif_pos (Finset.mem_Iic.2 (Nat.le_succ m))]
            exact ext_m m h y
          have e2 : ∀ ω : ℕ → (ℝ × E), Function.updateFinset ω (Finset.Iic (m+1)) (IicProdIoc (X := fun _ => (ℝ × E)) m (m+1) (h, MeasurableEquiv.piSingleton (X := fun _ => (ℝ × E)) m y)) (m+1) = y := by
            intro ω
            rw [Function.updateFinset, dif_pos (Finset.mem_Iic.2 le_rfl)]
            exact ext_m1 m h y
          simp only [e1, e2, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
        have path_Wa : ∀ (σ : ℕ → DecisionRule (ℝ × E) U) (ρ : E × U → ℝ) (hρ : Measurable ρ) (γ : E → ℝ) (hγ : Measurable γ), ∀ n m (h : Π _ : Finset.Iic m, ℝ × E),
          ∫⁻ ω, ∑ k ∈ Finset.range n, ap ρ γ σ (m+k) (ω (m+k)) (ω (m+k+1)) ∂(ProbabilityTheory.Kernel.traj (X := fun _ => ℝ × E)
            (fun n => (C.step (σ n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) m h) =
            Wa ρ γ σ n m (h ⟨m, Finset.mem_Iic.2 le_rfl⟩) := by
          intro σ ρ hρ γ hγ
          have hpm : ∀ k, Measurable (fun ω : ℕ → ℝ × E => ap ρ γ σ k (ω k) (ω (k+1))) := fun k => by
            have := (ap_meas ρ hρ γ hγ σ k).comp ((measurable_pi_apply (X := fun _ : ℕ => ℝ × E) k).prodMk (measurable_pi_apply (X := fun _ : ℕ => ℝ × E) (k+1)))
            exact this
          intro n
          induction n with
          | zero => intro m h; simp [Wa]
          | succ n ih =>
            intro m h
            have hs : ∀ ω : ℕ → ℝ × E, ∑ k ∈ Finset.range (n+1), ap ρ γ σ (m+k) (ω (m+k)) (ω (m+k+1)) =
                ap ρ γ σ m (ω m) (ω (m+1)) + ∑ k ∈ Finset.range n, ap ρ γ σ (m+1+k) (ω (m+1+k)) (ω (m+1+k+1)) := by
              intro ω
              rw [Finset.sum_range_succ', add_comm]
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [show m + (k+1) = m + 1 + k by omega]
            simp only [hs]
            rw [MeasureTheory.lintegral_add_left (hpm m)]
            rw [EV _ m h (fun q => ap ρ γ σ m q.1 q.2) (ap_meas ρ hρ γ hγ σ m)]
            rw [OS _ m h _ (Finset.measurable_sum _ fun k _ => hpm (m+1+k))]
            simp only [ih, ext_m1, ProbabilityTheory.Kernel.comap_apply]
            show _ = ∫⁻ y, ap ρ γ σ m _ y + Wa ρ γ σ n (m + 1) y ∂(C.step (σ m) _)
            have hm1 : Measurable (ap ρ γ σ m (h ⟨m, Finset.mem_Iic.2 le_rfl⟩)) :=
              (ap_meas ρ hρ γ hγ σ m).comp (measurable_const.prodMk measurable_id)
            rw [MeasureTheory.lintegral_add_left hm1]
        have DEC : ∀ (K : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, (ℝ × E)) (ℝ × E)) [∀ n, ProbabilityTheory.IsMarkovKernel (K n)] (m : ℕ) (x0 : Π _ : Finset.Iic 0, (ℝ × E)) (G : (ℕ → (ℝ × E)) → ENNReal) (hG : Measurable G), ∫⁻ ω, G ω ∂(ProbabilityTheory.Kernel.traj (X := fun _ => (ℝ × E)) K 0 x0) =
            ∫⁻ h', ∫⁻ ω, G ω ∂(ProbabilityTheory.Kernel.traj (X := fun _ => (ℝ × E)) K m h') ∂(ProbabilityTheory.Kernel.partialTraj (X := fun _ => (ℝ × E)) K 0 m x0) := by
          intro K _ m x0 G hG
          rw [← ProbabilityTheory.Kernel.traj_comp_partialTraj (Nat.zero_le m), ProbabilityTheory.Kernel.lintegral_comp _ _ _ hG]
        have PT : ∀ (K : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, (ℝ × E)) (ℝ × E)) [∀ n, ProbabilityTheory.IsMarkovKernel (K n)] (m : ℕ) (h : Π _ : Finset.Iic m, (ℝ × E)) (ψ : (ℝ × E) → ENNReal) (hψ : Measurable ψ), ∫⁻ ω, ψ (ω m) ∂(ProbabilityTheory.Kernel.traj (X := fun _ => (ℝ × E)) K m h) = ψ (h ⟨m, Finset.mem_Iic.2 le_rfl⟩) := by
          intro K _ m h ψ hψ
          rw [ProbabilityTheory.Kernel.lintegral_traj (X := fun _ => (ℝ × E)) (κ := K) _ (f := fun ω => ψ (ω m)) (hψ.comp (measurable_pi_apply m))]
          have e1 : ∀ ω : ℕ → (ℝ × E), Function.updateFinset ω (Finset.Iic m) h m = h ⟨m, Finset.mem_Iic.2 le_rfl⟩ := by
            intro ω
            rw [Function.updateFinset, dif_pos (Finset.mem_Iic.2 le_rfl)]
          simp only [e1, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
        have step_exp : ∀ (f : DecisionRule (ℝ × E) U) (p : ℝ × E), ∫⁻ y, ENNReal.ofReal (Real.exp (- y.1)) ∂(C.step f p) =
            ENNReal.ofReal (Real.exp (- p.1)) * ∫⁻ s, ENNReal.ofReal (Real.exp (- s)) ∂(ProbabilityTheory.expMeasure C.lam) := by
          intro f p
          rw [step_lintegral f p _ (by fun_prop)]
          have hQ : ∀ q, (C.Q q) Set.univ = 1 := fun q => MeasureTheory.measure_univ
          simp only [MeasureTheory.lintegral_const, hQ, mul_one]
          rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
          refine MeasureTheory.lintegral_congr fun s => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
        have exp_c_lt : ∫⁻ s, ENNReal.ofReal (Real.exp (- s)) ∂(ProbabilityTheory.expMeasure C.lam) < 1 := by
          have := ProbabilityTheory.isProbabilityMeasure_expMeasure C.lam_pos
          have hge : ∀ᵐ s ∂(ProbabilityTheory.expMeasure C.lam), 0 ≤ s := by
            unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
            have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 C.lam) := (ProbabilityTheory.measurable_gammaPDFReal 1 C.lam).ennreal_ofReal
            refine (MeasureTheory.ae_withDensity_iff hmeas).mpr ?_
            refine Filter.Eventually.of_forall fun s hs => ?_
            by_contra h
            exact hs (ProbabilityTheory.gammaPDF_of_neg (by linarith))
          have hb : ∫⁻ s, ENNReal.ofReal (Real.exp (- s)) + (Set.Ioi (1:ℝ)).indicator (fun _ => ENNReal.ofReal (1 - Real.exp (-1))) s ∂(ProbabilityTheory.expMeasure C.lam) ≤ 1 := by
            calc _ ≤ ∫⁻ _, 1 ∂(ProbabilityTheory.expMeasure C.lam) := by
                  refine MeasureTheory.lintegral_mono_ae ?_
                  filter_upwards [hge] with s hs
                  by_cases h1 : 1 < s
                  · rw [Set.indicator_of_mem (show s ∈ Set.Ioi (1:ℝ) from h1), ← ENNReal.ofReal_add (Real.exp_pos _).le
                      (by linarith [Real.exp_le_one_iff.2 (show (-1:ℝ) ≤ 0 by norm_num)]), ← ENNReal.ofReal_one]
                    refine ENNReal.ofReal_le_ofReal ?_
                    have : Real.exp (-s) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
                    linarith
                  · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (1:ℝ) from h1), add_zero, ← ENNReal.ofReal_one]
                    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by linarith))
              _ = 1 := by simp
          rw [MeasureTheory.lintegral_add_left (by fun_prop), MeasureTheory.lintegral_indicator_const measurableSet_Ioi, exp_Ioi 1 zero_le_one] at hb
          have hpos : 0 < ENNReal.ofReal (1 - Real.exp (-1)) * ENNReal.ofReal (Real.exp (-C.lam * 1)) := by
            refine ENNReal.mul_pos ?_ ?_
            · exact (ENNReal.ofReal_pos.2 (by linarith [Real.exp_lt_one_iff.2 (show (-1:ℝ) < 0 by norm_num)])).ne'
            · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          by_contra hc
          push Not at hc
          have h3 : 1 + ENNReal.ofReal (1 - Real.exp (-1)) * ENNReal.ofReal (Real.exp (-C.lam * 1)) ≤ 1 + 0 :=
            le_trans (add_le_add_left hc _) (by simpa using hb)
          have := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h3
          exact absurd this (not_le.2 hpos)
        have good : ∀ (σ : ℕ → DecisionRule (ℝ × E) U) (p0 : ℝ × E),
            let μ := ProbabilityTheory.Kernel.traj (X := fun _ => ℝ × E) (fun n => (C.step (σ n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) 0 (fun _ => p0)
            (∀ᵐ ω ∂μ, ω 0 = p0) ∧ (∀ᵐ ω ∂μ, ∀ k, (ω k).1 ≤ (ω (k+1)).1) ∧ (∀ᵐ ω ∂μ, ∃ n, C.horizon < (ω n).1) := by
          intro σ p0
          intro μ
          set K := (fun n => (C.step (σ n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) with hK
          refine ⟨?_, ?_, ?_⟩
          · have hS : MeasurableSet {q : ℝ × E | q ≠ p0} := (measurableSet_singleton p0).compl
            have h0 := PT K 0 (fun _ => p0) ((Set.indicator {q : ℝ × E | q ≠ p0} (1 : ℝ × E → ENNReal))) (measurable_one.indicator hS)
            simp only [ne_eq, Set.indicator, Set.mem_setOf_eq, not_true_eq_false, if_false] at h0
            rw [MeasureTheory.lintegral_eq_zero_iff (by exact (measurable_one.indicator hS).comp (measurable_pi_apply 0))] at h0
            filter_upwards [h0] with ω hω
            by_contra hne
            simp [hne] at hω
          · rw [MeasureTheory.ae_all_iff]
            intro k
            have hS : MeasurableSet {q : (ℝ × E) × (ℝ × E) | ¬ q.1.1 ≤ q.2.1} :=
              (measurableSet_le (f := fun q : (ℝ × E) × (ℝ × E) => q.1.1) (by fun_prop) (by fun_prop)).compl
            have hm : Measurable (fun ω : ℕ → ℝ × E => Set.indicator {q : (ℝ × E) × (ℝ × E) | ¬ q.1.1 ≤ q.2.1} (1 : (ℝ × E) × (ℝ × E) → ENNReal) (ω k, ω (k+1))) :=
              (measurable_one.indicator hS).comp ((measurable_pi_apply k).prodMk (measurable_pi_apply (k+1)))
            have h0 : ∫⁻ ω, Set.indicator {q : (ℝ × E) × (ℝ × E) | ¬ q.1.1 ≤ q.2.1} (1 : (ℝ × E) × (ℝ × E) → ENNReal) (ω k, ω (k+1)) ∂μ = 0 := by
              rw [DEC K k _ _ hm]
              refine (MeasureTheory.lintegral_congr fun h' => ?_).trans MeasureTheory.lintegral_zero
              rw [EV K k h' _ (measurable_one.indicator hS)]
              rw [ProbabilityTheory.Kernel.comap_apply]
              refine (MeasureTheory.lintegral_congr_ae ?_).trans MeasureTheory.lintegral_zero
              filter_upwards [step_ge (σ k) (h' ⟨k, Finset.mem_Iic.2 le_rfl⟩)] with y hy
              exact Set.indicator_of_notMem (by simp only [Set.mem_setOf_eq, not_not]; exact hy) _
            rw [MeasureTheory.lintegral_eq_zero_iff hm] at h0
            filter_upwards [h0] with ω hω
            by_contra hne
            have : Set.indicator {q : (ℝ × E) × (ℝ × E) | ¬ q.1.1 ≤ q.2.1} (1 : (ℝ × E) × (ℝ × E) → ENNReal) (ω k, ω (k+1)) = 1 :=
              Set.indicator_of_mem (show (ω k, ω (k+1)) ∈ {q : (ℝ × E) × (ℝ × E) | ¬ q.1.1 ≤ q.2.1} from hne) _
            rw [hω] at this
            simp at this
          · set c := ∫⁻ s, ENNReal.ofReal (Real.exp (- s)) ∂(ProbabilityTheory.expMeasure C.lam)
            have hψ : Measurable (fun q : ℝ × E => ENNReal.ofReal (Real.exp (- q.1))) := by fun_prop
            have hc := exp_c_lt
            have hE : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (- (ω n).1)) ∂μ = ENNReal.ofReal (Real.exp (- p0.1)) * c ^ n := by
              intro n
              induction n with
              | zero => simpa using PT K 0 (fun _ => p0) _ hψ
              | succ n ih =>
                have h1 := DEC K n (fun _ => p0) (fun ω => ENNReal.ofReal (Real.exp (- (ω (n+1)).1))) (hψ.comp (measurable_pi_apply _))
                have h2 := DEC K n (fun _ => p0) (fun ω => ENNReal.ofReal (Real.exp (- (ω n).1))) (hψ.comp (measurable_pi_apply _))
                rw [ih] at h2
                rw [h1, pow_succ, ← mul_assoc, h2, ← MeasureTheory.lintegral_mul_const' _ _ (ne_top_of_lt hc)]
                refine MeasureTheory.lintegral_congr fun h' => ?_
                rw [EV K n h' (fun q => ENNReal.ofReal (Real.exp (- q.2.1))) (by fun_prop), PT K n h' _ hψ, ProbabilityTheory.Kernel.comap_apply,
                  step_exp]
            have hbad : μ {ω | ∀ n, (ω n).1 ≤ C.horizon} = 0 := by
              have hle : ∀ n, μ {ω | ∀ n, (ω n).1 ≤ C.horizon} ≤ ENNReal.ofReal (Real.exp C.horizon) * (ENNReal.ofReal (Real.exp (- p0.1)) * c ^ n) := by
                intro n
                rw [← hE n, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                calc μ {ω | ∀ n, (ω n).1 ≤ C.horizon} ≤ μ {ω | (ω n).1 ≤ C.horizon} := MeasureTheory.measure_mono fun ω hω => hω n
                  _ = ∫⁻ ω, Set.indicator {ω : ℕ → ℝ × E | (ω n).1 ≤ C.horizon} 1 ω ∂μ := by
                      rw [MeasureTheory.lintegral_indicator_one (measurableSet_le (f := fun ω : ℕ → ℝ × E => (ω n).1) (by fun_prop) (by fun_prop))]
                  _ ≤ _ := by
                      refine MeasureTheory.lintegral_mono fun ω => ?_
                      by_cases hω : (ω n).1 ≤ C.horizon
                      · rw [Set.indicator_of_mem (show ω ∈ {ω : ℕ → ℝ × E | (ω n).1 ≤ C.horizon} from hω), Pi.one_apply,
                          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
                        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
                      · rw [Set.indicator_of_notMem (show ω ∉ {ω : ℕ → ℝ × E | (ω n).1 ≤ C.horizon} from hω)]
                        exact zero_le
              have ht : Filter.Tendsto (fun n => ENNReal.ofReal (Real.exp C.horizon) * (ENNReal.ofReal (Real.exp (- p0.1)) * c ^ n)) Filter.atTop (nhds 0) := by
                have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc
                have h1 := ENNReal.Tendsto.const_mul this (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (Real.exp (- p0.1)))
                have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (Real.exp C.horizon))
                simpa using h2
              exact le_antisymm (ge_of_tendsto' ht hle) zero_le
            rw [MeasureTheory.ae_iff]
            refine le_antisymm (le_of_le_of_eq (MeasureTheory.measure_mono fun ω hω => ?_) hbad) zero_le
            simp only [Set.mem_setOf_eq, not_exists, not_lt] at hω ⊢
            exact hω
        have mono_le : ∀ (ω : ℕ → ℝ × E) (hmono : ∀ k, (ω k).1 ≤ (ω (k+1)).1) {a b : ℕ} (hab : a ≤ b), (ω a).1 ≤ (ω b).1 := by
          intro ω hmono a b hab
          induction hab with
          | refl => exact le_rfl
          | step _ ih => exact ih.trans (hmono _)
        have loc : ∀ (ω : ℕ → ℝ × E) (hunb : ∃ n, C.horizon < (ω n).1) (s : ℝ) (hs0 : (ω 0).1 ≤ s) (hsT : s ≤ C.horizon), ∃ k, (ω k).1 ≤ s ∧ s < (ω (k+1)).1 := by
          intro ω hunb s hs0 hsT
          have hex : ∃ n, s < (ω n).1 := by obtain ⟨n, hn⟩ := hunb; exact ⟨n, by linarith⟩
          classical
          set N := Nat.find hex with hN
          have hN1 : s < (ω N).1 := Nat.find_spec hex
          have hN0 : N ≠ 0 := by intro h; rw [h] at hN1; linarith
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN0
          have hk' : N = k + 1 := hk
          refine ⟨k, ?_, by rw [← hk']; exact hN1⟩
          have := Nat.find_min hex (show k < N by omega)
          exact not_lt.1 this
        have uniq : ∀ (ω : ℕ → ℝ × E) (hmono : ∀ k, (ω k).1 ≤ (ω (k+1)).1) (s : ℝ) (k k' : ℕ) (h1 : (ω k).1 ≤ s ∧ s < (ω (k+1)).1) (h2 : (ω k').1 ≤ s ∧ s < (ω (k'+1)).1), k = k' := by
          intro ω hmono s k k' h1 h2
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · have := mono_le ω hmono (show k + 1 ≤ k' by omega); linarith [h1.2, h2.1]
          · have := mono_le ω hmono (show k' + 1 ≤ k by omega); linarith [h2.2, h1.1]
        have jidx : ∀ (ω : ℕ → ℝ × E) (hmono : ∀ k, (ω k).1 ≤ (ω (k+1)).1) (s : ℝ) (k : ℕ) (h1 : (ω k).1 ≤ s ∧ s < (ω (k+1)).1), jumpIndex ω s = k := by
          intro ω hmono s k h1
          unfold jumpIndex
          refine IsGreatest.csSup_eq ⟨h1.1, fun n hn => ?_⟩
          by_contra h
          have := mono_le ω hmono (show k + 1 ≤ n by omega)
          have hn' : (ω n).1 ≤ s := hn
          linarith [h1.2]
        have ae_ne_pt : ∀ (a : ℝ), ∀ᵐ s : ℝ, s ≠ a := by
          intro a
          rw [MeasureTheory.ae_iff]; simp
        have PW : ∀ (σ : ℕ → DecisionRule (ℝ × E) U) (ρ : E × U → ℝ) (hρ : Measurable ρ) (γ : E → ℝ) (ω : ℕ → ℝ × E) (hmono : ∀ k, (ω k).1 ≤ (ω (k+1)).1) (hunb : ∃ n, C.horizon < (ω n).1) (ht0 : (ω 0).1 ≤ C.horizon), (∫⁻ s in Set.Ioc (ω 0).1 C.horizon, ENNReal.ofReal (ρ ((ω (jumpIndex ω s)).2,
              (σ (jumpIndex ω s)).1 (s - (ω (jumpIndex ω s)).1, ω (jumpIndex ω s))))) +
            ENNReal.ofReal (γ (ω (jumpIndex ω C.horizon)).2) = ∑' k, ap ρ γ σ k (ω k) (ω (k+1)) := by
          intro σ ρ hρ γ ω hmono hunb ht0
          have hF : ∀ k, Measurable (fun s => ENNReal.ofReal (ρ ((ω k).2, (σ k).1 (s - (ω k).1, ω k)))) := fun k =>
            ENNReal.measurable_ofReal.comp (hρ.comp (measurable_const.prodMk ((σ k).2.comp (by fun_prop))))
          have hI : ∀ k, MeasurableSet (Set.Ioc (ω 0).1 C.horizon ∩ Set.Ico (ω k).1 (ω (k+1)).1) := fun k =>
            measurableSet_Ioc.inter measurableSet_Ico
          have h1 : ∀ s, (Set.Ioc (ω 0).1 C.horizon).indicator (fun s => ENNReal.ofReal (ρ ((ω (jumpIndex ω s)).2,
                (σ (jumpIndex ω s)).1 (s - (ω (jumpIndex ω s)).1, ω (jumpIndex ω s))))) s =
              ∑' k, (Set.Ioc (ω 0).1 C.horizon ∩ Set.Ico (ω k).1 (ω (k+1)).1).indicator
                (fun s => ENNReal.ofReal (ρ ((ω k).2, (σ k).1 (s - (ω k).1, ω k)))) s := by
            intro s
            by_cases hs : s ∈ Set.Ioc (ω 0).1 C.horizon
            · obtain ⟨k, hk⟩ := loc ω hunb s hs.1.le hs.2
              rw [Set.indicator_of_mem hs, jidx ω hmono s k hk, tsum_eq_single k]
              · rw [Set.indicator_of_mem (show s ∈ Set.Ioc (ω 0).1 C.horizon ∩ Set.Ico (ω k).1 (ω (k+1)).1 from ⟨hs, hk⟩)]
              · intro k' hk'
                refine Set.indicator_of_notMem (fun h => hk' ?_) _
                exact (uniq ω hmono s k k' hk ⟨h.2.1, h.2.2⟩).symm
            · rw [Set.indicator_of_notMem hs]
              symm
              refine ENNReal.tsum_eq_zero.2 fun k => Set.indicator_of_notMem (fun h => hs h.1) _
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioc, MeasureTheory.lintegral_congr h1, MeasureTheory.lintegral_tsum (fun k => ((hF k).indicator (hI k)).aemeasurable)]
          have h2 : ENNReal.ofReal (γ (ω (jumpIndex ω C.horizon)).2) =
              ∑' k, (if (ω k).1 ≤ C.horizon ∧ C.horizon < (ω (k+1)).1 then ENNReal.ofReal (γ (ω k).2) else 0) := by
            obtain ⟨k, hk⟩ := loc ω hunb C.horizon ht0 le_rfl
            rw [jidx ω hmono _ k hk, tsum_eq_single k]
            · rw [if_pos hk]
            · intro k' hk'
              exact if_neg (fun h => hk' (uniq ω hmono _ k k' hk h).symm)
          rw [h2, ← ENNReal.tsum_add]
          refine tsum_congr fun k => ?_
          have hap : ap ρ γ σ k (ω k) (ω (k+1)) = (∫⁻ s, ({s | (ω k).1 < s ∧ s ≤ C.horizon ∧ s < (ω (k+1)).1}).indicator
              (fun s => ENNReal.ofReal (ρ ((ω k).2, (σ k).1 (s - (ω k).1, ω k)))) s) +
              (if (ω k).1 ≤ C.horizon ∧ C.horizon < (ω (k+1)).1 then ENNReal.ofReal (γ (ω k).2) else 0) := rfl
          rw [hap]
          congr 1
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards [ae_ne_pt (ω k).1] with s hs
          simp only [Set.indicator, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, Set.mem_setOf_eq]
          have h0k : (ω 0).1 ≤ (ω k).1 := mono_le ω hmono (Nat.zero_le k)
          by_cases hA : (ω k).1 < s ∧ s ≤ C.horizon ∧ s < (ω (k+1)).1
          · rw [if_pos hA, if_pos ⟨⟨by linarith, hA.2.1⟩, hA.1.le, hA.2.2⟩]
          · rw [if_neg hA, if_neg]
            rintro ⟨⟨h1, h2⟩, h3, h4⟩
            exact hA ⟨lt_of_le_of_ne h3 (Ne.symm hs), h2, h4⟩
        have Wa_congr : ∀ (ρ : E × U → ℝ) (γ : E → ℝ) (σ σ' : ℕ → DecisionRule (ℝ × E) U), ∀ n m, (∀ k, m ≤ k → σ k = σ' k) → Wa ρ γ σ n m = Wa ρ γ σ' n m := by
          intro ρ γ σ σ'
          intro n
          induction n with
          | zero => intro m _; rfl
          | succ n ih =>
            intro m hm
            funext p
            show ∫⁻ y, ap ρ γ σ m p y + Wa ρ γ σ n (m + 1) y ∂(C.step (σ m) p) =
              ∫⁻ y, ap ρ γ σ' m p y + Wa ρ γ σ' n (m + 1) y ∂(C.step (σ' m) p)
            rw [ih (m+1) (fun k hk => hm k (by omega))]
            have h1 : σ m = σ' m := hm m le_rfl
            have h2 : ap ρ γ σ m = ap ρ γ σ' m := by unfold ap; rw [h1]
            rw [h1, h2]
        have MEM : ∀ (f g : DecisionRule (ℝ × E) U) (t : ℝ) (ht : 0 ≤ t) (x : E) (hfg : ∀ s, f.1 (s, (0, x)) = g.1 (s - t, (t, x))) (φ : ℝ × E → ENNReal) (hφ : Measurable φ), ENNReal.ofReal (Real.exp (-C.lam * t)) * ∫⁻ y, φ y ∂(C.step g (t, x)) ≤ ∫⁻ y, φ y ∂(C.step f (0, x)) := by
          intro f g t ht x hfg φ hφ
          rw [step_lintegral f _ _ hφ, step_lintegral g _ _ hφ, exp_lintegral _ (meas_inner f _ φ hφ),
            exp_lintegral _ (meas_inner g _ φ hφ), ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← MeasureTheory.lintegral_sub_right_eq_self _ t]
          refine MeasureTheory.lintegral_mono fun S => ?_
          simp only
          by_cases hS : 0 ≤ S - t
          · rw [Set.indicator_of_mem (show S - t ∈ Set.Ici (0:ℝ) from hS), Set.indicator_of_mem (show S ∈ Set.Ici (0:ℝ) by
              simp only [Set.mem_Ici]; linarith)]
            have e1 : (t, x).1 + (S - t) = (0, x).1 + S := by simp
            have e2 : g.1 (S - t, (t, x)) = f.1 (S, (0, x)) := (hfg S).symm
            simp only [e1, e2]
            rw [← mul_assoc, ← mul_assoc]
            refine le_of_eq ?_
            congr 1
            rw [mul_comm (ENNReal.ofReal (Real.exp (-C.lam * t))), mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 3; ring
          · rw [Set.indicator_of_notMem (show S - t ∉ Set.Ici (0:ℝ) from hS), mul_zero]
            exact zero_le
        have ereal_pos : ∀ (ν : MeasureTheory.Measure ℝ) (φ : ℝ → ℝ), MDPFinance.PDMDP.erealIntegral ν (fun y => ((max (φ y) 0 : ℝ) : EReal)) = ((∫⁻ x, ENNReal.ofReal (φ x) ∂ν : ENNReal) : EReal) := by
          intro ν φ
          rw [ereal_real]
          have h1 : ∀ x, ENNReal.ofReal (max (φ x) 0) = ENNReal.ofReal (φ x) := fun x => by
            rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
          have h2 : ∀ x, ENNReal.ofReal (-max (φ x) 0) = 0 := fun x => ENNReal.ofReal_of_nonpos (by simp)
          simp only [h1, h2, MeasureTheory.lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
        have ereal_ennreal : ∀ {X : Type u_1} [MeasurableSpace X] (ν : MeasureTheory.Measure X) (Y : X → ENNReal), MDPFinance.PDMDP.erealIntegral ν (fun y => ((Y y : ENNReal) : EReal)) = ((∫⁻ x, Y x ∂ν : ENNReal) : EReal) := by
          intro X _ ν Y
          unfold MDPFinance.PDMDP.erealIntegral
          have h1 : ∀ x, (((Y x : ENNReal) : EReal) ⊔ 0).toENNReal = Y x := fun x => by
            rw [max_eq_left (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe]
          have h2 : ∀ x, ((-((Y x : ENNReal) : EReal)) ⊔ 0).toENNReal = 0 := fun x =>
            EReal.toENNReal_of_nonpos (max_le (by simpa using EReal.coe_ennreal_nonneg (Y x)) le_rfl)
          simp only [h1, h2, MeasureTheory.lintegral_zero, EReal.coe_ennreal_zero, neg_zero, add_zero]
        have Abound : ∀ (σ : ℕ → DecisionRule (ℝ × E) U) (x : E) (n : ℕ), ((Wa C.r C.g σ n 0 (0, x) : ENNReal) : EReal) ≤
          MDPFinance.PDMDP.erealIntegral (pathLaw (fun n => C.step (σ n)) (0, x)) fun ω =>
            MDPFinance.PDMDP.erealIntegral (MeasureTheory.volume.restrict (Set.Ioc 0 C.horizon)) (fun s =>
              ((max (C.r ((ω (jumpIndex ω s)).2,
                (σ (jumpIndex ω s)).1 (s - (ω (jumpIndex ω s)).1, ω (jumpIndex ω s)))) 0 : ℝ) : EReal)) +
              ((max (C.g (ω (jumpIndex ω C.horizon)).2) 0 : ℝ) : EReal) := by
          intro σ x n
          have hY : ∀ ω : ℕ → ℝ × E, (MDPFinance.PDMDP.erealIntegral (MeasureTheory.volume.restrict (Set.Ioc 0 C.horizon)) (fun s =>
                ((max (C.r ((ω (jumpIndex ω s)).2,
                  (σ (jumpIndex ω s)).1 (s - (ω (jumpIndex ω s)).1, ω (jumpIndex ω s)))) 0 : ℝ) : EReal)) +
                ((max (C.g (ω (jumpIndex ω C.horizon)).2) 0 : ℝ) : EReal)) =
              (((∫⁻ s in Set.Ioc 0 C.horizon, ENNReal.ofReal (C.r ((ω (jumpIndex ω s)).2,
                  (σ (jumpIndex ω s)).1 (s - (ω (jumpIndex ω s)).1, ω (jumpIndex ω s))))) +
                ENNReal.ofReal (C.g (ω (jumpIndex ω C.horizon)).2) : ENNReal) : EReal) := by
            intro ω
            rw [ereal_pos, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal]
          simp only [hY]
          rw [ereal_ennreal]
          refine EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_
          obtain ⟨g0, g1, g2⟩ := good σ (0, x)
          have hpw := path_Wa σ C.r C.r_measurable C.g C.g_measurable n 0 (fun _ => (0, x))
          simp only [zero_add] at hpw
          unfold pathLaw
          rw [← hpw]
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [g0, g1, g2] with ω h0 h1 h2
          have := PW σ C.r C.r_measurable C.g ω h1 h2 (by rw [h0]; exact C.horizon_pos.le)
          rw [h0] at this
          simp only at this
          rw [this]
          exact ENNReal.sum_le_tsum _
        have FIN : ∀ (π : ℕ → DecisionRule (ℝ × E) U) (t : ℝ) (ht : t ∈ Set.Icc 0 C.horizon) (x : E), ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ n, ENNReal.ofReal (Real.exp (-C.lam * t)) * Wa C.r C.g π n 0 (t, x) ≤ M := by
          intro π t ht x
          set V := (⨆ σ : ℕ → DecisionRule (ℝ × E) U,
            MDPFinance.PDMDP.erealIntegral (pathLaw (fun n => C.step (σ n)) (0, x)) fun ω =>
              MDPFinance.PDMDP.erealIntegral (MeasureTheory.volume.restrict (Set.Ioc 0 C.horizon)) (fun s =>
                ((max (C.r ((ω (jumpIndex ω s)).2,
                  (σ (jumpIndex ω s)).1 (s - (ω (jumpIndex ω s)).1, ω (jumpIndex ω s)))) 0 : ℝ) : EReal)) +
                ((max (C.g (ω (jumpIndex ω C.horizon)).2) 0 : ℝ) : EReal)) with hV
          have hVlt : V < ⊤ := hA x
          refine ⟨V.toENNReal, EReal.toENNReal_ne_top_iff.2 hVlt.ne, ?_⟩
          let ρ0 : DecisionRule (ℝ × E) U := ⟨fun q => (π 0).1 (q.1 - t, (t, q.2.2)),
            (π 0).2.comp ((measurable_fst.sub_const t).prodMk (measurable_const.prodMk (measurable_snd.comp measurable_snd)))⟩
          let ρ : ℕ → DecisionRule (ℝ × E) U := fun n => match n with
            | 0 => ρ0
            | k + 1 => π (k + 1)
          intro n
          cases n with
          | zero => simp [Wa]
          | succ n =>
            have hcong : Wa C.r C.g ρ n 1 = Wa C.r C.g π n 1 := by
              refine Wa_congr _ _ ρ π n 1 fun k hk => ?_
              obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              rfl
            have hap : ∀ y, ap C.r C.g π 0 (t, x) y ≤ ap C.r C.g ρ 0 (0, x) y := by
              intro y
              show (∫⁻ s, ({s | t < s ∧ s ≤ C.horizon ∧ s < y.1}).indicator
                  (fun s => ENNReal.ofReal (C.r (x, (π 0).1 (s - t, (t, x))))) s) +
                  (if t ≤ C.horizon ∧ C.horizon < y.1 then ENNReal.ofReal (C.g x) else 0) ≤
                (∫⁻ s, ({s | (0:ℝ) < s ∧ s ≤ C.horizon ∧ s < y.1}).indicator
                  (fun s => ENNReal.ofReal (C.r (x, (π 0).1 (s - 0 - t, (t, x))))) s) +
                  (if (0:ℝ) ≤ C.horizon ∧ C.horizon < y.1 then ENNReal.ofReal (C.g x) else 0)
              refine add_le_add (MeasureTheory.lintegral_mono fun s => ?_) ?_
              · by_cases hs : t < s ∧ s ≤ C.horizon ∧ s < y.1
                · rw [Set.indicator_of_mem (show s ∈ {s | t < s ∧ s ≤ C.horizon ∧ s < y.1} from hs),
                    Set.indicator_of_mem (show s ∈ {s | (0:ℝ) < s ∧ s ≤ C.horizon ∧ s < y.1} from ⟨by linarith [ht.1, hs.1], hs.2⟩),
                    sub_zero]
                · rw [Set.indicator_of_notMem (show s ∉ {s | t < s ∧ s ≤ C.horizon ∧ s < y.1} from hs)]
                  exact zero_le
              · by_cases hy : t ≤ C.horizon ∧ C.horizon < y.1
                · rw [if_pos hy, if_pos ⟨C.horizon_pos.le, hy.2⟩]
                · rw [if_neg hy]; exact zero_le
            have hstep : ENNReal.ofReal (Real.exp (-C.lam * t)) * Wa C.r C.g π (n+1) 0 (t, x) ≤ Wa C.r C.g ρ (n+1) 0 (0, x) := by
              show ENNReal.ofReal (Real.exp (-C.lam * t)) * ∫⁻ y, ap C.r C.g π 0 (t, x) y + Wa C.r C.g π n (0 + 1) y ∂(C.step (π 0) (t, x)) ≤
                ∫⁻ y, ap C.r C.g ρ 0 (0, x) y + Wa C.r C.g ρ n (0 + 1) y ∂(C.step (ρ 0) (0, x))
              calc _ ≤ ENNReal.ofReal (Real.exp (-C.lam * t)) * ∫⁻ y, ap C.r C.g ρ 0 (0, x) y + Wa C.r C.g ρ n (0 + 1) y ∂(C.step (π 0) (t, x)) := by
                    refine mul_le_mul_right ?_ _
                    refine MeasureTheory.lintegral_mono fun y => ?_
                    rw [zero_add, hcong]
                    exact add_le_add (hap y) le_rfl
                _ ≤ _ := by
                    refine MEM (ρ 0) (π 0) t ht.1 x (fun s => rfl) _ ?_
                    exact ((ap_meas C.r C.r_measurable C.g C.g_measurable ρ 0).comp (measurable_const.prodMk measurable_id)).add
                      (Wa_meas C.r C.r_measurable C.g C.g_measurable ρ n (0+1))
            refine hstep.trans ?_
            have h1 := Abound ρ x (n+1)
            have h2 : ((Wa C.r C.g ρ (n+1) 0 (0, x) : ENNReal) : EReal) ≤ V := h1.trans (le_iSup_of_le ρ le_rfl)
            have := EReal.toENNReal_le_toENNReal h2
            rwa [EReal.toENNReal_coe] at this
        have part1 : ∀ (π : ℕ → DecisionRule (ℝ × E) U) (t : ℝ) (ht : t ∈ Set.Icc 0 C.horizon) (x : E), C.Vpi π t x = (finiteChainEmbStage C).Jinf (fun n => (π n).control) (t, x) := by
          intro π t ht x
          obtain ⟨M, hM, hMb⟩ := FIN π t ht x
          obtain ⟨g0, g1, g2⟩ := good π (t, x)
          have hpmA : ∀ k, Measurable (fun ω : ℕ → ℝ × E => ap C.r C.g π k (ω k) (ω (k+1))) := fun k => by
            have := (ap_meas C.r C.r_measurable C.g C.g_measurable π k).comp ((measurable_pi_apply (X := fun _ : ℕ => ℝ × E) k).prodMk (measurable_pi_apply (X := fun _ : ℕ => ℝ × E) (k+1)))
            exact this
          have hpmB : ∀ k, Measurable (fun ω : ℕ → ℝ × E => ap (fun z => - C.r z) (fun z => - C.g z) π k (ω k) (ω (k+1))) := fun k => by
            have := (ap_meas (fun z => - C.r z) C.r_measurable.neg (fun z => - C.g z) C.g_measurable.neg π k).comp ((measurable_pi_apply (X := fun _ : ℕ => ℝ × E) k).prodMk (measurable_pi_apply (X := fun _ : ℕ => ℝ × E) (k+1)))
            exact this
          have hpa := path_Wa π C.r C.r_measurable C.g C.g_measurable
          have hpb := path_Wa π (fun z => - C.r z) C.r_measurable.neg (fun z => - C.g z) C.g_measurable.neg
          set μ := pathLaw (fun n => C.step (π n)) (t, x) with hμ
          have hpa' : ∀ n, ∫⁻ ω, ∑ k ∈ Finset.range n, ap C.r C.g π k (ω k) (ω (k+1)) ∂μ = Wa C.r C.g π n 0 (t, x) :=
            fun n => by have := hpa n 0 (fun _ => (t, x)); rw [hμ]; unfold pathLaw; simpa only [zero_add] using this
          have hpb' : ∀ n, ∫⁻ ω, ∑ k ∈ Finset.range n, ap (fun z => - C.r z) (fun z => - C.g z) π k (ω k) (ω (k+1)) ∂μ =
              Wa (fun z => - C.r z) (fun z => - C.g z) π n 0 (t, x) :=
            fun n => by have := hpb n 0 (fun _ => (t, x)); rw [hμ]; unfold pathLaw; simpa only [zero_add] using this
          -- integrals of the full sums
          have hIA : ∫⁻ ω, ∑' k, ap C.r C.g π k (ω k) (ω (k+1)) ∂μ = ⨆ n, Wa C.r C.g π n 0 (t, x) := by
            rw [MeasureTheory.lintegral_tsum (fun k => (hpmA k).aemeasurable), ENNReal.tsum_eq_iSup_nat]
            congr 1; funext n
            rw [← hpa' n, MeasureTheory.lintegral_finset_sum _ (fun k _ => hpmA k)]
          have hIB : ∫⁻ ω, ∑' k, ap (fun z => - C.r z) (fun z => - C.g z) π k (ω k) (ω (k+1)) ∂μ =
              ⨆ n, Wa (fun z => - C.r z) (fun z => - C.g z) π n 0 (t, x) := by
            rw [MeasureTheory.lintegral_tsum (fun k => (hpmB k).aemeasurable), ENNReal.tsum_eq_iSup_nat]
            congr 1; funext n
            rw [← hpb' n, MeasureTheory.lintegral_finset_sum _ (fun k _ => hpmB k)]
          have hmonoA : Monotone (fun n => Wa C.r C.g π n 0 (t, x)) := by
            intro n n' hnn
            show Wa C.r C.g π n 0 (t, x) ≤ Wa C.r C.g π n' 0 (t, x)
            rw [← hpa' n, ← hpa' n']
            exact MeasureTheory.lintegral_mono fun ω => Finset.sum_le_sum_of_subset (Finset.range_mono hnn)
          have hmonoB : Monotone (fun n => Wa (fun z => - C.r z) (fun z => - C.g z) π n 0 (t, x)) := by
            intro n n' hnn
            show Wa (fun z => - C.r z) (fun z => - C.g z) π n 0 (t, x) ≤ Wa (fun z => - C.r z) (fun z => - C.g z) π n' 0 (t, x)
            rw [← hpb' n, ← hpb' n']
            exact MeasureTheory.lintegral_mono fun ω => Finset.sum_le_sum_of_subset (Finset.range_mono hnn)
          have hc0 : ENNReal.ofReal (Real.exp (-C.lam * t)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          have hfinA : (⨆ n, Wa C.r C.g π n 0 (t, x)) ≠ ⊤ := by
            intro htop
            have : ENNReal.ofReal (Real.exp (-C.lam * t)) * (⨆ n, Wa C.r C.g π n 0 (t, x)) ≤ M := by
              rw [ENNReal.mul_iSup]; exact iSup_le hMb
            rw [htop, ENNReal.mul_top hc0] at this
            exact hM (top_le_iff.1 this)
          have hWfin : ∀ n, Wa C.r C.g π n 0 (t, x) ≠ ⊤ := fun n => ne_top_of_le_ne_top hfinA (le_iSup (fun n => Wa C.r C.g π n 0 (t, x)) n)
          -- the value side
          have hAfin : ∀ᵐ ω ∂μ, ∑' k, ap C.r C.g π k (ω k) (ω (k+1)) < ⊤ :=
            MeasureTheory.ae_lt_top (Measurable.ennreal_tsum hpmA) (by rw [hIA]; exact hfinA)
          have hV : C.Vpi π t x = MDPFinance.PDMDP.erealIntegral μ (fun ω =>
              ((∑' k, ap C.r C.g π k (ω k) (ω (k+1)) : ENNReal) : EReal) -
              ((∑' k, ap (fun z => - C.r z) (fun z => - C.g z) π k (ω k) (ω (k+1)) : ENNReal) : EReal)) := by
            unfold FiniteChain.Vpi
            refine ereal_congr _ _ _ ?_
            filter_upwards [g0, g1, g2, hAfin] with ω h0 h1 h2 h3
            have hT0 : (ω 0).1 ≤ C.horizon := by rw [h0]; exact ht.2
            have pa := PW π C.r C.r_measurable C.g ω h1 h2 hT0
            have pb := PW π (fun z => - C.r z) C.r_measurable.neg (fun z => - C.g z) ω h1 h2 hT0
            rw [h0] at pa pb
            simp only at pa pb
            rw [← pa, ← pb, ereal_real, Ereal_split (C.g _), E2]
            · rw [← pa] at h3; exact ne_top_of_le_ne_top h3.ne le_self_add
            · exact ENNReal.ofReal_ne_top
          rw [hV, E1 _ _ _ (Measurable.ennreal_tsum hpmA) (Measurable.ennreal_tsum hpmB) (by rw [hIA]; exact hfinA), hIA, hIB]
          -- the embedded side
          have hJ : ∀ n, (finiteChainEmbStage C).J n (fun n => (π n).control) (t, x) =
              ((Wa C.r C.g π n 0 (t, x) : ENNReal) : EReal) - ((Wa (fun z => - C.r z) (fun z => - C.g z) π n 0 (t, x) : ENNReal) : EReal) := by
            intro n
            have := main_J π n 0 (t, x) ht.2 (hWfin n)
            simpa only [add_zero] using this
          unfold StageModel.Jinf
          simp only [hJ]
          refine (Filter.Tendsto.limsup_eq ?_).symm
          have hta := (continuous_coe_ennreal_ereal.tendsto _).comp (tendsto_atTop_iSup hmonoA)
          have htb := (continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp (tendsto_atTop_iSup hmonoB))
          have hadd := (EReal.continuousAt_add (p := (((⨆ n, Wa C.r C.g π n 0 (t, x) : ENNReal) : EReal),
              -(((⨆ n, Wa (fun z => - C.r z) (fun z => - C.g z) π n 0 (t, x) : ENNReal) : EReal))))
            (Or.inl (by simpa using hfinA)) (Or.inl (by simp))).tendsto.comp (hta.prodMk_nhds htb)
          exact hadd
        refine ⟨fun π t ht x => part1 π t ht x, fun t ht x => ?_⟩
        unfold FiniteChain.V finiteChainEmbJinf
        exact iSup_congr fun π => part1 π t ht x
