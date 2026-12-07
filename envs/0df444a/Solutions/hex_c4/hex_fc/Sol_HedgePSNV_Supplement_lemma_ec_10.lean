-- Prove2me | solution 1 for HedgePSNV.Supplement.lemma_ec_10
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:36:48.531481+00:00
-- url     : https://prove2.me/submissions/09eb5ecd-c386-4789-8efe-42d612fa3db8

import Mathlib
import Definitions.hex_4c.hex_46.Def_HedgePSNV_Supplement_SectionMax
import Definitions.hex_62.hex_d8.Def_StochasticOrders_Usual_UsualOrder

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open HedgePSNV
open HedgePSNV.Supplement

open HedgePSNV

/-- Lemma EC.10, arXiv:2201.01026v4, p.ec52: suppose Assumptions 1–3 hold and `C_T ⪯ C^M_T`.
Then `(P*, R*)` defined in (EC.8.10) exists and satisfies `P* ≤ P^NV` and `R* ≤ R^NV`, where
`R*` is the smallest root of `V_0(P^NV(M)(R), R) = E[H_T(P^NV, R^NV)]` and
`P* := P^NV(M)(R*)` (EC.8.10), with `P^NV(M)(R) := arg max_P V_0(P,R)` (EC.8.9).

Precisely: the set of `R` at which some section maximizer `P` of `V_0(·, R)` has
`V_0(P, R) = E[H_T(P^NV, R^NV)]` has a least element `R* ≤ R^NV`, and every section maximizer
`P*` of `V_0(·, R*)` satisfies `P* ≤ P^NV`.

**Formalization Note** Section maximizers are over the sections `{P : c ≤ P ≤ R/b}` of the
decision domain (convention of the published Lemma EC.7); the roots therefore lie in
`R ≥ bc`, where the proof (p.ec53) locates them ("f(R) has at least one root within
[bc, R^NV]"). With the unconstrained formula `(bc + E^M(R ∧ A_T))/(2b)` the function of
(EC.8.10) tends to `+∞` as `R → −∞`, so its smallest root would lie below `bc`, outside the
decision domain. The lemma sits in the proof of Theorem 3 (§EC.8.3), whose hypotheses include
Assumption 5; Assumption 5 is kept because it is what makes `P^M` of (12) a probability
measure, which `V_0` and the law of `A_T` under `P^M` presuppose. `C_T ⪯ C^M_T` is
`UsualOrder P P^M C_T C_T`. -/
theorem solution (p : Params) {Ω : Type*} [MeasurableSpace Ω] (M : Model p Ω)
    (hM : M.Standing) (h5 : M.Assumption5)
    (h1P : Assumption1 (M.P.map M.AT)) (h1M : Assumption1 (M.PM.map M.AT))
    (PNV RNV : ℝ) (hNV : IsNVMaximizer p M.P M.AT PNV RNV)
    (h2 : Assumption2 p M.P M.AT PNV RNV) (h3 : Assumption3 p M.P M.AT PNV RNV)
    (hneg : StochasticOrders.Usual.UsualOrder M.P M.PM (M.C p.T) (M.C p.T)) :
    ∃ Rs : ℝ, IsLeast {R : ℝ | ∃ P : ℝ, IsSecMaxP M P R ∧
        M.V0 P R = nvValue p M.P M.AT PNV RNV} Rs ∧ Rs ≤ RNV ∧
      ∀ Ps : ℝ, IsSecMaxP M Ps Rs → Ps ≤ PNV := by
        set_option maxHeartbeats 4000000 in
        focus
          classical
          have hPprob : IsProbabilityMeasure M.P := hM.prob
          -- (A) PM probability
          have hPMprob : IsProbabilityMeasure M.PM := by
            have hI0 : M.I 0 =ᵐ[M.P] fun _ => (0:ℝ) := by
              obtain ⟨a, -, -, -, ha⟩ := hM.I_ito.2 0
              have h0 : ∀ n, EthierKurtz.itoStepSum M.B 0 n (a n) = fun _ => (0:ℝ) := by
                intro n; funext ω; simp [EthierKurtz.itoStepSum]
              have hc : TendstoInMeasure M.P (fun n => EthierKurtz.itoStepSum M.B 0 n (a n)) Filter.atTop (fun _ => (0:ℝ)) := by
                simp only [h0]
                exact tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const) (Filter.Eventually.of_forall fun ω => tendsto_const_nhds)
              exact tendstoInMeasure_ae_unique ha hc
            have hZ0 : M.Z 0 =ᵐ[M.P] fun _ => (1:ℝ) := by
              filter_upwards [hI0] with ω hω
              simp [Model.Z, hω]
            have hmart := h5.1.2.2 0 p.T (by positivity) le_rfl
            have hint : ∫ ω, M.Z p.T ω ∂M.P = 1 := by
              rw [← integral_condExp (M.F.le 0)]
              rw [integral_congr_ae (hmart.trans hZ0)]
              simp
            constructor
            rw [Model.PM, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
              ← ofReal_integral_eq_lintegral_ofReal (h5.1.2.1 p.T le_rfl)
                (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le), hint, ENNReal.ofReal_one]
          -- measurability
          have hGT : M.G p.T ≤ ‹MeasurableSpace Ω› := M.G.le p.T
          have hCmeasG : Measurable[M.G p.T] (M.C p.T) := (hM.C_adapted p.T).measurable
          have hCmeas : Measurable (M.C p.T) := hCmeasG.mono hGT le_rfl
          have hBtmeas : Measurable (M.Bt p.T) := by
            have h1 : MeasurableSpace.comap (fun ω => (M.B p.T ω, M.Bt p.T ω)) inferInstance ≤ M.F p.T := by
              rw [hM.filtF p.T]
              exact le_sup_of_le_left (le_iSup₂_of_le p.T le_rfl le_rfl)
            have h2 : Measurable (fun ω => (M.B p.T ω, M.Bt p.T ω)) :=
              Measurable.of_comap_le (h1.trans (M.F.le p.T))
            exact h2.snd
          have hATmeas : Measurable M.AT := by
            unfold Model.AT; exact hCmeas.add (hBtmeas.const_mul _)
          have hZmeasG : Measurable[M.G p.T] (M.Z p.T) := by
            have key : ∀ (mΩ' : MeasurableSpace Ω) (g : ℝ → Ω → ℝ), (∀ ω, Continuous fun u => g u ω) →
                (∀ u, Measurable[mΩ'] (g u)) →
                Measurable[mΩ'] (fun ω => ∫ u in Set.Ioc (0:ℝ) (p.T : ℝ), g u ω) := by
              intro mΩ' g hc hm
              have h1 : @StronglyMeasurable (ℝ × Ω) ℝ _ (@Prod.instMeasurableSpace ℝ Ω _ mΩ')
                  (Function.uncurry g) :=
                @stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable Ω ℝ ℝ _ _ _ _ _ _ _ mΩ' g
                  hc (fun u => (hm u).stronglyMeasurable)
              have h2 : @StronglyMeasurable (Ω × ℝ) ℝ _ (@Prod.instMeasurableSpace Ω ℝ mΩ' _)
                  (Function.uncurry (fun ω u => g u ω)) := by
                have : Function.uncurry (fun ω u => g u ω) = Function.uncurry g ∘ Prod.swap := by
                  funext x; rfl
                rw [this]
                exact h1.comp_measurable (@measurable_swap Ω ℝ mΩ' _)
              exact (StronglyMeasurable.integral_prod_right
                (ν := volume.restrict (Set.Ioc (0:ℝ) (p.T : ℝ))) h2).measurable
            set g : ℝ → Ω → ℝ := fun u ω => M.η (min u.toNNReal p.T) ω ^ 2 with hg
            have hc : ∀ ω, Continuous fun u => g u ω := by
              intro ω
              have hm : Continuous fun u : ℝ => min u.toNNReal p.T :=
                continuous_real_toNNReal.min continuous_const
              simp only [hg, Model.η]
              exact (((hM.μ_cont ω).comp hm).div ((hM.σ_cont ω).comp hm)
                (fun u => (hM.σ_pos _ ω).ne')).pow 2
            have hm : ∀ u, Measurable[M.G p.T] (g u) := by
              intro u
              have hle : M.G (min u.toNNReal p.T) ≤ M.G p.T := M.G.mono (min_le_right _ _)
              have h1 := ((hM.μ_adapted (min u.toNNReal p.T)).measurable).mono hle le_rfl
              have h2 := ((hM.σ_adapted (min u.toNNReal p.T)).measurable).mono hle le_rfl
              exact (h1.div h2).pow_const 2
            have hI : Measurable[M.G p.T] (M.I p.T) := (hM.I_adapted p.T).measurable
            have heq : M.Z p.T = fun ω => Real.exp (-(M.I p.T ω) - (1 / 2) *
                ∫ u in Set.Ioc (0:ℝ) (p.T : ℝ), g u ω) := by
              funext ω
              simp only [Model.Z]
              congr 3
              rw [intervalIntegral.integral_of_le (by positivity)]
              refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
              simp only [hg]
              congr 3
              refine (min_eq_left ?_).symm
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1.le]
              exact hu.2
            rw [heq]
            exact (hI.neg.sub (measurable_const.mul (key (M.G p.T) g hc hm))).exp
          have hIndepG : Indep (M.G p.T) (MeasurableSpace.comap (M.Bt p.T) inferInstance) M.P := by
            have hfilt := hM.filtG p.T
            have hGle' : M.G p.T ≤ ‹MeasurableSpace Ω› := M.G.le p.T
            have hm1amb : (⨆ s : ℝ≥0, ⨆ (_ : s ≤ p.T), MeasurableSpace.comap (M.B s) (inferInstance : MeasurableSpace ℝ)) ≤ ‹MeasurableSpace Ω› := by
              rw [hfilt] at hGle'; exact le_trans le_sup_left hGle'
            have hmNamb : (MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet N ∧ M.P N = 0}) ≤ ‹MeasurableSpace Ω› := by
              rw [hfilt] at hGle'; exact le_trans le_sup_right hGle'
            have hm'le : (MeasurableSpace.comap (M.Bt p.T) (inferInstance : MeasurableSpace ℝ)) ≤ MeasurableSpace.comap (fun ω t => M.Bt t ω) inferInstance :=
              Measurable.comap_le (m₂ := (inferInstance : MeasurableSpace ℝ))
                ((measurable_pi_apply p.T).comp (comap_measurable (m := (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) (fun ω t => M.Bt t ω)))
            have hm'amb : (MeasurableSpace.comap (M.Bt p.T) (inferInstance : MeasurableSpace ℝ)) ≤ ‹MeasurableSpace Ω› := by
              refine le_trans hm'le ?_
              exact Measurable.comap_le (measurable_pi_lambda _ fun t =>
                (measurable_snd.comp (Measurable.of_comap_le
                  (le_trans (le_trans (le_iSup₂ (f := fun s (_ : s ≤ t) =>
                    MeasurableSpace.comap (fun ω => (M.B s ω, M.Bt s ω)) inferInstance) t le_rfl)
                    (by rw [hM.filtF t]; exact le_sup_left)) (M.F.le t)))))
            have hindep := hM.indep
            rw [IndepFun_iff_Indep] at hindep
            have hm1le : (⨆ s : ℝ≥0, ⨆ (_ : s ≤ p.T), MeasurableSpace.comap (M.B s) (inferInstance : MeasurableSpace ℝ)) ≤ MeasurableSpace.comap (fun ω t => M.B t ω) inferInstance := by
              refine iSup₂_le fun s _ => ?_
              exact Measurable.comap_le (m₂ := (inferInstance : MeasurableSpace ℝ))
                ((measurable_pi_apply s).comp (comap_measurable (m := (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) (fun ω t => M.B t ω)))
            have hI1 : Indep (⨆ s : ℝ≥0, ⨆ (_ : s ≤ p.T), MeasurableSpace.comap (M.B s) (inferInstance : MeasurableSpace ℝ)) (MeasurableSpace.comap (M.Bt p.T) (inferInstance : MeasurableSpace ℝ)) M.P :=
              indep_of_indep_of_le_right (indep_of_indep_of_le_left hindep hm1le) hm'le
            have h01 : ∀ n, MeasurableSet[(MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet N ∧ M.P N = 0})] n → M.P n = 0 ∨ M.P nᶜ = 0 := by
              intro n hn
              induction hn with
              | basic s hs => exact Or.inl hs.2
              | empty => exact Or.inl measure_empty
              | compl s _ ih =>
                rcases ih with h | h
                · right; simpa using h
                · left; exact h
              | iUnion f _ ih =>
                by_cases hall : ∀ i, M.P (f i) = 0
                · left; exact measure_iUnion_null hall
                · push_neg at hall
                  obtain ⟨i, hi⟩ := hall
                  right
                  rcases ih i with h | h
                  · exact absurd h hi
                  · exact measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_iUnion f i)) h
            rw [hfilt]
            refine IndepSets.indep (p1 := {s | ∃ a, MeasurableSet[(⨆ s : ℝ≥0, ⨆ (_ : s ≤ p.T), MeasurableSpace.comap (M.B s) (inferInstance : MeasurableSpace ℝ))] a ∧ ∃ n, MeasurableSet[(MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet N ∧ M.P N = 0})] n ∧ s = a ∩ n})
              (p2 := {t | MeasurableSet[(MeasurableSpace.comap (M.Bt p.T) (inferInstance : MeasurableSpace ℝ))] t}) (sup_le hm1amb hmNamb) hm'amb ?_
              (@MeasurableSpace.isPiSystem_measurableSet Ω (MeasurableSpace.comap (M.Bt p.T) (inferInstance : MeasurableSpace ℝ))) ?_ (@MeasurableSpace.generateFrom_measurableSet Ω (MeasurableSpace.comap (M.Bt p.T) (inferInstance : MeasurableSpace ℝ))).symm ?_
            · rintro s ⟨a, ha, n, hn, rfl⟩ t ⟨a', ha', n', hn', rfl⟩ _
              exact ⟨a ∩ a', ha.inter ha', n ∩ n', hn.inter hn', by ext; simp; tauto⟩
            · apply le_antisymm
              · refine sup_le (fun s hs => ?_) (fun s hs => ?_)
                · exact MeasurableSpace.measurableSet_generateFrom
                    ⟨s, hs, Set.univ, @MeasurableSet.univ Ω (MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet N ∧ M.P N = 0}), by simp⟩
                · exact MeasurableSpace.measurableSet_generateFrom
                    ⟨Set.univ, @MeasurableSet.univ Ω (⨆ s : ℝ≥0, ⨆ (_ : s ≤ p.T), MeasurableSpace.comap (M.B s) (inferInstance : MeasurableSpace ℝ)), s, hs, by simp⟩
              · refine MeasurableSpace.generateFrom_le ?_
                rintro s ⟨a, ha, n, hn, rfl⟩
                exact MeasurableSet.inter (le_sup_left (b := (MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet N ∧ M.P N = 0})) _ ha) (le_sup_right (a := (⨆ s : ℝ≥0, ⨆ (_ : s ≤ p.T), MeasurableSpace.comap (M.B s) (inferInstance : MeasurableSpace ℝ))) _ hn)
            · rw [IndepSets_iff]
              rintro s t ⟨a, ha, n, hn, rfl⟩ ht
              have hI1' := (Indep_iff _ _ _).mp hI1 a t ha ht
              rcases h01 n hn with h | h
              · rw [measure_mono_null (fun x hx => hx.1.2) h,
                  measure_mono_null Set.inter_subset_right h, zero_mul]
              · have e1 : M.P (a ∩ n ∩ t) = M.P (a ∩ t) := by
                  rw [show a ∩ n ∩ t = (a ∩ t) ∩ n by ext; simp; tauto]
                  exact measure_inter_conull h
                rw [e1, measure_inter_conull h, hI1']
          -- (B) cdf comparison
          have hCle : ∀ v, M.PM {ω | M.C p.T ω ≤ v} ≤ M.P {ω | M.C p.T ω ≤ v} := by
            intro v
            have hs : MeasurableSet {ω | v < M.C p.T ω} := measurableSet_lt measurable_const hCmeas
            have e : {ω | M.C p.T ω ≤ v} = {ω | v < M.C p.T ω}ᶜ := by ext; simp
            rw [e, prob_compl_eq_one_sub hs, prob_compl_eq_one_sub hs]
            exact tsub_le_tsub_left (hneg v) 1
          have hcmp : ∀ u : ℝ, M.PM {ω | M.AT ω ≤ u} ≤ M.P {ω | M.AT ω ≤ u} := by
            intro u
            set X : Ω → ℝ × ℝ := fun ω => (M.C p.T ω, M.Z p.T ω) with hX
            have hXmeasG : Measurable[M.G p.T] X := hCmeasG.prodMk hZmeasG
            have hXmeas : Measurable X := hXmeasG.mono hGT le_rfl
            have hind : IndepFun X (M.Bt p.T) M.P := by
              rw [IndepFun_iff_Indep]
              exact indep_of_indep_of_le_left hIndepG (hXmeasG.comap_le)
            have hmap := (indepFun_iff_map_prod_eq_prod_map_map hXmeas.aemeasurable
              hBtmeas.aemeasurable).1 hind
            have key : ∀ k : ℝ × ℝ → ℝ≥0∞, Measurable k →
                ∫⁻ ω, {ω | M.AT ω ≤ u}.indicator (fun ω => k (X ω)) ω ∂M.P =
                ∫⁻ y, ∫⁻ ω, {ω | M.C p.T ω ≤ u - p.σt * y}.indicator (fun ω => k (X ω)) ω ∂M.P
                  ∂(M.P.map (M.Bt p.T)) := by
              intro k hk
              let Φ : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun q =>
                {q : (ℝ × ℝ) × ℝ | q.1.1 + p.σt * q.2 ≤ u}.indicator (fun q => k q.1) q
              have hΦ : Measurable Φ := (hk.comp measurable_fst).indicator
                (measurableSet_le (by fun_prop) measurable_const)
              have e1 : ∫⁻ ω, {ω | M.AT ω ≤ u}.indicator (fun ω => k (X ω)) ω ∂M.P =
                  ∫⁻ ω, Φ (X ω, M.Bt p.T ω) ∂M.P := by
                refine lintegral_congr fun ω => ?_
                simp only [Φ, Set.indicator_apply, Model.AT, X, Set.mem_ofPred_eq]
              rw [e1, ← lintegral_map hΦ (hXmeas.prodMk hBtmeas), hmap,
                lintegral_prod_symm _ hΦ.aemeasurable]
              refine lintegral_congr fun y => ?_
              rw [lintegral_map (f := fun x => Φ (x, y))
                (hΦ.comp (measurable_id.prodMk measurable_const)) hXmeas]
              refine lintegral_congr fun ω => ?_
              have : M.C p.T ω + p.σt * y ≤ u ↔ M.C p.T ω ≤ u - p.σt * y := by
                constructor <;> intro h <;> linarith
              simp [Φ, Set.indicator, X, this]
            have hS : MeasurableSet {ω | M.AT ω ≤ u} := measurableSet_le hATmeas measurable_const
            have eM : M.PM {ω | M.AT ω ≤ u} =
                ∫⁻ ω, {ω | M.AT ω ≤ u}.indicator (fun ω => (fun x : ℝ × ℝ => ENNReal.ofReal x.2) (X ω)) ω ∂M.P := by
              rw [lintegral_indicator hS]
              unfold Model.PM
              rw [withDensity_apply _ hS]
            have eP : M.P {ω | M.AT ω ≤ u} =
                ∫⁻ ω, {ω | M.AT ω ≤ u}.indicator (fun ω => (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) (X ω)) ω ∂M.P := by
              rw [lintegral_indicator hS]; simp
            rw [eM, eP, key (fun x : ℝ × ℝ => ENNReal.ofReal x.2) (ENNReal.measurable_ofReal.comp measurable_snd),
              key (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) measurable_const]
            refine lintegral_mono fun y => ?_
            have hSv : MeasurableSet {ω | M.C p.T ω ≤ u - p.σt * y} := measurableSet_le hCmeas measurable_const
            have h1 := hCle (u - p.σt * y)
            rw [lintegral_indicator hSv, lintegral_indicator hSv]
            unfold Model.PM at h1
            rw [withDensity_apply _ hSv] at h1
            simpa [X] using h1
          -- (C) lintegral comparison
          have hlinEq : ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (R : ℝ),
              ∫⁻ ω, ENNReal.ofReal (max (R - M.AT ω) 0) ∂μ =
                ∫⁻ u, (Set.Iio R).indicator (fun u => μ {ω | M.AT ω ≤ u}) u := by
            intro μ _ R
            have hmeasS : MeasurableSet {q : Ω × ℝ | M.AT q.1 ≤ q.2 ∧ q.2 < R} :=
              (measurableSet_le (hATmeas.comp measurable_fst) measurable_snd).inter
                (measurableSet_lt measurable_snd measurable_const)
            have h1 : ∀ ω, ENNReal.ofReal (max (R - M.AT ω) 0) =
                ∫⁻ u, {q : Ω × ℝ | M.AT q.1 ≤ q.2 ∧ q.2 < R}.indicator 1 (ω, u) := by
              intro ω
              have : (fun u => {q : Ω × ℝ | M.AT q.1 ≤ q.2 ∧ q.2 < R}.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, u))
                  = (Set.Ico (M.AT ω) R).indicator 1 := by
                ext u; simp [Set.indicator, Set.mem_Ico]
              rw [this, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
              rcases le_total (R - M.AT ω) 0 with h | h
              · simp [max_eq_right h, ENNReal.ofReal_of_nonpos h]
              · simp [max_eq_left h]
            simp_rw [h1]
            rw [lintegral_lintegral_swap (f := fun ω u => {q : Ω × ℝ | M.AT q.1 ≤ q.2 ∧ q.2 < R}.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, u)) ((measurable_one.indicator hmeasS).aemeasurable)]
            refine lintegral_congr fun u => ?_
            by_cases hu : u ∈ Set.Iio R
            · rw [Set.indicator_of_mem hu]
              have : (fun ω => {q : Ω × ℝ | M.AT q.1 ≤ q.2 ∧ q.2 < R}.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, u))
                  = {ω | M.AT ω ≤ u}.indicator 1 := by
                ext ω; simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Iio.mp hu, and_true]; rfl
              rw [this, lintegral_indicator_one (measurableSet_le hATmeas measurable_const)]
            · rw [Set.indicator_of_notMem hu]
              have : (fun ω => {q : Ω × ℝ | M.AT q.1 ≤ q.2 ∧ q.2 < R}.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, u))
                  = 0 := by
                ext ω; simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Iio.not.mp hu, and_false]; rfl
              rw [this]; exact lintegral_zero_fun
          have hlin : ∀ R : ℝ, ∫⁻ ω, ENNReal.ofReal (max (R - M.AT ω) 0) ∂M.PM ≤
              ∫⁻ ω, ENNReal.ofReal (max (R - M.AT ω) 0) ∂M.P := by
            intro R
            rw [hlinEq M.PM R, hlinEq M.P R]
            refine lintegral_mono fun u => ?_
            by_cases hu : u ∈ Set.Iio R
            · simp only [Set.indicator_of_mem hu]; exact hcmp u
            · simp only [Set.indicator_of_notMem hu]; exact le_rfl
          -- (D) integrability
          have hintP : ∀ R, Integrable (fun ω => max (R - M.AT ω) 0) M.P := by
            have hpay : Integrable (fun ω => payoff p PNV RNV (M.AT ω)) M.P := by
              by_contra hni
              have := h2.2.2
              unfold nvValue at this
              rw [integral_undef hni] at this
              exact lt_irrefl _ this
            have hps : PNV - p.s ≠ 0 := by have := p.hsc; have := h2.1; intro h; linarith
            have hRNV : Integrable (fun ω => max (RNV - M.AT ω) 0) M.P := by
              have : (fun ω => max (RNV - M.AT ω) 0) = fun ω =>
                  ((PNV - p.c) * (RNV - p.b * PNV) - payoff p PNV RNV (M.AT ω)) / (PNV - p.s) := by
                ext ω; unfold payoff; field_simp; ring
              rw [this]
              exact ((integrable_const _).sub hpay).div_const _
            intro R
            refine Integrable.mono' (hRNV.add (integrable_const |R - RNV|)) ?_ ?_
            · exact (((measurable_const.sub hATmeas).max measurable_const)).aestronglyMeasurable
            · refine Filter.Eventually.of_forall fun ω => ?_
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              have := le_abs_self (R - RNV)
              have := abs_nonneg (R - RNV)
              show max (R - M.AT ω) 0 ≤ max (RNV - M.AT ω) 0 + |R - RNV|
              apply max_le
              · have := le_max_left (RNV - M.AT ω) 0; linarith
              · have := le_max_right (RNV - M.AT ω) 0; linarith
          have hnn : ∀ (μ : Measure Ω) (R : ℝ), 0 ≤ᵐ[μ] (fun ω => max (R - M.AT ω) 0) :=
            fun μ R => Filter.Eventually.of_forall fun ω => le_max_right _ _
          have hintM : ∀ R, Integrable (fun ω => max (R - M.AT ω) 0) M.PM := by
            intro R
            refine ⟨((measurable_const.sub hATmeas).max measurable_const).aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_iff_ofReal (hnn _ R)]
            refine lt_of_le_of_lt (hlin R) ?_
            rw [← hasFiniteIntegral_iff_ofReal (hnn _ R)]
            exact (hintP R).2
          have hGle : ∀ R, ∫ ω, max (R - M.AT ω) 0 ∂M.PM ≤ ∫ ω, max (R - M.AT ω) 0 ∂M.P := by
            intro R
            rw [integral_eq_lintegral_of_nonneg_ae (hnn _ R)
                ((hintM R).aestronglyMeasurable),
              integral_eq_lintegral_of_nonneg_ae (hnn _ R)
                ((hintP R).aestronglyMeasurable)]
            refine ENNReal.toReal_mono ?_ (hlin R)
            rw [← lt_top_iff_ne_top,
              ← hasFiniteIntegral_iff_ofReal (hnn _ R)]
            exact (hintP R).2
          have hGmono : Monotone (fun R => ∫ ω, max (R - M.AT ω) 0 ∂M.PM) := by
            intro a b hab
            exact integral_mono (hintM a) (hintM b) (fun ω => max_le_max (by linarith) le_rfl)
          have hGcont : Continuous (fun R => ∫ ω, max (R - M.AT ω) 0 ∂M.PM) := by
            refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
            rw [Real.dist_eq, Real.dist_eq, ← integral_sub (hintM a) (hintM b)]
            have := norm_integral_le_of_norm_le_const (μ := M.PM) (C := |a - b|)
              (f := fun ω => max (a - M.AT ω) 0 - max (b - M.AT ω) 0)
              (Filter.Eventually.of_forall fun ω => by
                rw [Real.norm_eq_abs]
                have := abs_max_sub_max_le_abs (a - M.AT ω) (b - M.AT ω) 0
                simpa using this)
            simpa [Real.norm_eq_abs] using this
          have hV0 : ∀ P R, M.V0 P R = (P - p.c) * (R - p.b * P) - (P - p.s) * ∫ ω, max (R - M.AT ω) 0 ∂M.PM := by
            intro P R
            unfold Model.V0 nvValue payoff
            rw [integral_sub (integrable_const _) ((hintM R).const_mul _), integral_const, integral_const_mul]
            simp
          have hNVf : ∀ P R, nvValue p M.P M.AT P R = (P - p.c) * (R - p.b * P) - (P - p.s) * ∫ ω, max (R - M.AT ω) 0 ∂M.P := by
            intro P R
            unfold nvValue payoff
            rw [integral_sub (integrable_const _) ((hintP R).const_mul _), integral_const, integral_const_mul]
            simp
          -- (E) analysis
          clear hlin hlinEq hcmp hCle hintP hintM hnn hIndepG hZmeasG hATmeas hBtmeas hCmeas hCmeasG hGT h1P h1M h3 hneg h5
          set GM : ℝ → ℝ := fun R => ∫ ω, max (R - M.AT ω) 0 ∂M.PM with hGMdef
          set GP : ℝ → ℝ := fun R => ∫ ω, max (R - M.AT ω) 0 ∂M.P with hGPdef
          have hGnn : ∀ R, 0 ≤ GM R := fun R => integral_nonneg (fun ω => le_max_right _ _)
          have hV0' : ∀ P R, M.V0 P R = (P - p.c) * (R - p.b * P) - (P - p.s) * GM R := hV0
          have hNVf' : ∀ P R, nvValue p M.P M.AT P R = (P - p.c) * (R - p.b * P) - (P - p.s) * GP R := hNVf
          have hGle' : ∀ R, GM R ≤ GP R := hGle
          have hGmono' : Monotone GM := hGmono
          have hGcont' : Continuous GM := hGcont
          clear_value GM GP
          clear hV0 hNVf hGle hGmono hGcont
          have hV0 := hV0'
          have hNVf := hNVf'
          have hGle := hGle'
          have hGmono := hGmono'
          have hGcont := hGcont'
          clear hV0' hNVf' hGle' hGmono' hGcont'
          have hb := p.hb
          have hsc := p.hsc
          obtain ⟨hcP, hQ, hNpos⟩ := h2
          set N := nvValue p M.P M.AT PNV RNV with hNdef
          -- generic clamp lemma
          have clampMax : ∀ (G : ℝ → ℝ) (R P' : ℝ), p.b * p.c ≤ R → p.c ≤ P' → p.b * P' ≤ R →
              p.c ≤ max p.c (min (R / p.b) ((R + p.b * p.c - G R) / (2 * p.b))) ∧
              p.b * max p.c (min (R / p.b) ((R + p.b * p.c - G R) / (2 * p.b))) ≤ R ∧
              (P' - p.c) * (R - p.b * P') - (P' - p.s) * G R ≤
                (max p.c (min (R / p.b) ((R + p.b * p.c - G R) / (2 * p.b))) - p.c) *
                  (R - p.b * max p.c (min (R / p.b) ((R + p.b * p.c - G R) / (2 * p.b)))) -
                (max p.c (min (R / p.b) ((R + p.b * p.c - G R) / (2 * p.b))) - p.s) * G R := by
            intro G R P' hR h1 h2
            set v := (R + p.b * p.c - G R) / (2 * p.b) with hv
            set hi := R / p.b with hhi
            have hbhi : p.b * hi = R := by rw [hhi]; field_simp
            have hbv : 2 * p.b * v = R + p.b * p.c - G R := by rw [hv]; field_simp
            have hGR : G R = R + p.b * p.c - 2 * p.b * v := by linarith
            have hchi : p.c ≤ hi := by
              by_contra h; push_neg at h; nlinarith
            have hP'hi : P' ≤ hi := by
              by_contra h; push_neg at h; nlinarith
            rw [hGR]
            rcases le_total v p.c with hvc | hvc
            · have : max p.c (min hi v) = p.c := max_eq_left (le_trans (min_le_right _ _) hvc)
              rw [this]
              refine ⟨le_rfl, by nlinarith, ?_⟩
              nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hvc), hb.le]
            rcases le_total v hi with hvh | hvh
            · have : max p.c (min hi v) = v := by rw [min_eq_right hvh, max_eq_right hvc]
              rw [this]
              refine ⟨hvc, by nlinarith, ?_⟩
              nlinarith [mul_nonneg hb.le (sq_nonneg (v - P'))]
            · have : max p.c (min hi v) = hi := by rw [min_eq_left hvh, max_eq_right hchi]
              rw [this]
              refine ⟨hchi, by linarith, ?_⟩
              nlinarith [mul_nonneg (sub_nonneg.2 hP'hi) (sub_nonneg.2 hP'hi), mul_nonneg (sub_nonneg.2 hP'hi) (sub_nonneg.2 hvh), hb.le]
          -- generic FOC lemma
          have foc : ∀ (G : ℝ → ℝ) (R P0 : ℝ), p.c < P0 → p.b * P0 < R →
              (∀ P', p.c ≤ P' → p.b * P' ≤ R →
                (P' - p.c) * (R - p.b * P') - (P' - p.s) * G R ≤ (P0 - p.c) * (R - p.b * P0) - (P0 - p.s) * G R) →
              2 * p.b * P0 = R + p.b * p.c - G R := by
            intro G R P0 h1 h2 hmax
            have hR : p.b * p.c ≤ R := by nlinarith
            set v := (R + p.b * p.c - G R) / (2 * p.b) with hv
            set hi := R / p.b with hhi
            have hbhi : p.b * hi = R := by rw [hhi]; field_simp
            have hbv : 2 * p.b * v = R + p.b * p.c - G R := by rw [hv]; field_simp
            have hGR : G R = R + p.b * p.c - 2 * p.b * v := by linarith
            have hP0hi : P0 < hi := by
              by_contra h; push_neg at h; nlinarith
            rw [hGR] at hmax ⊢
            rcases le_total v p.c with hvc | hvc
            · have := hmax p.c le_rfl hR
              nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1), mul_nonneg (sub_pos.2 h1).le (sub_nonneg.2 hvc)]
            rcases le_total v hi with hvh | hvh
            · have := hmax v hvc (by nlinarith)
              have hsq : (P0 - v) ^ 2 = 0 := by
                nlinarith [mul_nonneg hb.le (sq_nonneg (P0 - v)), sq_nonneg (P0 - v)]
              have : P0 = v := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq; linarith
              rw [this]; ring
            · have := hmax hi (by linarith) (by linarith)
              nlinarith [mul_pos (sub_pos.2 hP0hi) (sub_pos.2 hP0hi), mul_nonneg (sub_pos.2 hP0hi).le (sub_nonneg.2 hvh)]
          have valf : ∀ (G : ℝ → ℝ) (R P : ℝ), 2 * p.b * P = R + p.b * p.c - G R →
              (P - p.c) * (R - p.b * P) - (P - p.s) * G R = p.b * (P - p.c) ^ 2 - (p.c - p.s) * G R := by
            intro G R P h
            linear_combination (-(P - p.c)) * h
          -- clamp function
          set P0 : ℝ → ℝ := fun R => max p.c (min (R / p.b) ((R + p.b * p.c - GM R) / (2 * p.b))) with hP0
          set f : ℝ → ℝ := fun R => (P0 R - p.c) * (R - p.b * P0 R) - (P0 R - p.s) * GM R with hf
          have secmax : ∀ R, p.b * p.c ≤ R → IsSecMaxP M (P0 R) R := by
            intro R hR
            have h := clampMax GM R p.c hR le_rfl hR
            refine ⟨⟨h.1, h.2.1⟩, ?_⟩
            rintro P' ⟨h1, h2⟩
            rw [hV0, hV0]
            exact (clampMax GM R P' hR h1 h2).2.2
          have hP0cont : Continuous P0 := by
            exact continuous_const.max ((continuous_id.div_const _).min
              (((continuous_id.add continuous_const).sub hGcont).div_const _))
          have hfcont : Continuous f := by
            exact ((hP0cont.sub continuous_const).mul (continuous_id.sub (continuous_const.mul hP0cont))).sub
              ((hP0cont.sub continuous_const).mul hGcont)
          have hdomNV := hNV.1
          obtain ⟨hcPNV, hbPNV⟩ := hdomNV
          have hbcR : p.b * p.c ≤ RNV := by nlinarith
          have hfbc : f (p.b * p.c) ≤ 0 := by
            have : P0 (p.b * p.c) = p.c := by
              simp only [hP0]
              have : p.b * p.c / p.b = p.c := by field_simp
              rw [this]
              exact max_eq_left (min_le_left _ _)
            simp only [hf, this, sub_self, zero_mul, zero_sub]
            nlinarith [hGnn (p.b * p.c)]
          have hNform : N = (PNV - p.c) * (RNV - p.b * PNV) - (PNV - p.s) * GP RNV := hNVf PNV RNV
          have hfRNV : N ≤ f RNV := by
            have h := (clampMax GM RNV PNV hbcR hcPNV hbPNV).2.2
            have hg := hGle RNV
            have : (PNV - p.s) * GM RNV ≤ (PNV - p.s) * GP RNV :=
              mul_le_mul_of_nonneg_left hg (by linarith)
            simp only [hf]
            linarith
          have hfR_ge : ∀ R P, p.b * p.c ≤ R → IsSecMaxP M P R → M.V0 P R = f R := by
            intro R P hR hP
            have h1 := hP.2 (P0 R) (secmax R hR).1
            have h2 := (secmax R hR).2 P hP.1
            rw [hV0, hV0] at h1 h2
            rw [hV0]
            simp only [hf]
            linarith
          set S' : Set ℝ := Set.Icc (p.b * p.c) RNV ∩ {R | f R = N} with hS'
          have hS'closed : IsClosed S' := isClosed_Icc.inter (isClosed_eq hfcont continuous_const)
          have hS'ne : S'.Nonempty := by
            have := intermediate_value_Icc hbcR hfcont.continuousOn ⟨by linarith, hfRNV⟩
            obtain ⟨R, hR, hfR⟩ := this
            exact ⟨R, hR, hfR⟩
          have hbdd : BddBelow S' := ⟨p.b * p.c, fun x hx => hx.1.1⟩
          have hRs : sInf S' ∈ S' := hS'closed.csInf_mem hS'ne hbdd
          refine ⟨sInf S', ⟨?_, ?_⟩, hRs.1.2, ?_⟩
          · refine ⟨P0 (sInf S'), secmax _ hRs.1.1, ?_⟩
            rw [hfR_ge _ _ hRs.1.1 (secmax _ hRs.1.1)]
            exact hRs.2
          · rintro R ⟨P, hP, hPV⟩
            obtain ⟨h1, h2⟩ := hP.1
            have hR : p.b * p.c ≤ R := by nlinarith
            by_cases hRR : R ≤ RNV
            · apply csInf_le hbdd
              refine ⟨⟨hR, hRR⟩, ?_⟩
              show f R = N
              rw [← hfR_ge R P hR hP]; exact hPV
            · linarith [hRs.1.2]
          · intro Ps hPs
            set Rs := sInf S' with hRsdef
            have hVs : M.V0 Ps Rs = N := by rw [hfR_ge Rs Ps hRs.1.1 hPs]; exact hRs.2
            rw [hV0] at hVs
            have hc1 : p.c ≤ Ps := hPs.1.1
            have hc2 : p.b * Ps ≤ Rs := hPs.1.2
            have hGs := hGnn Rs
            have hint1 : p.c < Ps := by
              rcases lt_or_eq_of_le hc1 with h | h
              · exact h
              · exfalso; rw [← h] at hVs
                have hsc := p.hsc
                have e : (p.c - p.c) * (Rs - p.b * p.c) = 0 := by ring
                have e2 : 0 ≤ (p.c - p.s) * GM Rs := mul_nonneg (sub_nonneg.2 hsc.le) hGs
                linarith
            have hint2 : p.b * Ps < Rs := by
              rcases lt_or_eq_of_le hc2 with h | h
              · exact h
              · exfalso; rw [h] at hVs
                have hsc := p.hsc
                have e : (Ps - p.c) * (Rs - Rs) = 0 := by ring
                have e2 : 0 ≤ (Ps - p.s) * GM Rs := mul_nonneg (sub_nonneg.2 (hsc.le.trans hc1)) hGs
                linarith
            have hfocS : 2 * p.b * Ps = Rs + p.b * p.c - GM Rs := by
              apply foc GM Rs Ps hint1 hint2
              intro P' h1 h2
              have := hPs.2 P' ⟨h1, h2⟩
              rw [hV0, hV0] at this
              exact this
            have hfocN : 2 * p.b * PNV = RNV + p.b * p.c - GP RNV := by
              apply foc GP RNV PNV hcP (by linarith)
              intro P' h1 h2
              have := hNV.2 P' RNV ⟨h1, h2⟩
              rw [hNVf, hNVf] at this
              exact this
            have e1 := valf GM Rs Ps hfocS
            have e2 := valf GP RNV PNV hfocN
            have hmono : GM Rs ≤ GM RNV := hGmono hRs.1.2
            have hle := hGle RNV
            have hVs' : (Ps - p.c) * (Rs - p.b * Ps) - (Ps - p.s) * GM Rs = N := hVs
            have k1 : p.b * (Ps - p.c) ^ 2 - (p.c - p.s) * GM Rs = N := by rw [← e1]; exact hVs'
            have k2 : p.b * (PNV - p.c) ^ 2 - (p.c - p.s) * GP RNV = N := by rw [← e2]; exact hNform.symm
            have k4 : (p.c - p.s) * GM Rs ≤ (p.c - p.s) * GP RNV :=
              mul_le_mul_of_nonneg_left (le_trans hmono hle) (by linarith)
            by_contra hcon
            push_neg at hcon
            have k3 : 0 < p.b * ((Ps - p.c) ^ 2 - (PNV - p.c) ^ 2) := by
              apply mul_pos hb
              have : (Ps - p.c) ^ 2 - (PNV - p.c) ^ 2 = (Ps - PNV) * (Ps - p.c + (PNV - p.c)) := by ring
              rw [this]
              exact mul_pos (sub_pos.2 hcon) (by linarith)
            linarith [mul_sub p.b ((Ps - p.c) ^ 2) ((PNV - p.c) ^ 2)]
