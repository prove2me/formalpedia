-- Prove2me | solution 1 for SocialManip.Beliefs.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:52:51.026406+00:00
-- url     : https://prove2.me/submissions/960e12d7-397c-430b-8ccb-24d7c2bf9c41

import Mathlib
import Definitions.hex_0f.hex_e7.Def_SocialManip_Beliefs_Setting
import Definitions.hex_fb.hex_95.Def_SocialManip_Beliefs_Supplement_Network
import Definitions.hex_92.hex_b8.Def_SocialManip_Beliefs_Supplement_Game

open MeasureTheory

open SocialManip
open SocialManip.Beliefs
open SocialManip.Beliefs.Supplement

open SocialManip.Beliefs
set_option maxHeartbeats 0

theorem solution {n : ℕ} (M : Model n) (hS : M.Standing) (hq : 0 < M.q ∧ M.q < 1)
    (hlamStar : 0 < M.lamStar) (adj : Fin n → Fin n → Prop) :
    ∃ Pset : Set (ℝ × ℝ × ℝ), Pset ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 ×ˢ Set.Ioo (-1) 1 ∧
      volume Pset = 0 ∧
      ∀ e l c : ℝ, 0 < e → 0 < l → -1 < c → c < 1 → (e, l, c) ∉ Pset →
        ({ M with ε := e, lam := l, b := c } : Model n).Assumption1 adj →
        EssentiallyUnique ({ M with ε := e, lam := l, b := c } : Model n) := by
          open Filter Topology ProbabilityTheory in
          classical
          -- limiting personal belief in `R` of agent `i`, given state `y`, report `yh`, targeting `x`
          let uLim : State → State → (Fin n → Bool) → Fin n → ℝ := fun y yh x i =>
            if M.p i = 1 / 2 then 1 - M.q else truth (if x i then yh else y) State.R
          -- the deterministic DeGroot recursion driven by the limiting personal beliefs
          let gLim : State → State → (Fin n → Bool) → ℕ → Fin n → ℝ := fun y yh x =>
            fun k => Nat.rec (motive := fun _ => Fin n → ℝ)
              (fun i => if i ∈ M.B then truth y State.R else priorOf M.q State.R)
              (fun _ g i => if i ∈ M.B then truth y State.R else M.θ i * uLim y yh x i + ∑ j, M.α i j * g j) k
          -- limiting terminal beliefs
          let vLim : State → State → (Fin n → Bool) → Fin n → ℝ := fun y yh x i =>
            Filter.limUnder Filter.atTop (fun k => gLim y yh x k i)
          -- bad cost parameters: ties between distinct (count, cost) pairs; bad `b`: thresholds hit
          let Ebad : Set ℝ := Set.range ((↑) : ℚ → ℝ)
          let Cbad : Set ℝ := Set.range (fun t : State × State × (Fin n → Bool) × Fin n =>
            1 - 2 * vLim t.1 t.2.1 t.2.2.1 t.2.2.2)
          have hE : Ebad.Countable := Set.countable_range _
          have hC : Cbad.Countable := Set.countable_range _
          refine ⟨(Set.Ioi 0 ×ˢ Set.Ioi 0 ×ˢ Set.Ioo (-1) 1) ∩
              ((Ebad ×ˢ (Set.univ : Set (ℝ × ℝ))) ∪ (Set.univ : Set ℝ) ×ˢ ((Set.univ : Set ℝ) ×ˢ Cbad)),
            Set.inter_subset_left, ?_, ?_⟩
          · apply measure_mono_null Set.inter_subset_right
            apply measure_union_null
            · rw [Measure.volume_eq_prod, Measure.prod_prod, hE.measure_zero, zero_mul]
            · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
                hC.measure_zero, mul_zero, mul_zero]
          intro e l c he hl hc1 hc2 hnot hA
          have heE : e ∉ Ebad := fun h => hnot ⟨⟨he, hl, hc1, hc2⟩, Or.inl ⟨h, trivial⟩⟩
          have hcC : c ∉ Cbad := fun h => hnot ⟨⟨he, hl, hc1, hc2⟩, Or.inr ⟨trivial, trivial, h⟩⟩
          intro κ hκ
          set M' : Model n := { M with ε := e, lam := l, b := c } with hM'
          set thr : ℝ := (1 - c) / 2 with hthr
          have hsep : ∀ y yh x i, vLim y yh x i ≠ thr := by
            intro y yh x i h
            apply hcC
            exact ⟨(y, yh, x, i), by simp only [h, hthr]; ring⟩
          let ind : State → State → (Fin n → Bool) → Fin n → ℝ := fun y yh x i =>
            if thr < vLim y yh x i then 1 else 0
          let bad : State → State → (Fin n → Bool) → Fin n → ℝ → Set (Sample n) := fun y yh x i T =>
            {ω | ¬ ((thr < vLim y yh x i → thr < beliefR M' y yh x ω T i) ∧
                    (vLim y yh x i < thr → beliefR M' y yh x ω T i < thr))}
          have hαnn : ∀ j ∉ M.B, ∀ l, 0 ≤ M.α j l := hS.2.2.1
          have hθnn : ∀ j ∉ M.B, 0 ≤ M.θ j := hS.2.1
          have hsum1 : ∀ j ∉ M.B, M.θ j + ∑ l, M.α j l = 1 := hS.2.2.2
          have hadj : ∀ i ∉ M.B, ∀ j, adj i j ↔ 0 < M.α i j := hA.2.1
          have hconn : ∀ i j, i ≠ j → Relation.TransGen adj i j := hA.2.2.1
          have hθp : ∀ i ∉ M.B, (0 < M.θ i ↔ 1 / 2 < M.p i) := hA.2.2.2.1
          have hp5 : ∃ i, 1 / 2 < M.p i := hA.2.2.2.2
          have hA1 : ∀ i, M.p i < (M.lamStar + l) / (2 * l) := hA.1
          have AS : ∀ y yh x, ∀ᵐ ω ∂(sampleMeasure M' y), ∀ i, i ∉ M.B → 0 < M.θ i →
              Tendsto (fun T : ℝ => personalR M' yh x ω i T) atTop
                (𝓝 (truth (if x i then yh else y) State.R)) := by
            intro y yh x
            have hp := hS.1
            have hq0 := hq.1
            have hq1 := hq.2
            have hlamS := hlamStar
            have hlam : 0 < l := hl

            have hgen : ∀ (ι X : Type) [MeasurableSpace X] (P : ι → Measure X)
                [∀ i, IsProbabilityMeasure (P i)] (g : ℕ → ι) (_ : Function.Injective g)
                (_ : ∀ k, P (g k) = P (g 0)) (φ : X → ℝ) (_ : Measurable φ)
                (_ : Integrable φ (P (g 0))),
                ∀ᵐ ω ∂(Measure.infinitePi P), Tendsto (fun m : ℕ =>
                  (∑ k ∈ Finset.range m, φ (ω (g k))) / m) atTop (𝓝 (∫ z, φ z ∂(P (g 0)))) := by
              intro ι X _ P _ g hg hP φ hφ hint
              have hind := iIndepFun_infinitePi (P := P) (X := fun _ => φ) (fun _ => hφ)
              have hmap : ∀ k, (Measure.infinitePi P).map (fun ω => φ (ω (g k))) = (P (g 0)).map φ := by
                intro k
                rw [← hP k, ← Measure.infinitePi_map_eval P (g k), Measure.map_map hφ (by fun_prop)]
                rfl
              have hint0 : Integrable (fun ω : (i : ι) → X => φ (ω (g 0))) (Measure.infinitePi P) := by
                have := (integrable_map_measure (f := fun ω : (i : ι) → X => ω (g 0)) (g := φ)
                  (by rw [Measure.infinitePi_map_eval P (g 0)]; exact hφ.aestronglyMeasurable)
                  (measurable_pi_apply (g 0)).aemeasurable).1
                rw [Measure.infinitePi_map_eval P (g 0)] at this
                exact this hint
              have h := strong_law_ae_real (μ := Measure.infinitePi P)
                (fun k ω => φ (ω (g k))) hint0
                (fun a b hab => hind.indepFun (hg.ne hab))
                (fun k => ⟨(hφ.comp (measurable_pi_apply (g k))).aemeasurable,
                  (hφ.comp (measurable_pi_apply (g 0))).aemeasurable, by rw [hmap k, hmap 0]⟩)
              have hmean : ∫ ω, φ (ω (g 0)) ∂(Measure.infinitePi P) = ∫ z, φ z ∂(P (g 0)) := by
                have := integral_map (μ := Measure.infinitePi P) (φ := fun ω : (i : ι) → X => ω (g 0)) (f := φ)
                  (measurable_pi_apply (g 0)).aemeasurable
                  (by rw [Measure.infinitePi_map_eval P (g 0)]; exact hφ.aestronglyMeasurable)
                rw [Measure.infinitePi_map_eval P (g 0)] at this
                exact this.symm
              rw [hmean] at h
              exact h
            have hexp_nn : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x := by
              rw [ae_iff]
              simp only [not_le]
              show gammaMeasure 1 1 (Set.Iio 0) = 0
              rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
              exact lintegral_gammaPDF_of_nonpos le_rfl
            have hexp_int : Integrable (fun x : ℝ => x) (expMeasure 1) := by
              show Integrable (fun x : ℝ => x) (volume.withDensity (gammaPDF 1 1))
              rw [MeasureTheory.integrable_withDensity_iff_integrable_smul' (f := gammaPDF 1 1) (measurable_gammaPDFReal 1 1).ennreal_ofReal
                (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
              have h2 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
              have h3 : (fun x : ℝ => (gammaPDF 1 1 x).toReal • x) =
                  Set.indicator (Set.Ioi 0) (fun x : ℝ => Real.exp (-x) * x ^ ((2:ℝ) - 1)) := by
                funext x
                simp only [gammaPDF, gammaPDFReal, smul_eq_mul, Set.indicator_apply, Set.mem_Ioi]
                rcases lt_trichotomy x 0 with h | h | h
                · simp [not_le.2 h, not_lt.2 h.le]
                · simp [h]
                · rw [if_pos h.le, if_pos h, ENNReal.toReal_ofReal (by positivity)]
                  norm_num
              rw [h3]
              exact h2.integrable_indicator measurableSet_Ioi
            have hexp_pos : 0 < ∫ x, x ∂(expMeasure 1) := by
              rw [integral_pos_iff_support_of_nonneg_ae hexp_nn hexp_int]
              have hsupp : Function.support (fun x : ℝ => x) = {0}ᶜ := by
                ext x; simp
              rw [hsupp]
              have h0 : expMeasure 1 {0} = 0 := by
                show gammaMeasure 1 1 {0} = 0
                rw [gammaMeasure]
                exact withDensity_absolutelyContinuous _ _ (by simp)
              have := isProbabilityMeasure_expMeasure (r := 1) one_pos
              rw [prob_compl_eq_one_sub (measurableSet_singleton 0), h0]
              simp
            have hrenew : ∀ (e : ℕ → ℝ) (μ r ρ : ℝ) (φ : ℕ → Prop) [DecidablePred φ], 0 < μ → 0 < r →
                Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, e l) / m) atTop (𝓝 μ) →
                Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, if φ k then (1:ℝ) else 0) / K) atTop (𝓝 ρ) →
                Tendsto (fun t : ℝ => ({k : ℕ | (∑ l ∈ Finset.range (k + 1), e l) / r ≤ t ∧ φ k}.ncard : ℝ)
                  / t) atTop (𝓝 (r * ρ / μ)) := by
              intro e μ r ρ φ _ hμ hr hS hC
              set C : ℕ → ℝ := fun K => ∑ k ∈ Finset.range K, if φ k then (1:ℝ) else 0 with hCdef
              have hCcard : ∀ K, C K = (((Finset.range K).filter φ).card : ℝ) := by
                intro K; simp [hCdef, Finset.sum_boole]
              have hρ : 0 ≤ ρ := ge_of_tendsto' hC fun K => div_nonneg
                (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
              have hCcomp : ∀ (g : ℝ → ℕ) (c : ℝ), Tendsto g atTop atTop →
                  Tendsto (fun t => (g t : ℝ) / t) atTop (𝓝 c) →
                  Tendsto (fun t => C (g t) / t) atTop (𝓝 (ρ * c)) := by
                intro g c hg hgc
                refine ((hC.comp hg).mul hgc).congr fun t => ?_
                simp only [Function.comp]
                rcases Nat.eq_zero_or_pos (g t) with h | h
                · simp [h, hCdef]
                · have : (g t : ℝ) ≠ 0 := by positivity
                  field_simp
                  rfl
              set Sx : ℝ → Set ℕ := fun t => {k : ℕ | (∑ l ∈ Finset.range (k + 1), e l) / r ≤ t ∧ φ k}
                with hSx
              have hup : ∀ ε, 0 < ε → ε < μ → ∃ M' : ℕ, ∀ t, Sx t ⊆
                  ↑((Finset.range (M' + ⌊(r / (μ - ε)) * t⌋₊ + 1)).filter φ) := by
                intro ε hε hεμ
                obtain ⟨M', hM'⟩ := eventually_atTop.1 (hS.eventually (lt_mem_nhds (show μ - ε < μ by linarith)))
                refine ⟨M', fun t k hk => ?_⟩
                obtain ⟨hk1, hk2⟩ := hk
                simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
                refine ⟨?_, hk2⟩
                by_cases hkM : M' ≤ k + 1
                · have h1 := hM' (k+1) hkM
                  have hpos : (0:ℝ) < (k+1 : ℕ) := by positivity
                  rw [lt_div_iff₀ hpos] at h1
                  rw [div_le_iff₀ hr] at hk1
                  have h2 : ((k + 1 : ℕ) : ℝ) ≤ (r / (μ - ε)) * t := by
                    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; push_cast at h1 ⊢; linarith only [h1, hk1]
                  have h3 := Nat.le_floor h2
                  omega
                · omega
              have hfin : ∀ t, (Sx t).Finite := by
                obtain ⟨M', hM'⟩ := hup (μ/2) (by linarith) (by linarith)
                exact fun t => (Finset.finite_toSet _).subset (hM' t)
              rw [tendsto_order]
              constructor
              · intro a ha
                have hcont : Tendsto (fun ε => r * ρ / (μ + ε)) (𝓝[>] 0) (𝓝 (r * ρ / μ)) := by
                  apply tendsto_nhdsWithin_of_tendsto_nhds
                  have : ContinuousAt (fun ε => r * ρ / (μ + ε)) 0 :=
                    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simp; linarith)
                  simpa using this.tendsto
                obtain ⟨ε, hε1, hε2⟩ := ((hcont.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
                change 0 < ε at hε2
                obtain ⟨M, hM⟩ := eventually_atTop.1 (hS.eventually (gt_mem_nhds (show μ < μ + ε by linarith)))
                set g : ℝ → ℕ := fun t => ⌊(r / (μ + ε)) * t⌋₊ with hg
                have hgt : Tendsto (fun t => (g t : ℝ) / t) atTop (𝓝 (r / (μ + ε))) :=
                  tendsto_nat_floor_mul_div_atTop (by positivity)
                have hgtop : Tendsto g atTop atTop :=
                  tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
                have hlow := (hCcomp g _ hgtop hgt).sub ((tendsto_const_nhds (x := (M:ℝ))).div_atTop tendsto_id)
                have hlim : a < ρ * (r / (μ + ε)) - 0 := by
                  have h' : a < r * ρ / (μ + ε) := hε1
                  rw [sub_zero]; linarith [show ρ * (r/(μ+ε)) = r*ρ/(μ+ε) by ring]
                filter_upwards [hlow.eventually (lt_mem_nhds hlim), eventually_gt_atTop (0:ℝ)] with t ht htpos
                refine lt_of_lt_of_le ht ?_
                simp only [id, ← sub_div]
                apply div_le_div_of_nonneg_right _ htpos.le
                have hsub : ↑((Finset.range (g t)).filter φ \ Finset.range M) ⊆ Sx t := by
                  intro k hk
                  simp only [Finset.coe_sdiff, Finset.coe_filter, Finset.mem_range, Set.mem_diff,
                    Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio, not_lt] at hk
                  obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
                  refine ⟨?_, hk2⟩
                  have h1 := hM (k+1) (by omega)
                  have hpos : (0:ℝ) < (k+1 : ℕ) := by positivity
                  rw [div_lt_iff₀ hpos] at h1
                  rw [div_le_iff₀ hr]
                  have h2 : ((k + 1 : ℕ) : ℝ) ≤ (r / (μ + ε)) * t := by
                    have := Nat.floor_le (show 0 ≤ (r / (μ + ε)) * t by positivity)
                    have h4 : k + 1 ≤ g t := hk1
                    exact le_trans (by exact_mod_cast h4) this
                  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h2
                  push_cast at h1 h2; linarith only [h1, h2]
                have h5 := Set.ncard_le_ncard hsub (hfin t)
                rw [Set.ncard_coe_finset] at h5
                have h6 := Finset.le_card_sdiff (Finset.range M) ((Finset.range (g t)).filter φ)
                rw [Finset.card_range] at h6
                rw [hCcard]
                have : (((Finset.range (g t)).filter φ).card : ℝ) ≤ (Sx t).ncard + M := by
                  exact_mod_cast (by omega : ((Finset.range (g t)).filter φ).card ≤ (Sx t).ncard + M)
                linarith
              · intro b hb
                have hcont : Tendsto (fun ε => r * ρ / (μ - ε)) (𝓝[>] 0) (𝓝 (r * ρ / μ)) := by
                  apply tendsto_nhdsWithin_of_tendsto_nhds
                  have : ContinuousAt (fun ε => r * ρ / (μ - ε)) 0 :=
                    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)
                  simpa using this.tendsto
                obtain ⟨ε, ⟨hε1, hε3⟩, hε2⟩ := (((hcont.eventually (gt_mem_nhds hb)).and
                  (Ioo_mem_nhdsGT hμ))).and self_mem_nhdsWithin |>.exists
                change 0 < ε at hε2
                change 0 < ε ∧ ε < μ at hε3
                obtain ⟨M', hM'⟩ := hup ε hε2 hε3.2
                set g : ℝ → ℕ := fun t => M' + ⌊(r / (μ - ε)) * t⌋₊ + 1 with hg
                have hgt : Tendsto (fun t => (g t : ℝ) / t) atTop (𝓝 (0 + r / (μ - ε))) := by
                  have h1 := (tendsto_const_nhds (x := ((M' + 1 : ℕ) : ℝ))).div_atTop tendsto_id
                  have h2 : Tendsto (fun t : ℝ => (⌊(r / (μ - ε)) * t⌋₊ : ℝ) / t) atTop (𝓝 (r / (μ - ε))) :=
                    tendsto_nat_floor_mul_div_atTop (by have := hε3.2; positivity)
                  refine (h1.add h2).congr fun t => ?_
                  simp only [hg, id]; push_cast; ring
                rw [zero_add] at hgt
                have hgtop : Tendsto g atTop atTop := by
                  refine tendsto_atTop_mono (fun t => ?_) (tendsto_nat_floor_atTop.comp
                    (tendsto_id.const_mul_atTop (show 0 < r / (μ - ε) by have := hε3.2; positivity)))
                  simp only [hg, Function.comp, id]; omega
                have hlim : ρ * (r / (μ - ε)) < b := by
                  have h' : r * ρ / (μ - ε) < b := hε1
                  linarith [show ρ * (r/(μ-ε)) = r*ρ/(μ-ε) by ring]
                filter_upwards [(hCcomp g _ hgtop hgt).eventually (gt_mem_nhds hlim),
                  eventually_gt_atTop (0:ℝ)] with t ht htpos
                refine lt_of_le_of_lt ?_ ht
                apply div_le_div_of_nonneg_right _ htpos.le
                have h5 := Set.ncard_le_ncard (hM' t) (Finset.finite_toSet _)
                rw [Set.ncard_coe_finset] at h5
                rw [hCcard]; exact_mod_cast h5
            have hmarks0 : ∀ j : Fin n, ∀ s : State, ∀ᵐ ω1 ∂(Measure.infinitePi fun k : Fin n × ℕ =>
                bernoulliMeasure State.S State.R (clampProb (organicProbS (M.p k.1) y))),
                Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, (if ω1 (j, k) = s then (1:ℝ) else 0)) / K)
                  atTop (𝓝 (if s = y then M.p j else 1 - M.p j)) := by
              intro j s
              have h := hgen (Fin n × ℕ) State (fun k : Fin n × ℕ =>
                bernoulliMeasure State.S State.R (clampProb (organicProbS (M.p k.1) y))) (fun k => (j, k))
                (fun a b h => by simpa using h) (fun k => rfl) (fun z => if z = s then (1:ℝ) else 0)
                (measurable_of_finite _) (Integrable.of_finite)
              have hmean : ∫ z, (if z = s then (1:ℝ) else 0) ∂(bernoulliMeasure State.S State.R
                  (clampProb (organicProbS (M.p j) y))) = if s = y then M.p j else 1 - M.p j := by
                have e1 : (fun z : State => if z = s then (1:ℝ) else 0) = Set.indicator {s} 1 := by
                  funext z; simp [Set.indicator_apply]
                rw [e1, integral_indicator_one (measurableSet_singleton s)]
                have hpj := hp j
                have hcl : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ((clampProb z : unitInterval) : ℝ) = z := by
                  intro z h0 h1; unfold clampProb; rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]
                cases s <;> cases y <;>
                  simp [bernoulliMeasure_real_apply, organicProbS, unitInterval.coe_symm_eq] <;>
                  rw [hcl] <;> linarith

              rw [hmean] at h
              exact h
            have hmarks : ∀ᵐ ω ∂(sampleMeasure M' y), ∀ j s, Tendsto (fun K : ℕ =>
                (∑ k ∈ Finset.range K, (if ω.1 (j, k) = s then (1:ℝ) else 0)) / K) atTop
                  (𝓝 (if s = y then M.p j else 1 - M.p j)) := by
              have := ae_all_iff.2 fun j => ae_all_iff.2 fun s => hmarks0 j s
              unfold sampleMeasure
              exact Measure.quasiMeasurePreserving_fst.ae this
            set μe : ℝ := ∫ x, x ∂(expMeasure 1) with hμe
            have hclk0 : ∀ᵐ e : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ => expMeasure 1),
                Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, e l) / (m:ℝ)) atTop (𝓝 μe) :=
              hgen ℕ ℝ (fun _ => expMeasure 1) id Function.injective_id (fun _ => rfl) id measurable_id
                hexp_int
            have hclk : ∀ᵐ ω ∂(sampleMeasure M' y),
                Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, ω.2.1 l) / (m:ℝ)) atTop (𝓝 μe) ∧
                Tendsto (fun m : ℕ => (∑ l ∈ Finset.range m, ω.2.2 l) / (m:ℝ)) atTop (𝓝 μe) := by
              unfold sampleMeasure
              have h2 := (Measure.quasiMeasurePreserving_fst.ae hclk0).and
                (Measure.quasiMeasurePreserving_snd.ae hclk0)
              exact Measure.quasiMeasurePreserving_snd.ae h2
            filter_upwards [hmarks, hclk] with ω hmk hck
            intro i hi hθpos
            have hp2 : 1/2 < M.p i := (hθp i hi).1 hθpos
            obtain ⟨hp1, hp3⟩ := hp i
            set ρ := (1 - M.p i) / M.p i with hρ
            have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
            have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
            have hO : ∀ s : State, Tendsto (fun t : ℝ =>
                ({k : ℕ | arrivalTime ω.2.1 l k ≤ t ∧ ω.1 (i, k) = s}.ncard : ℝ) / t) atTop
                (𝓝 (l * (if s = y then M.p i else 1 - M.p i) / μe)) :=
              fun s => hrenew ω.2.1 μe l _ (fun k => ω.1 (i, k) = s) hexp_pos hlam hck.1 (hmk i s)
            have hP : Tendsto (fun t : ℝ => ({k : ℕ | arrivalTime ω.2.2 M.lamStar k ≤ t}.ncard : ℝ) / t)
                atTop (𝓝 (M.lamStar * 1 / μe)) := by
              have h1 : Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K,
                  if (fun _ : ℕ => True) k then (1:ℝ) else 0) / K) atTop (𝓝 1) := by
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [eventually_gt_atTop 0] with K hK
                have : (K:ℝ) ≠ 0 := by positivity
                simp [this]
              have := hrenew ω.2.2 μe M.lamStar 1 (fun _ => True) hexp_pos hlamS hck.2 h1
              simpa [arrivalTime] using this
            -- the dominant state z and the other state o
            set z : State := if x i then yh else y with hz
            set o : State := if z = State.S then State.R else State.S with ho
            have hzo : z ≠ o := by rw [ho]; cases z <;> simp
            have hcnt : ∀ t s, (countAt M' yh x ω i t s : ℝ) =
                ({k | arrivalTime ω.2.1 l k ≤ t ∧ ω.1 (i, k) = s}.ncard : ℝ) +
                (if x i = true ∧ yh = s then ({k : ℕ | arrivalTime ω.2.2 M.lamStar k ≤ t}.ncard : ℝ) else 0) := by
              intro t s
              simp only [countAt]
              push_cast
              split_ifs <;> rfl
            have hCs : ∀ s, Tendsto (fun t => (countAt M' yh x ω i t s : ℝ) / t) atTop
                (𝓝 (l * (if s = y then M.p i else 1 - M.p i) / μe +
                  (if x i = true ∧ yh = s then M.lamStar * 1 / μe else 0))) := by
              intro s
              refine Tendsto.congr (fun t => ?_) ((hO s).add (?_ : Tendsto (fun t : ℝ =>
                (if x i = true ∧ yh = s then ({k : ℕ | arrivalTime ω.2.2 M.lamStar k ≤ t}.ncard : ℝ) else 0) / t)
                atTop _))
              · rw [hcnt, add_div]
              · split_ifs
                · exact hP
                · simp
            set D : ℝ → ℝ := fun t => (countAt M' yh x ω i t z : ℝ) - countAt M' yh x ω i t o with hD
            set L : ℝ := (l * (if z = y then M.p i else 1 - M.p i) / μe +
                  (if x i = true ∧ yh = z then M.lamStar * 1 / μe else 0)) -
                (l * (if o = y then M.p i else 1 - M.p i) / μe +
                  (if x i = true ∧ yh = o then M.lamStar * 1 / μe else 0)) with hL
            have hDt : Tendsto (fun t => D t / t) atTop (𝓝 L) :=
              ((hCs z).sub (hCs o)).congr fun t => by simp only [hD, sub_div]
            have hLpos : 0 < L := by
              have h1 := hA1 i
              rw [lt_div_iff₀ (by linarith)] at h1
              have key : 0 < L * μe := by
                rw [hL]
                have hμ : μe ≠ 0 := hexp_pos.ne'
                cases hxi : x i <;> cases yh <;> cases y <;>
                  simp [hz, ho, hxi] <;> field_simp <;> nlinarith
              exact (pos_iff_pos_of_mul_pos key).2 hexp_pos
            have hDtop : Tendsto D atTop atTop := by
              refine (Tendsto.pos_mul_atTop hLpos hDt tendsto_id).congr' ?_
              filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
              simp only [id]; field_simp
            have hpost : ∀ (a b : ℕ) (w w' : ℝ), 0 < w → 0 < w' →
                M.p i ^ a * (1 - M.p i) ^ b * w / (M.p i ^ a * (1 - M.p i) ^ b * w +
                  M.p i ^ b * (1 - M.p i) ^ a * w') = 1 / (1 + ρ ^ ((a:ℝ) - b) * (w' / w)) := by
              intro a b w w' hw hw'
              rw [Real.rpow_sub hρ0, Real.rpow_natCast, Real.rpow_natCast, hρ, div_pow, div_pow]
              have : 0 < M.p i := by linarith
              have : 0 < 1 - M.p i := by linarith
              field_simp
            set κ : ℝ := if z = State.S then (1 - M.q) / M.q else M.q / (1 - M.q) with hκdef
            have hκ : 0 < κ := by
              rw [hκdef]; split_ifs
              exacts [div_pos (sub_pos.2 hq1) hq0, div_pos hq0 (sub_pos.2 hq1)]
            have hlim1 : Tendsto (fun t => 1 / (1 + ρ ^ (D t) * κ)) atTop (𝓝 1) := by
              have h1 := (tendsto_rpow_atTop_of_base_lt_one ρ (by linarith) hρ1).comp hDtop
              have h2 := (tendsto_const_nhds (x := (1:ℝ))).div
                (tendsto_const_nhds.add (h1.mul_const κ)) (by norm_num : (1:ℝ) + 0 * κ ≠ 0)
              rw [show (1:ℝ) / (1 + 0 * κ) = 1 by simp] at h2
              exact h2
            have hpi : 0 < M.p i := by linarith
            have hpi' : 0 < 1 - M.p i := by linarith
            have hq1' : 0 < 1 - M.q := by linarith
            cases hzS : z
            · -- z = S: BUS → 1, personal → 0
              have hoR : o = State.R := by rw [ho, hzS]; rfl
              have hfp : ∀ t, personalR M' yh x ω i t = 1 - 1 / (1 + ρ ^ (D t) * κ) := by
                intro t
                simp only [personalR, BUS, hD, hκdef, hzS, hoR, if_true]
                rw [← hpost _ _ _ _ hq0 hq1']
              have := (tendsto_const_nhds (x := (1:ℝ))).sub hlim1
              rw [sub_self] at this
              simp only [truth]
              simpa [hfp] using this
            · have hoS : o = State.S := by rw [ho, hzS]; rfl
              have hfp : ∀ t, personalR M' yh x ω i t = 1 / (1 + ρ ^ (D t) * κ) := by
                intro t
                simp only [personalR, BUS, hD, hκdef, hzS, hoS, reduceCtorEq, if_false]
                rw [← hpost _ _ _ _ hq1' hq0]
                have hA : 0 < M.p i ^ countAt M' yh x ω i t State.S *
                  (1 - M.p i) ^ countAt M' yh x ω i t State.R * M.q := by positivity
                have hB : 0 < M.p i ^ countAt M' yh x ω i t State.R *
                  (1 - M.p i) ^ countAt M' yh x ω i t State.S * (1 - M.q) := by positivity
                have key : ∀ X Y : ℝ, 0 < X → 0 < Y → 1 - X / (X + Y) = Y / (Y + X) := by
                  intro X Y hX hY; rw [add_comm Y X]; field_simp; ring
                exact key _ _ hA hB
              simp only [truth, if_true]
              simpa [hfp] using hlim1

          have CONTR : ∀ e δ : ℕ → Fin n → ℝ, (∀ k, ∀ j ∈ M.B, e k j = 0) →
              (∀ k, ∀ j ∉ M.B, e (k+1) j = δ (k+1) j + ∑ l, M.α j l * e k l) →
              (∀ j ∉ M.B, Tendsto (fun l => δ l j) atTop (𝓝 0)) →
              ∀ j, Tendsto (fun k => e k j) atTop (𝓝 0) := by
            clear * - hαnn hθnn hsum1 hadj hconn hθp hp5
            intro e δ heB hrec hδ
            have hsα : ∀ j ∉ M.B, ∑ l, M.α j l ≤ 1 := fun j hj => by linarith [hsum1 j hj, hθnn j hj]
            have hbound : ∀ k, ∀ j ∉ M.B, |e (k+1) j| ≤ |δ (k+1) j| + ∑ l, M.α j l * |e k l| := by
              intro k j hj
              rw [hrec k j hj]
              refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [abs_mul, abs_of_nonneg (hαnn j hj l)]
            let H : ℕ → ℝ → ℝ → Prop := fun k E η =>
              (∀ j, |e k j| ≤ E) ∧ (∀ l, k < l → ∀ j ∉ M.B, |δ l j| ≤ η)
            have hsumle : ∀ j ∉ M.B, ∀ k (c : ℝ), 0 ≤ c → (∀ l, |e k l| ≤ c) → ∑ l, M.α j l * |e k l| ≤ c := by
              intro j hj k c hc hl
              calc ∑ l, M.α j l * |e k l| ≤ ∑ l, M.α j l * c :=
                    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hl l) (hαnn j hj l)
                _ = (∑ l, M.α j l) * c := by rw [Finset.sum_mul]
                _ ≤ c := mul_le_of_le_one_left hc (hsα j hj)
            have hGen : ∀ k E η, 0 ≤ E → 0 ≤ η → H k E η → ∀ m : ℕ, ∀ j, |e (k+m) j| ≤ m * η + E := by
              intro k E η hE hη hH m
              induction m with
              | zero => intro j; simpa using hH.1 j
              | succ m ih =>
                intro j
                by_cases hj : j ∈ M.B
                · rw [heB _ _ hj]; simp; positivity
                · have h1 := hbound (k+m) j hj
                  have h2 := hH.2 (k + m + 1) (by omega) j hj
                  have h3 := hsumle j hj (k+m) (m * η + E) (by positivity) ih
                  show |e (k + m + 1) j| ≤ _
                  push_cast
                  linarith
            let Q : Fin n → Prop := fun i => ∃ m₀ : ℕ, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
              ∀ k E η, 0 ≤ E → 0 ≤ η → H k E η → ∀ m : ℕ, m₀ ≤ m → |e (k+m) i| ≤ m * η + ρ * E
            have QB : ∀ i ∈ M.B, Q i := by
              intro i hi
              refine ⟨0, 0, le_refl _, zero_lt_one, fun k E η hE hη _ m _ => ?_⟩
              rw [heB _ _ hi]; simp; positivity
            obtain ⟨js, hjs⟩ := hp5
            have Qs : Q js := by
              by_cases hb : js ∈ M.B
              · exact QB js hb
              have hθ : 0 < M.θ js := ((hθp js hb).2 hjs)
              have h1 := hsum1 js hb
              refine ⟨1, 1 - M.θ js, by linarith [hαnn js hb, Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => hαnn js hb l)], by linarith,
                fun k E η hE hη hH m hm => ?_⟩
              obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
              have hb1 := hbound (k+m') js hb
              have h2 := hH.2 (k + m' + 1) (by omega) js hb
              have hg := hGen k E η hE hη hH m'
              have h3 : ∑ l, M.α js l * |e (k + m') l| ≤ (1 - M.θ js) * (m' * η + E) := by
                calc ∑ l, M.α js l * |e (k + m') l| ≤ ∑ l, M.α js l * (m' * η + E) :=
                      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hg l) (hαnn js hb l)
                  _ = (1 - M.θ js) * (m' * η + E) := by rw [← Finset.sum_mul]; congr 1; linarith
              show |e (k + m' + 1) js| ≤ _
              push_cast
              have : (1 - M.θ js) * (m' * η) ≤ m' * η := by
                have : 0 ≤ (m' : ℝ) * η := by positivity
                nlinarith
              nlinarith
            have Qstep : ∀ i j, adj i j → Q j → Q i := by
              intro i j hij hQj
              by_cases hi : i ∈ M.B
              · exact QB i hi
              have hα : 0 < M.α i j := (hadj i hi j).1 hij
              obtain ⟨m₀, ρ, hρ0, hρ1, hb⟩ := hQj
              have hαle : M.α i j ≤ 1 := by
                have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => hαnn i hi l) (Finset.mem_univ j)
                linarith [hsα i hi]
              refine ⟨m₀ + 1, 1 - M.α i j * (1 - ρ), ?_, ?_, fun k E η hE hη hH m hm => ?_⟩
              · nlinarith
              · nlinarith
              obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
              have hb1 := hbound (k+m') i hi
              have h2 := hH.2 (k + m' + 1) (by omega) i hi
              have hg := hGen k E η hE hη hH m'
              have hj := hb k E η hE hη hH m' (by omega)
              have hsingle : M.α i j * (m' * η + E - |e (k + m') j|) ≤
                  ∑ l, M.α i l * (m' * η + E - |e (k + m') l|) :=
                Finset.single_le_sum (f := fun l => M.α i l * (m' * η + E - |e (k + m') l|))
                  (fun l _ => mul_nonneg (hαnn i hi l) (by linarith [hg l])) (Finset.mem_univ j)
              have hsplit : ∑ l, M.α i l * (m' * η + E - |e (k + m') l|) =
                  (∑ l, M.α i l) * (m' * η + E) - ∑ l, M.α i l * |e (k + m') l| := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun l _ => by ring
              have hmul : (∑ l, M.α i l) * (m' * η + E) ≤ m' * η + E :=
                mul_le_of_le_one_left (by positivity) (hsα i hi)
              have hk : M.α i j * ((1 - ρ) * E) ≤ M.α i j * (m' * η + E - |e (k + m') j|) :=
                mul_le_mul_of_nonneg_left (by linarith) hα.le
              show |e (k + m' + 1) i| ≤ _
              push_cast
              nlinarith
            have Qall : ∀ i, Q i := by
              intro i
              by_cases h : i = js
              · rw [h]; exact Qs
              · have htg := hconn i js h
                exact Relation.TransGen.head_induction_on htg (fun hij => Qstep _ _ hij Qs)
                  (fun hac _ hc => Qstep _ _ hac hc)
            choose m₀ ρ hρ0 hρ1 hQ using Qall
            obtain ⟨ρs, hρs0, hρs1, hρs⟩ : ∃ ρs : ℝ, 0 ≤ ρs ∧ ρs < 1 ∧ ∀ i, ρ i ≤ ρs := by
              rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h | h
              · exact ⟨0, le_refl _, zero_lt_one, fun i => absurd (Finset.mem_univ i) (by rw [h]; simp)⟩
              · obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ ρ h
                exact ⟨ρ i0, hρ0 i0, hρ1 i0, fun i => hi0 i (Finset.mem_univ i)⟩
            set N : ℕ := ∑ i, m₀ i + 1 with hNdef
            have hC : ∀ k E η, 0 ≤ E → 0 ≤ η → H k E η → ∀ j, |e (k+N) j| ≤ N * η + ρs * E := by
              intro k E η hE hη hH j
              have hm : m₀ j ≤ N := by
                have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => Nat.zero_le (m₀ l)) (Finset.mem_univ j)
                omega
              have := hQ j k E η hE hη hH N hm
              have : ρ j * E ≤ ρs * E := mul_le_mul_of_nonneg_right (hρs j) hE
              linarith
            have he0 : ∀ j, Tendsto (fun k => e k j) atTop (𝓝 0) := by
              intro j
              rw [Metric.tendsto_atTop]
              intro ε hε
              have hNpos : (0:ℝ) < N := by positivity
              set η := ε * (1 - ρs) / (4 * N) with hηdef
              have hη : 0 < η := by
                have : 0 < 1 - ρs := by linarith
                positivity
              have hev : ∀ᶠ l in atTop, ∀ j, j ∉ M.B → |δ l j| ≤ η := by
                rw [eventually_all]
                intro j
                by_cases hj : j ∉ M.B
                · filter_upwards [Metric.tendsto_nhds.1 (hδ j hj) η hη] with l hl
                  intro _
                  rw [Real.dist_eq, sub_zero] at hl
                  exact hl.le
                · exact Eventually.of_forall fun _ h => absurd h hj
              obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
              set E0 := ∑ j, |e k0 j| with hE0
              have hE0nn : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
              have h1ρ : 0 < 1 - ρs := by linarith
              let F : ℕ → ℝ := fun s => ρs ^ s * E0 + N * η / (1 - ρs)
              have hFnn : ∀ s, 0 ≤ F s := fun s => by
                have : 0 ≤ ρs ^ s := pow_nonneg hρs0 s
                positivity
              have hHδ : ∀ k, k0 ≤ k → ∀ l, k < l → ∀ j ∉ M.B, |δ l j| ≤ η :=
                fun k hk l hl j hj => hk0 l (by omega) j hj
              have hiter : ∀ s, ∀ j, |e (k0 + s * N) j| ≤ F s := by
                intro s
                induction s with
                | zero =>
                  intro j
                  simp only [zero_mul, add_zero, F, pow_zero, one_mul]
                  have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => abs_nonneg (e k0 l)) (Finset.mem_univ j)
                  have : 0 ≤ (N:ℝ) * η / (1 - ρs) := by positivity
                  linarith
                | succ s ih =>
                  intro j
                  have hk : k0 + (s + 1) * N = (k0 + s * N) + N := by ring
                  rw [hk]
                  have := hC (k0 + s * N) (F s) η (hFnn s) hη.le ⟨ih, hHδ _ (by omega)⟩ j
                  refine this.trans (le_of_eq ?_)
                  simp only [F]
                  field_simp
                  ring
              obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (E0 + 1)) by positivity) hρs1
              refine ⟨k0 + t0 * N, fun k hk => ?_⟩
              rw [Real.dist_eq, sub_zero]
              obtain ⟨s, hsdef⟩ : ∃ s, s = (k - k0) / N := ⟨_, rfl⟩
              obtain ⟨r, hrdef⟩ : ∃ r, r = (k - k0) % N := ⟨_, rfl⟩
              have hkdec : k = (k0 + s * N) + r := by
                have := Nat.div_add_mod' (k - k0) N
                rw [← hsdef, ← hrdef] at this
                omega
              have hNp : 0 < N := by omega
              have hs : t0 ≤ s := by
                rw [hsdef, Nat.le_div_iff_mul_le hNp]
                omega
              have hrN : r < N := hrdef ▸ Nat.mod_lt _ hNp
              have h1 := hGen (k0 + s * N) (F s) η (hFnn s) hη.le ⟨hiter s, hHδ _ (by omega)⟩ r j
              rw [← hkdec] at h1
              have hpow : ρs ^ s ≤ ρs ^ t0 := pow_le_pow_of_le_one hρs0 hρs1.le hs
              have hA1 : ρs ^ s * E0 < ε / 2 := by
                have : ρs ^ t0 * (E0 + 1) < ε / 2 := by
                  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * (E0 + 1))] at ht0
                  linarith
                have : ρs ^ s * E0 ≤ ρs ^ t0 * (E0 + 1) := by
                  have : 0 ≤ ρs ^ s := pow_nonneg hρs0 s
                  nlinarith
                linarith
              have hA2 : (N:ℝ) * η / (1 - ρs) = ε / 4 := by
                rw [hηdef]; field_simp
              have hA3 : (r:ℝ) * η ≤ ε / 4 := by
                have : (r:ℝ) ≤ N := by exact_mod_cast hrN.le
                have : (r:ℝ) * η ≤ N * η := mul_le_mul_of_nonneg_right this hη.le
                have : (N:ℝ) * η = ε * (1 - ρs) / 4 := by rw [hηdef]; field_simp
                nlinarith
              simp only [F] at h1
              linarith
            exact he0
          have FIX : ∀ r : Fin n → ℝ, ∃ v : Fin n → ℝ, ∀ i,
              v i = if i ∈ M.B then r i else r i + ∑ j, M.α i j * v j := by
            intro r
            let Wd : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i ∈ M.B then 0 else M.α i j
            have hWd : ∀ (w : Fin n → ℝ) i, (Wd.mulVec w) i = if i ∈ M.B then 0 else ∑ j, M.α i j * w j := by
              intro w i
              simp only [Matrix.mulVec, dotProduct, Wd, Matrix.of_apply]
              split_ifs <;> simp
            have hker : ∀ w : Fin n → ℝ, (1 - Wd).mulVec w = 0 → w = 0 := by
              intro w hw
              have hw' : ∀ i, w i = (Wd.mulVec w) i := by
                intro i
                have := congrFun hw i
                rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
                exact this
              funext i
              have h := CONTR (fun _ => w) (fun _ _ => 0) (fun k j hj => by
                  rw [hw' j, hWd, if_pos hj]) (fun k j hj => by
                  simp only [zero_add]; rw [hw' j, hWd, if_neg hj]) (fun _ _ => tendsto_const_nhds) i
              exact tendsto_nhds_unique tendsto_const_nhds h
            have hinj : Function.Injective (1 - Wd).mulVec := fun a b h =>
              sub_eq_zero.1 (hker _ (by rw [Matrix.mulVec_sub, h, sub_self]))
            have hsurj := Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
            obtain ⟨v, hv⟩ := hsurj r
            refine ⟨v, fun i => ?_⟩
            have := congrFun hv i
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hWd] at this
            by_cases hi : i ∈ M.B
            · rw [if_pos hi] at this ⊢; linarith
            · rw [if_neg hi] at this ⊢; linarith
          have FIX' : ∀ y yh x, ∃ v : Fin n → ℝ, ∀ i, v i = if i ∈ M.B then truth y State.R
              else M.θ i * uLim y yh x i + ∑ j, M.α i j * v j := by
            intro y yh x
            obtain ⟨v, hv⟩ := FIX (fun i => if i ∈ M.B then truth y State.R else M.θ i * uLim y yh x i)
            refine ⟨v, fun i => ?_⟩
            rw [hv i]
            by_cases hi : i ∈ M.B
            · rw [if_pos hi, if_pos hi, if_pos hi]
            · rw [if_neg hi, if_neg hi, if_neg hi]
          choose vF hvF using FIX'
          have gB : ∀ y yh x k, ∀ j ∈ M.B, gLim y yh x k j = truth y State.R := by
            intro y yh x k j hj
            cases k
            · show (if j ∈ M.B then truth y State.R else priorOf M.q State.R) = _
              rw [if_pos hj]
            · show (if j ∈ M.B then truth y State.R else _) = _
              rw [if_pos hj]
          have gS : ∀ y yh x k, ∀ j ∉ M.B, gLim y yh x (k+1) j =
              M.θ j * uLim y yh x j + ∑ l, M.α j l * gLim y yh x k l := by
            intro y yh x k j hj
            show (if j ∈ M.B then truth y State.R else _) = _
            rw [if_neg hj]
          have GCONV : ∀ y yh x i, Tendsto (fun k => gLim y yh x k i) atTop (𝓝 (vF y yh x i)) := by
            intro y yh x i
            have h := CONTR (fun k j => gLim y yh x k j - vF y yh x j) (fun _ _ => 0) ?_ ?_
              (fun _ _ => tendsto_const_nhds) i
            · have := h.add_const (vF y yh x i)
              simp only [sub_add_cancel, zero_add] at this
              exact this
            · intro k j hj
              rw [hvF y yh x j, if_pos hj, gB y yh x k j hj, sub_self]
            · intro k j hj
              rw [hvF y yh x j, if_neg hj, gS y yh x k j hj, zero_add, add_sub_add_left_eq_sub,
                ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun l _ => by ring
          have VEQ : ∀ y yh x i, vLim y yh x i = vF y yh x i := fun y yh x i =>
            (GCONV y yh x i).limUnder_eq
          have UMONO : ∀ yh x i, uLim State.S yh (fun _ => false) i ≤ uLim State.S yh x i ∧
              uLim State.R yh x i ≤ uLim State.R yh (fun _ => false) i := by
            intro yh x i
            by_cases hp : M.p i = 1 / 2
            · simp only [uLim, if_pos hp]; exact ⟨le_rfl, le_rfl⟩
            · simp only [uLim, if_neg hp]
              cases x i <;> cases yh <;> simp [truth]
          have GMONO : ∀ yh x k i, gLim State.S yh (fun _ => false) k i ≤ gLim State.S yh x k i ∧
              gLim State.R yh x k i ≤ gLim State.R yh (fun _ => false) k i := by
            intro yh x k
            induction k with
            | zero => intro i; exact ⟨le_rfl, le_rfl⟩
            | succ k ih =>
              intro i
              by_cases hi : i ∈ M.B
              · have e1 := gB State.S yh (fun _ => false) (k+1) i hi
                have e2 := gB State.S yh x (k+1) i hi
                have e3 := gB State.R yh x (k+1) i hi
                have e4 := gB State.R yh (fun _ => false) (k+1) i hi
                constructor
                · rw [e1, e2]
                · rw [e3, e4]
              · have e1 := gS State.S yh (fun _ => false) k i hi
                have e2 := gS State.S yh x k i hi
                have e3 := gS State.R yh x k i hi
                have e4 := gS State.R yh (fun _ => false) k i hi
                have hu := UMONO yh x i
                constructor
                · rw [e1, e2]
                  exact add_le_add (mul_le_mul_of_nonneg_left hu.1 (hθnn i hi))
                    (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ih l).1 (hαnn i hi l))
                · rw [e3, e4]
                  exact add_le_add (mul_le_mul_of_nonneg_left hu.2 (hθnn i hi))
                    (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ih l).2 (hαnn i hi l))
          have MONO : ∀ yh x i, i ∉ M.B → ind State.S yh (fun _ => false) i ≤ ind State.S yh x i ∧
              ind State.R yh x i ≤ ind State.R yh (fun _ => false) i := by
            intro yh x i _
            have h1 : vF State.S yh (fun _ => false) i ≤ vF State.S yh x i :=
              le_of_tendsto_of_tendsto' (GCONV _ _ _ i) (GCONV _ _ _ i) fun k => (GMONO yh x k i).1
            have h2 : vF State.R yh x i ≤ vF State.R yh (fun _ => false) i :=
              le_of_tendsto_of_tendsto' (GCONV _ _ _ i) (GCONV _ _ _ i) fun k => (GMONO yh x k i).2
            simp only [ind, VEQ]
            constructor
            · split_ifs with ha hb hb <;> first | exact le_rfl | exact absurd (lt_of_lt_of_le ha h1) hb | norm_num
            · split_ifs with ha hb hb <;> first | exact le_rfl | exact absurd (lt_of_lt_of_le ha h2) hb | norm_num
          have DET : ∀ y yh x (ω : Sample n), (∀ i, i ∉ M.B → 0 < M.θ i →
              Tendsto (fun T : ℝ => personalR M' yh x ω i T) atTop (𝓝 (uLim y yh x i))) →
              ∀ i, i ∉ M.B → Tendsto (fun T => beliefR M' y yh x ω T i) atTop (𝓝 (vF y yh x i)) := by
            intro y yh x ω hP i hi
            have hδ : ∀ j ∉ M.B, Tendsto (fun k : ℕ =>
                M.θ j * (personalR M' yh x ω j (k:ℝ) - uLim y yh x j)) atTop (𝓝 0) := by
              intro j hj
              rcases (hθnn j hj).eq_or_lt with h0 | hpos
              · simp only [← h0, zero_mul]; exact tendsto_const_nhds
              · have := (((hP j hj hpos).comp tendsto_natCast_atTop_atTop).sub_const
                  (uLim y yh x j)).const_mul (M.θ j)
                rw [sub_self, mul_zero] at this
                exact this
            have he := CONTR (fun k j => gridBeliefR M' y yh x ω k j - gLim y yh x k j)
              (fun k j => M.θ j * (personalR M' yh x ω j (k:ℝ) - uLim y yh x j)) ?_ ?_ hδ
            · have hgl : ∀ j, Tendsto (fun k => gridBeliefR M' y yh x ω k j) atTop (𝓝 (vF y yh x j)) := by
                intro j
                have := (he j).add (GCONV y yh x j)
                simp only [zero_add, sub_add_cancel] at this
                exact this
              have hidx : Tendsto (fun T : ℝ => ⌈T⌉₊ - 1) atTop atTop :=
                (tendsto_sub_atTop_nat 1).comp tendsto_nat_ceil_atTop
              have hθP : Tendsto (fun T : ℝ => M.θ i * personalR M' yh x ω i T) atTop
                  (𝓝 (M.θ i * uLim y yh x i)) := by
                rcases (hθnn i hi).eq_or_lt with h0 | hpos
                · simp only [← h0, zero_mul]; exact tendsto_const_nhds
                · exact (hP i hi hpos).const_mul _
              have hsl : Tendsto (fun T : ℝ => ∑ j, M.α i j * gridBeliefR M' y yh x ω (⌈T⌉₊ - 1) j) atTop
                  (𝓝 (∑ j, M.α i j * vF y yh x j)) :=
                tendsto_finsetSum _ fun j _ => ((hgl j).comp hidx).const_mul _
              have hlim := hθP.add hsl
              rw [hvF y yh x i, if_neg hi]
              refine hlim.congr' ?_
              filter_upwards [eventually_gt_atTop 0] with T hT
              simp only [beliefR, if_neg (show i ∉ M'.B from hi), if_neg (not_le.2 hT)]
              rfl
            · intro k j hj
              have h1 : gridBeliefR M' y yh x ω k j = truth y State.R := by
                cases k <;> simp only [gridBeliefR, if_pos (show j ∈ M'.B from hj)]
              rw [h1, gB y yh x k j hj, sub_self]
            · intro k j hj
              have e2 : gridBeliefR M' y yh x ω (k+1) j = M.θ j * personalR M' yh x ω j ((k+1 : ℕ) : ℝ) +
                  ∑ l, M.α j l * gridBeliefR M' y yh x ω k l := by
                simp only [gridBeliefR, if_neg (show j ∉ M'.B from hj)]
                rfl
              rw [e2, gS y yh x k j hj, mul_sub]
              have hs : ∑ l, M.α j l * (gridBeliefR M' y yh x ω k l - gLim y yh x k l) =
                  ∑ l, M.α j l * gridBeliefR M' y yh x ω k l - ∑ l, M.α j l * gLim y yh x k l := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
              rw [hs]; ring
          have MEAS : ∀ y yh x i T, Measurable (fun ω => beliefR M' y yh x ω T i) := by
            have MEASg : ∀ N : Model n, ∀ y yh x T i, Measurable (fun ω => beliefR N y yh x ω T i) := by
              intro N
              have hnc : ∀ (A : ℕ → Set (Sample n)), (∀ k, MeasurableSet (A k)) →
                  Measurable (fun ω => {k : ℕ | ω ∈ A k}.ncard) := by
                intro A hA
                classical
                have hF : ∀ F : Finset ℕ, MeasurableSet {ω | {k : ℕ | ω ∈ A k} = ↑F} := by
                  intro F
                  have : {ω | {k : ℕ | ω ∈ A k} = ↑F} = ⋂ k, (if k ∈ F then A k else (A k)ᶜ) := by
                    ext ω
                    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.ext_iff, Finset.mem_coe]
                    refine forall_congr' fun k => ?_
                    split_ifs with h <;> simp [h]
                  rw [this]
                  exact MeasurableSet.iInter fun k => by split_ifs; exacts [hA k, (hA k).compl]
                refine measurable_to_countable' fun m => ?_
                have : (fun ω => {k : ℕ | ω ∈ A k}.ncard) ⁻¹' {m} =
                    (⋃ F : Finset ℕ, {ω | {k : ℕ | ω ∈ A k} = ↑F ∧ F.card = m}) ∪
                    ((⋃ F : Finset ℕ, {ω | {k : ℕ | ω ∈ A k} = ↑F})ᶜ ∩ {_ω | m = 0}) := by
                  ext ω
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
                    Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists]
                  constructor
                  · intro h
                    by_cases hfin : {k : ℕ | ω ∈ A k}.Finite
                    · left; exact ⟨hfin.toFinset, by simp, by rw [← h, Set.ncard_eq_toFinset_card _ hfin]⟩
                    · right
                      refine ⟨fun F hF => hfin (hF ▸ F.finite_toSet), ?_⟩
                      rw [← h]; exact Set.Infinite.ncard hfin
                  · rintro (⟨F, hF, hc⟩ | ⟨h1, h2⟩)
                    · rw [hF, Set.ncard_coe_finset, hc]
                    · have hinf : {k : ℕ | ω ∈ A k}.Infinite := fun hfin =>
                        h1 hfin.toFinset (by simp)
                      rw [hinf.ncard, h2]
                rw [this]
                refine MeasurableSet.union (MeasurableSet.iUnion fun F => ?_) ?_
                · by_cases h : F.card = m
                  · simpa [h] using hF F
                  · simp [h]
                · refine MeasurableSet.inter ?_ ?_
                  · exact (MeasurableSet.iUnion hF).compl
                  · by_cases h : m = 0 <;> simp [h]
              intro y yhat x T i
              have hcA : ∀ j t s, Measurable (fun ω : Sample n => countAt N yhat x ω j t s) := by
                intro j t s
                have h1 : Measurable (fun ω : Sample n =>
                    {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.1 N.lam k ≤ t ∧ ω.1 (j, k) = s}}.ncard) := by
                  refine hnc _ fun k => MeasurableSet.inter ?_ ?_
                  · exact measurableSet_le (f := fun ω : Sample n => arrivalTime ω.2.1 N.lam k)
                      (g := fun _ => t) (by unfold arrivalTime; fun_prop) measurable_const
                  · exact (show Measurable fun ω : Sample n => ω.1 (j, k) by fun_prop) (measurableSet_singleton s)
                have h2 : Measurable (fun ω : Sample n =>
                    {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.2 N.lamStar k ≤ t}}.ncard) := by
                  refine hnc _ fun k => ?_
                  exact measurableSet_le (f := fun ω : Sample n => arrivalTime ω.2.2 N.lamStar k)
                      (g := fun _ => t) (by unfold arrivalTime; fun_prop) measurable_const
                by_cases hc : x j = true ∧ yhat = s
                · have : (fun ω => countAt N yhat x ω j t s) = fun ω =>
                      {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.1 N.lam k ≤ t ∧ ω.1 (j, k) = s}}.ncard +
                      {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.2 N.lamStar k ≤ t}}.ncard := by
                    funext ω; simp only [countAt, if_pos hc]; rfl
                  rw [this]
                  exact (measurable_of_countable (fun z : ℕ × ℕ => z.1 + z.2)).comp (h1.prodMk h2)
                · have : (fun ω => countAt N yhat x ω j t s) = fun ω =>
                      {k : ℕ | ω ∈ {ω : Sample n | arrivalTime ω.2.1 N.lam k ≤ t ∧ ω.1 (j, k) = s}}.ncard := by
                    funext ω; simp only [countAt, if_neg hc, add_zero]; rfl
                  rw [this]; exact h1
              have hpers : ∀ j t, Measurable fun ω : Sample n => personalR N yhat x ω j t := by
                intro j t
                unfold personalR
                exact measurable_const.sub ((measurable_of_countable
                  (fun z : ℕ × ℕ => BUS (N.p j) N.q z.1 z.2)).comp ((hcA j t _).prodMk (hcA j t _)))
              have hg : ∀ k j, Measurable fun ω : Sample n => gridBeliefR N y yhat x ω k j := by
                intro k
                induction k with
                | zero => intro j; simp only [gridBeliefR]; exact measurable_const
                | succ k ih =>
                  intro j
                  by_cases hj : j ∈ N.B
                  · simp only [gridBeliefR, hj, if_true]; exact measurable_const
                  · simp only [gridBeliefR, hj, if_false]
                    exact ((hpers j _).const_mul _).add (Finset.measurable_sum _ fun l _ => (ih l).const_mul _)
              unfold beliefR
              by_cases hi : i ∈ N.B
              · simp only [hi, if_true]; exact measurable_const
              by_cases hT : T ≤ 0
              · simp only [hi, hT, if_true, if_false]; exact measurable_const
              simp only [hi, hT, if_false]
              exact ((hpers i T).const_mul _).add (Finset.measurable_sum _ fun l _ => (hg _ l).const_mul _)
            exact fun y yh x i T => MEASg M' y yh x T i
          have CONV : ∀ y yh x i, i ∉ M.B →
              Tendsto (fun T => sampleMeasure M' y (bad y yh x i T)) atTop (𝓝 0) := by
            intro y yh x i hi
            have hae : ∀ᵐ ω ∂(sampleMeasure M' y),
                Tendsto (fun T => beliefR M' y yh x ω T i) atTop (𝓝 (vF y yh x i)) := by
              filter_upwards [AS y yh x] with ω hω
              refine DET y yh x ω (fun j hj hθj => ?_) i hi
              have hpj : M.p j ≠ 1 / 2 := ((hθp j hj).1 hθj).ne'
              simp only [uLim, if_neg hpj]
              exact hω j hj hθj
            have hv := hsep y yh x i
            rw [VEQ] at hv
            have hmb : ∀ T, MeasurableSet (bad y yh x i T) := by
              intro T
              have hm := MEAS y yh x i T
              rcases lt_or_gt_of_ne (hsep y yh x i) with hv | hv
              · have : bad y yh x i T = {ω | thr ≤ beliefR M' y yh x ω T i} := by
                  ext ω; simp [bad, hv, not_lt.2 hv.le]
                rw [this]; exact measurableSet_le measurable_const hm
              · have : bad y yh x i T = {ω | beliefR M' y yh x ω T i ≤ thr} := by
                  ext ω; simp [bad, hv, not_lt.2 hv.le]
                rw [this]; exact measurableSet_le hm measurable_const
            have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := sampleMeasure M' y) atTop (A := (∅ : Set (Sample n)))
              MeasurableSet.empty hmb ?_
            · rw [measure_empty] at this
              exact this
            filter_upwards [hae] with ω hω
            rcases lt_or_gt_of_ne hv with h | h
            · filter_upwards [hω.eventually (gt_mem_nhds h)] with T hT
              simp only [Set.mem_empty_iff_false, iff_false]
              intro hb
              apply hb
              rw [VEQ]
              exact ⟨fun h' => absurd h' (not_lt.2 h.le), fun _ => hT⟩
            · filter_upwards [hω.eventually (lt_mem_nhds h)] with T hT
              simp only [Set.mem_empty_iff_false, iff_false]
              intro hb
              apply hb
              rw [VEQ]
              exact ⟨fun _ => hT, fun h' => absurd h' (not_lt.2 h.le)⟩
          let Lpay : State → State × (Fin n → Bool) → ℝ := fun y a =>
            (M.B.card : ℝ) * (if y = State.R then 1 else 0) +
              ∑ i ∈ Finset.univ.filter (· ∉ M.B), ind y a.1 a.2 i -
              e * ((Finset.univ.filter fun i => a.2 i = true).card : ℝ)
          let mvec : State → State × (Fin n → Bool) → Fin n → ℝ := fun y a i =>
            if i ∈ M.B then 0 else if y = State.R then max 0 (ind y a.1 (fun _ => false) i - ind y a.1 a.2 i)
              else max 0 (ind y a.1 a.2 i - ind y a.1 (fun _ => false) i)
          let mc : State → State × (Fin n → Bool) → ℕ := fun y a =>
            (Finset.univ.filter fun i => mvec y a i = 1).card
          have hind01 : ∀ y yh x i, ind y yh x i = 0 ∨ ind y yh x i = 1 := fun y yh x i => by
            simp only [ind]; split_ifs <;> simp
          have hmvec01 : ∀ (y : State) (a : State × (Fin n → Bool)) (i : Fin n), mvec y a i = 0 ∨ mvec y a i = 1 := fun y a i => by
            simp only [mvec]
            rcases hind01 y a.1 a.2 i with h | h <;> rcases hind01 y a.1 (fun _ => false) i with h' | h' <;>
              simp only [h, h'] <;> split_ifs <;> norm_num
          have hN : ∀ (y : State) (a : State × (Fin n → Bool)), ∃ m : ℕ, ∑ i ∈ Finset.univ.filter (· ∉ M.B), ind y a.1 a.2 i = (m : ℝ) :=
            fun y a => ⟨_, by simp only [ind]; rw [Finset.sum_boole]⟩
          have hmcsum : ∀ (y : State) (a : State × (Fin n → Bool)), (mc y a : ℝ) = if y = State.R then
              (∑ i ∈ Finset.univ.filter (· ∉ M.B), ind y a.1 (fun _ => false) i) -
                ∑ i ∈ Finset.univ.filter (· ∉ M.B), ind y a.1 a.2 i
              else (∑ i ∈ Finset.univ.filter (· ∉ M.B), ind y a.1 a.2 i) -
                ∑ i ∈ Finset.univ.filter (· ∉ M.B), ind y a.1 (fun _ => false) i := by
            intro y a
            have h1 : (mc y a : ℝ) = ∑ i, mvec y a i := by
              simp only [mc]
              rw [← Finset.sum_boole]
              refine Finset.sum_congr rfl fun i _ => ?_
              rcases hmvec01 y a i with h | h <;> simp [h]
            rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_filter]
            have h2 : ∀ i, mvec y a i = if i ∉ M.B then (if y = State.R then
                ind y a.1 (fun _ => false) i - ind y a.1 a.2 i
                else ind y a.1 a.2 i - ind y a.1 (fun _ => false) i) else 0 := by
              intro i
              simp only [mvec]
              by_cases hi : i ∈ M.B
              · simp [hi]
              · have hm := MONO a.1 a.2 i hi
                cases y
                · simp only [hi, if_false, not_false_eq_true, if_true, reduceCtorEq]
                  exact max_eq_right (by linarith [hm.1])
                · simp only [hi, if_false, not_false_eq_true, if_true]
                  exact max_eq_right (by linarith [hm.2])
            rw [Finset.sum_congr rfl fun i _ => h2 i]
            cases y <;> simp [Finset.sum_filter]
            all_goals rw [← Finset.sum_sub_distrib]
            all_goals exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          have TIE : ∀ (y : State) (a a' : State × (Fin n → Bool)), Lpay y a = Lpay y a' → mc y a = mc y a' := by
            intro y a a' h
            obtain ⟨m, hm⟩ := hN y a
            obtain ⟨m', hm'⟩ := hN y a'
            have hk : (Finset.univ.filter fun i => a.2 i = true).card =
                (Finset.univ.filter fun i => a'.2 i = true).card := by
              by_contra hne
              have hne' : ((Finset.univ.filter fun i => a.2 i = true).card : ℝ) -
                  ((Finset.univ.filter fun i => a'.2 i = true).card : ℝ) ≠ 0 := by
                rw [sub_ne_zero]; exact_mod_cast hne
              apply heE
              refine ⟨((m : ℚ) - m') / (((Finset.univ.filter fun i => a.2 i = true).card : ℚ) -
                  ((Finset.univ.filter fun i => a'.2 i = true).card : ℚ)), ?_⟩
              push_cast
              rw [div_eq_iff hne']
              simp only [Lpay] at h
              rw [hm, hm'] at h
              linarith
            have hmm : (m : ℝ) = m' := by
              simp only [Lpay] at h
              rw [hm, hm', hk] at h
              linarith
            apply Nat.cast_injective (R := ℝ)
            rw [hmcsum, hmcsum, hm, hm', hmm]
            rfl
          have GAP : ∃ g > 0, ∀ (y : State) (a a' : State × (Fin n → Bool)), Lpay y a < Lpay y a' → Lpay y a + g ≤ Lpay y a' := by
            have : ∀ᶠ g in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < g ∧
                ∀ t : State × (State × (Fin n → Bool)) × (State × (Fin n → Bool)),
                  Lpay t.1 t.2.1 < Lpay t.1 t.2.2 → Lpay t.1 t.2.1 + g ≤ Lpay t.1 t.2.2 := by
              refine (show ∀ᶠ g in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < g from self_mem_nhdsWithin).and (Filter.eventually_all.2 fun t => ?_)
              by_cases h : Lpay t.1 t.2.1 < Lpay t.1 t.2.2
              · have h' : ∀ᶠ g in nhdsWithin (0:ℝ) (Set.Ioi 0), g ≤ Lpay t.1 t.2.2 - Lpay t.1 t.2.1 :=
                  nhdsWithin_le_nhds (Iic_mem_nhds (sub_pos.2 h))
                exact h'.mono fun g hg _ => by linarith
              · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
            obtain ⟨g, hg, hg'⟩ := this.exists
            exact ⟨g, hg, fun y a a' h => hg' (y, a, a') h⟩
          obtain ⟨g, hg, hgap⟩ := GAP
          set η : ℝ := min (g / (4 * ((n : ℝ) + 1))) (κ / (4 * ((n : ℝ) + 1))) with hη
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hηpos : 0 < η := lt_min (by positivity) (by positivity)
          have hηg : (n : ℝ) * η < g / 2 := by
            have : η ≤ g / (4 * ((n : ℝ) + 1)) := min_le_left _ _
            have h2 : (n : ℝ) * η ≤ (n : ℝ) * (g / (4 * ((n : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
            have h3 : (n : ℝ) * (g / (4 * ((n : ℝ) + 1))) < g / 2 := by
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            linarith
          have hηκ : 2 * ((n : ℝ) * η) ≤ κ / 2 := by
            have : η ≤ κ / (4 * ((n : ℝ) + 1)) := min_le_right _ _
            have h2 : (n : ℝ) * η ≤ (n : ℝ) * (κ / (4 * ((n : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
            have h3 : (n : ℝ) * (κ / (4 * ((n : ℝ) + 1))) ≤ κ / 4 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            linarith
          have hEv : ∀ᶠ T in Filter.atTop, ∀ t : State × State × (Fin n → Bool) × Fin n,
              t.2.2.2 ∉ M.B → sampleMeasure M' t.1 (bad t.1 t.2.1 t.2.2.1 t.2.2.2 T) ≤ ENNReal.ofReal η := by
            refine Filter.eventually_all.2 fun t => ?_
            by_cases hi : t.2.2.2 ∈ M.B
            · exact Filter.Eventually.of_forall fun _ h => absurd hi h
            · exact ((CONV _ _ _ _ hi).eventually (Iic_mem_nhds (by simpa using hηpos))).mono
                fun T h _ => h
          obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 hEv
          refine ⟨T0, fun T hT σP₁ σD₁ σP₂ σD₂ h1 h2 y => ?_⟩
          have hTb := hT0 T hT.le
          have hbm : ∀ y yh x i, MeasurableSet (bad y yh x i T) := by
            intro y yh x i
            have hm := MEAS y yh x i T
            rcases lt_or_gt_of_ne (hsep y yh x i) with hv | hv
            · have : bad y yh x i T = {ω | thr ≤ beliefR M' y yh x ω T i} := by
                ext ω; simp [bad, hv, not_lt.2 hv.le]
              rw [this]; exact measurableSet_le measurable_const hm
            · have : bad y yh x i T = {ω | beliefR M' y yh x ω T i ≤ thr} := by
                ext ω; simp [bad, hv, not_lt.2 hv.le]
              rw [this]; exact measurableSet_le hm measurable_const
          have PERI : ∀ σD, IsDeGrootBestResponse M' σD → ∀ y yh x i, i ∉ M.B →
              Integrable (fun ω => σD i (beliefR M' y yh x ω T i)) (sampleMeasure M' y) ∧
              |∫ ω, σD i (beliefR M' y yh x ω T i) ∂(sampleMeasure M' y) - ind y yh x i| ≤ η := by
            intro σD hσ y yh x i hi
            have hbr := hσ i hi
            have hfeq : (fun ω => σD i (beliefR M' y yh x ω T i)) = fun ω =>
                (fun π => if thr < π then (1:ℝ) else if π < thr then 0 else σD i thr)
                  (beliefR M' y yh x ω T i) := by
              funext ω
              by_cases h1 : thr < beliefR M' y yh x ω T i
              · simp only [if_pos h1]; exact (hbr _).2.1 h1
              · by_cases h2 : beliefR M' y yh x ω T i < thr
                · simp only [if_neg h1, if_pos h2]; exact (hbr _).2.2 h2
                · have : beliefR M' y yh x ω T i = thr := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
                  simp only [if_neg h1, if_neg h2]; rw [this]
            have hgm : Measurable (fun π : ℝ => if thr < π then (1:ℝ) else if π < thr then 0 else σD i thr) :=
              Measurable.ite measurableSet_Ioi measurable_const
                (Measurable.ite measurableSet_Iio measurable_const measurable_const)
            have hfm : Measurable (fun ω => σD i (beliefR M' y yh x ω T i)) := by
              rw [hfeq]; exact hgm.comp (MEAS y yh x i T)
            have hb01 : ∀ ω, 0 ≤ σD i (beliefR M' y yh x ω T i) ∧ σD i (beliefR M' y yh x ω T i) ≤ 1 :=
              fun ω => (hbr _).1
            have hint : Integrable (fun ω => σD i (beliefR M' y yh x ω T i)) (sampleMeasure M' y) :=
              Integrable.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hb01 ω])
            refine ⟨hint, ?_⟩
            have hpt : ∀ ω, |σD i (beliefR M' y yh x ω T i) - ind y yh x i| ≤
                (bad y yh x i T).indicator 1 ω := by
              intro ω
              by_cases hω : ω ∈ bad y yh x i T
              · rw [Set.indicator_of_mem hω, Pi.one_apply, abs_le]
                have := hb01 ω
                simp only [ind]; split_ifs <;> constructor <;> linarith
              · rw [Set.indicator_of_notMem hω]
                simp only [bad, Set.mem_setOf_eq, not_not] at hω
                rcases lt_or_gt_of_ne (hsep y yh x i) with hv | hv
                · have h0 := (hbr _).2.2 (hω.2 hv)
                  simp only [ind, if_neg (not_lt.2 hv.le), h0]; simp
                · have h0 := (hbr _).2.1 (hω.1 hv)
                  simp only [ind, if_pos hv, h0]; simp
            calc |∫ ω, σD i (beliefR M' y yh x ω T i) ∂(sampleMeasure M' y) - ind y yh x i|
                = |∫ ω, (σD i (beliefR M' y yh x ω T i) - ind y yh x i) ∂(sampleMeasure M' y)| := by
                  rw [integral_sub hint (integrable_const _), integral_const]; simp
              _ ≤ ∫ ω, |σD i (beliefR M' y yh x ω T i) - ind y yh x i| ∂(sampleMeasure M' y) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ ω, (bad y yh x i T).indicator 1 ω ∂(sampleMeasure M' y) :=
                  integral_mono (hint.sub (integrable_const _)).abs
                    ((integrable_const (1:ℝ)).indicator (hbm y yh x i)) hpt
              _ = (sampleMeasure M' y).real (bad y yh x i T) := integral_indicator_one (hbm y yh x i)
              _ ≤ η := by
                  rw [measureReal_def]
                  exact ENNReal.toReal_le_of_le_ofReal hηpos.le (hTb (y, yh, x, i) hi)
          have PAY : ∀ σD, IsDeGrootBestResponse M' σD → ∀ y a,
              |principalPayoff M' T σD y a.1 a.2 - Lpay y a| ≤ (n : ℝ) * η := by
            intro σD hσ y' a
            have : principalPayoff M' T σD y' a.1 a.2 - Lpay y' a =
                ∑ i ∈ Finset.univ.filter (· ∉ M.B),
                  (∫ ω, σD i (beliefR M' y' a.1 a.2 ω T i) ∂(sampleMeasure M' y') - ind y' a.1 a.2 i) := by
              rw [Finset.sum_sub_distrib]; simp only [principalPayoff, Lpay]; ring
            rw [this]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine (Finset.sum_le_sum fun i hi =>
              (PERI σD hσ y' a.1 a.2 i (Finset.mem_filter.1 hi).2).2).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) hηpos.le
          have SDM : ∀ σD, IsDeGrootBestResponse M' σD → ∀ yh x i, i ∉ M.B →
              Measurable (fun ω => σD i (beliefR M' y yh x ω T i)) := by
            intro σD hσ yh x i hi
            have hbr := hσ i hi
            have hfeq : (fun ω => σD i (beliefR M' y yh x ω T i)) = fun ω =>
                (fun π => if thr < π then (1:ℝ) else if π < thr then 0 else σD i thr)
                  (beliefR M' y yh x ω T i) := by
              funext ω
              by_cases h1 : thr < beliefR M' y yh x ω T i
              · simp only [if_pos h1]; exact (hbr _).2.1 h1
              · by_cases h2 : beliefR M' y yh x ω T i < thr
                · simp only [if_neg h1, if_pos h2]; exact (hbr _).2.2 h2
                · have : beliefR M' y yh x ω T i = thr := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
                  simp only [if_neg h1, if_neg h2]; rw [this]
            rw [hfeq]
            exact (Measurable.ite measurableSet_Ioi measurable_const
                (Measurable.ite measurableSet_Iio measurable_const measurable_const)).comp (MEAS y yh x i T)
          have hcl0 : ∀ (r : Fin n → ℝ) j, (∀ i, 0 ≤ r i ∧ r i ≤ 1) → 0 ≤ countLaw r j := by
            intro r j hr; unfold countLaw
            exact Finset.sum_nonneg fun A _ => mul_nonneg (Finset.prod_nonneg fun i _ => (hr i).1)
              (Finset.prod_nonneg fun i _ => by linarith [(hr i).2])
          have hcl1 : ∀ (r : Fin n → ℝ) j, (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
              countLaw r j ≤ ((Finset.univ : Finset (Finset (Fin n))).card : ℝ) := by
            intro r j hr; unfold countLaw
            calc _ ≤ ∑ A ∈ Finset.univ.filter fun A : Finset (Fin n) => A.card = j, (1:ℝ) :=
                  Finset.sum_le_sum fun A _ => mul_le_one₀
                    (Finset.prod_le_one (fun i _ => (hr i).1) fun i _ => (hr i).2)
                    (Finset.prod_nonneg fun i _ => by linarith [(hr i).2])
                    (Finset.prod_le_one (fun i _ => by linarith [(hr i).2]) fun i _ => by linarith [(hr i).1])
              _ ≤ ∑ A : Finset (Fin n), (1:ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by norm_num
              _ = _ := by simp
          have hcl2 : ∀ r : Fin n → ℝ, (∀ i, r i = 0 ∨ r i = 1) →
              1 ≤ countLaw r (Finset.univ.filter fun i => r i = 1).card := by
            intro r hr; unfold countLaw
            have hA : (Finset.univ.filter fun i => r i = 1) ∈ Finset.univ.filter
                fun A : Finset (Fin n) => A.card = (Finset.univ.filter fun i => r i = 1).card := by simp
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun A : Finset (Fin n) =>
                (∏ i ∈ A, r i) * ∏ i ∈ Aᶜ, (1 - r i)) (fun A _ => mul_nonneg
                  (Finset.prod_nonneg fun i _ => by rcases hr i with h | h <;> simp [h])
                  (Finset.prod_nonneg fun i _ => by rcases hr i with h | h <;> simp [h])) hA)
            rw [Finset.prod_eq_one (fun i hi => (Finset.mem_filter.1 hi).2),
              Finset.prod_eq_one (fun i hi => by
                have : ¬ r i = 1 := by simpa using hi
                rcases hr i with h | h
                · simp [h]
                · exact absurd h this)]
            simp
          have LAW : ∀ σD, IsDeGrootBestResponse M' σD → ∀ (a : State × (Fin n → Bool)) j,
              0 ≤ ∫ ω, countLaw (manipProb M' T σD y a.1 a.2 ω) j ∂(sampleMeasure M' y) ∧
              (j = mc y a → 1 - 2 * ((n : ℝ) * η) ≤
                ∫ ω, countLaw (manipProb M' T σD y a.1 a.2 ω) j ∂(sampleMeasure M' y)) := by
            intro σD hσ a j
            have hmp01 : ∀ ω i, 0 ≤ manipProb M' T σD y a.1 a.2 ω i ∧
                manipProb M' T σD y a.1 a.2 ω i ≤ 1 := by
              intro ω i
              simp only [manipProb]
              by_cases hi : i ∈ M.B
              · rw [if_pos (show i ∈ M'.B from hi)]; simp
              · have h1 := ((hσ i hi) (beliefR M' y a.1 a.2 ω T i)).1
                have h2 := ((hσ i hi) (beliefR M' y a.1 (fun _ => false) ω T i)).1
                rw [if_neg (show i ∉ M'.B from hi)]
                split_ifs
                · exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
                · exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
            have hmpm : ∀ i, Measurable (fun ω => manipProb M' T σD y a.1 a.2 ω i) := by
              intro i
              by_cases hi : i ∈ M.B
              · simp only [manipProb, if_pos (show i ∈ M'.B from hi)]; exact measurable_const
              · simp only [manipProb, if_neg (show i ∉ M'.B from hi)]
                split_ifs
                · exact measurable_const.max ((SDM σD hσ _ _ i hi).sub (SDM σD hσ _ _ i hi))
                · exact measurable_const.max ((SDM σD hσ _ _ i hi).sub (SDM σD hσ _ _ i hi))
            have hfm : Measurable (fun ω => countLaw (manipProb M' T σD y a.1 a.2 ω) j) := by
              simp only [countLaw]
              exact Finset.measurable_sum _ fun A _ => (Finset.measurable_prod _ fun i _ => hmpm i).mul
                (Finset.measurable_prod _ fun i _ => measurable_const.sub (hmpm i))
            have hint : Integrable (fun ω => countLaw (manipProb M' T σD y a.1 a.2 ω) j)
                (sampleMeasure M' y) :=
              Integrable.of_bound hfm.aestronglyMeasurable _ (Filter.Eventually.of_forall fun ω => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hcl0 _ j (hmp01 ω))]; exact hcl1 _ j (hmp01 ω))
            refine ⟨integral_nonneg fun ω => hcl0 _ j (hmp01 ω), fun hj => ?_⟩
            have hsd : ∀ ω yh x i, i ∉ M.B → ω ∉ bad y yh x i T →
                σD i (beliefR M' y yh x ω T i) = ind y yh x i := by
              intro ω yh x i hi hω
              have hbr := hσ i hi
              simp only [bad, Set.mem_setOf_eq, not_not] at hω
              rcases lt_or_gt_of_ne (hsep y yh x i) with hv | hv
              · rw [(hbr _).2.2 (hω.2 hv)]; simp only [ind, if_neg (not_lt.2 hv.le)]
              · rw [(hbr _).2.1 (hω.1 hv)]; simp only [ind, if_pos hv]
            set Bd := ⋃ i ∈ Finset.univ.filter (· ∉ M.B),
              (bad y a.1 a.2 i T ∪ bad y a.1 (fun _ => false) i T) with hBd
            have hBdm : MeasurableSet Bd := Finset.measurableSet_biUnion _ fun i _ =>
              (hbm _ _ _ i).union (hbm _ _ _ i)
            have hgood : ∀ ω, ω ∉ Bd → manipProb M' T σD y a.1 a.2 ω = mvec y a := by
              intro ω hω
              funext i
              by_cases hi : i ∈ M.B
              · simp only [manipProb, mvec, if_pos (show i ∈ M'.B from hi), if_pos hi]
              · have hω' : ω ∉ bad y a.1 a.2 i T ∧ ω ∉ bad y a.1 (fun _ => false) i T := by
                  have := fun h => hω (Set.mem_biUnion (x := i) (by simpa using hi) h)
                  exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
                simp only [manipProb, mvec, if_neg (show i ∉ M'.B from hi), if_neg hi]
                rw [hsd ω _ _ i hi hω'.1, hsd ω _ _ i hi hω'.2]
            have hpt : ∀ ω, Bdᶜ.indicator 1 ω ≤ countLaw (manipProb M' T σD y a.1 a.2 ω) j := by
              intro ω
              by_cases hω : ω ∈ Bd
              · rw [Set.indicator_of_notMem (by simpa using hω)]; exact hcl0 _ j (hmp01 ω)
              · rw [Set.indicator_of_mem hω, Pi.one_apply, hgood ω hω, hj]
                exact hcl2 _ (hmvec01 y a)
            have hmB : (sampleMeasure M' y).real Bd ≤ 2 * ((n : ℝ) * η) := by
              calc (sampleMeasure M' y).real Bd ≤ ∑ i ∈ Finset.univ.filter (· ∉ M.B),
                    (sampleMeasure M' y).real (bad y a.1 a.2 i T ∪ bad y a.1 (fun _ => false) i T) :=
                    measureReal_biUnion_finset_le _ _
                _ ≤ ∑ i ∈ Finset.univ.filter (· ∉ M.B), (η + η) := by
                    refine Finset.sum_le_sum fun i hi => (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
                    · rw [measureReal_def]
                      exact ENNReal.toReal_le_of_le_ofReal hηpos.le
                        (hTb (y, a.1, a.2, i) (Finset.mem_filter.1 hi).2)
                    · rw [measureReal_def]
                      exact ENNReal.toReal_le_of_le_ofReal hηpos.le
                        (hTb (y, a.1, fun _ => false, i) (Finset.mem_filter.1 hi).2)
                _ ≤ 2 * ((n : ℝ) * η) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    have : ((Finset.univ.filter (· ∉ M.B)).card : ℝ) ≤ n := by
                      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
                    nlinarith
            calc 1 - 2 * ((n : ℝ) * η) ≤ 1 - (sampleMeasure M' y).real Bd := by linarith
              _ = (sampleMeasure M' y).real Bdᶜ := by rw [measureReal_compl hBdm, probReal_univ]
              _ = ∫ ω, Bdᶜ.indicator 1 ω ∂(sampleMeasure M' y) := (integral_indicator_one hBdm.compl).symm
              _ ≤ _ := integral_mono ((integrable_const (1:ℝ)).indicator hBdm.compl) hint hpt
          obtain ⟨a0, ha0⟩ := Finite.exists_max (Lpay y)
          have SUPP : ∀ σP σD, IsEquilibrium M' T σP σD → ∀ a, σP y a ≠ 0 → Lpay y a = Lpay y a0 := by
            intro σP σD hE a ha
            by_contra hne
            have hlt : Lpay y a < Lpay y a0 := lt_of_le_of_ne (ha0 a) hne
            have h1 := hgap y a a0 hlt
            have h2 := hE.2 y a ha a0
            have h3 := PAY σD hE.1 y a
            have h4 := PAY σD hE.1 y a0
            rw [abs_le] at h3 h4
            linarith
          have SUMP : ∀ σP : PrincipalStrategy n, ∑ a, (σP y a).toReal = 1 := by
            intro σP
            have h1 : ∑ a, σP y a = 1 := by rw [← (σP y).tsum_coe]; exact (tsum_fintype _).symm
            rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
          have LG : ∀ σP σD, IsEquilibrium M' T σP σD → (∀ j, 0 ≤ manipLawGiven M' T σP σD y j) ∧
              1 - κ / 2 ≤ manipLawGiven M' T σP σD y (mc y a0) := by
            intro σP σD hE
            refine ⟨fun j => Finset.sum_nonneg fun a _ =>
              mul_nonneg ENNReal.toReal_nonneg (LAW σD hE.1 a j).1, ?_⟩
            have : (1 - 2 * ((n:ℝ) * η)) = ∑ a, (σP y a).toReal * (1 - 2 * ((n:ℝ) * η)) := by
              rw [← Finset.sum_mul, SUMP, one_mul]
            calc 1 - κ/2 ≤ 1 - 2 * ((n:ℝ) * η) := by linarith
              _ = _ := this
              _ ≤ manipLawGiven M' T σP σD y (mc y a0) := by
                unfold manipLawGiven
                refine Finset.sum_le_sum fun a _ => ?_
                by_cases ha : σP y a = 0
                · simp [ha]
                · exact mul_le_mul_of_nonneg_left
                    ((LAW σD hE.1 a _).2 (TIE y a a0 (SUPP σP σD hE a ha)).symm) ENNReal.toReal_nonneg
          have hj : mc y a0 ∈ Finset.range (n + 1) := by
            rw [Finset.mem_range, Nat.lt_succ_iff]
            exact (Finset.card_filter_le _ _).trans (by simp)
          obtain ⟨L1n, L1⟩ := LG σP₁ σD₁ h1
          obtain ⟨L2n, L2⟩ := LG σP₂ σD₂ h2
          have hsum0 : 0 ≤ ∑ j ∈ Finset.range (n + 1),
              manipLawGiven M' T σP₁ σD₁ y j * manipLawGiven M' T σP₂ σD₂ y j :=
            Finset.sum_nonneg fun j _ => mul_nonneg (L1n j) (L2n j)
          by_cases hk : 1 ≤ κ
          · linarith
          calc 1 - κ ≤ (1 - κ / 2) * (1 - κ / 2) := by nlinarith
            _ ≤ manipLawGiven M' T σP₁ σD₁ y (mc y a0) * manipLawGiven M' T σP₂ σD₂ y (mc y a0) :=
                mul_le_mul L1 L2 (by linarith) (by linarith)
            _ ≤ _ := Finset.single_le_sum (f := fun j => manipLawGiven M' T σP₁ σD₁ y j *
                  manipLawGiven M' T σP₂ σD₂ y j) (fun j _ => mul_nonneg (L1n j) (L2n j)) hj
