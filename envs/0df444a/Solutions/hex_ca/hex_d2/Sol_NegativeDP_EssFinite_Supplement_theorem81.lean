-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem81
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:20.457122+00:00
-- url     : https://prove2.me/submissions/60b9d99b-da5a-420b-be40-0eb5b8379843

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_b4.hex_c7.Def_NegativeDP_Stationary_Model
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)
open NegativeDP.Stationary (switchAt prefixPlan IsSemiMarkov IsMarkov IsRandomSemiMarkov IsRandomMarkov)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 8.1 (p. 884), discounted case (first conjunct: a `(p, ε)`-optimal stationary policy
`f^(∞)`) and positive bounded case (second conjunct: a `(p, ε)`-optimal semi-Markov policy),
for every `p ∈ P(S)` and `ε > 0`, with Strauch's `(p, ε)`-optimality
`p{I(π) ≥ v* − ε} = 1`. The negative case is the published `NegativeDP.OptEq.theorem81`. -/
theorem solution :
    (∀ (P : Problem S A) (p : Measure S), IsProbabilityMeasure p → ∀ ε : ℝ, 0 < ε →
      ∃ f : {g : S → A // Measurable g}, Disc.IsStrongPEOptimal P p ε (stationary f).toPlan) ∧
    (∀ (P : Pos.Problem S A) (p : Measure S), IsProbabilityMeasure p → ∀ ε : ℝ, 0 < ε →
      ∃ πhat : Plan (S := S) (A := A), IsSemiMarkov πhat ∧ Pos.IsStrongPEOptimal P p ε πhat) := by
        have L1 : ∀ (p : Measure S), IsFiniteMeasure p → ∀ (B : Set (S × (ℕ → ℕ))), MeasurableSet B →
            ∃ g : S → (ℕ → ℕ), Measurable g ∧ ∀ᵐ s ∂p, (∃ x, (s, x) ∈ B) → (s, g s) ∈ B := by
          classical
          intro p hpf B hB
          let := upgradeStandardBorel S
          let := TopologicalSpace.upgradeIsCompletelyMetrizable S
          have hA := hB.analyticSet
          rw [AnalyticSet] at hA
          rcases hA with h | ⟨ψ, hψ, hr⟩
          · subst h
            exact ⟨fun _ => 0, measurable_const, by simp⟩
          let α : (ℕ → ℕ) → S := fun z => (ψ z).1
          have hα : Continuous α := continuous_fst.comp hψ
          obtain ⟨Nd, hNd0, hNdcons⟩ : ∃ Nd : List ℕ → Set (ℕ → ℕ), (∀ z, z ∈ Nd []) ∧
              ∀ n u z, z ∈ Nd (n :: u) ↔ z ∈ Nd u ∧ z u.length = n := by
            obtain ⟨Np, h0, h1⟩ : ∃ Np : List ℕ → (ℕ → ℕ) → Prop, (∀ z, Np [] z) ∧
                ∀ n u z, Np (n :: u) z ↔ Np u z ∧ z u.length = n :=
              ⟨fun u => List.rec (fun _ => True) (fun n u N z => N z ∧ z u.length = n) u,
                fun _ => trivial, fun _ _ _ => Iff.rfl⟩
            exact ⟨fun u => {z | Np u z}, fun z => h0 z, fun n u z => h1 n u z⟩
          let M : List ℕ → Set S := fun u => toMeasurable p (α '' Nd u) ∩ closure (α '' Nd u)
          have hMm : ∀ u, MeasurableSet (M u) := fun u =>
            (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
          have hMsub : ∀ u, α '' Nd u ⊆ M u := fun u =>
            Set.subset_inter (subset_toMeasurable _ _) subset_closure
          have hnull : ∀ u, p (M u \ ⋃ n, M (n :: u)) = 0 := by
            intro u
            have hm : MeasurableSet (⋃ n, M (n :: u))ᶜ := (MeasurableSet.iUnion fun n => hMm _).compl
            have h1 : p (toMeasurable p (α '' Nd u) ∩ (⋃ n, M (n :: u))ᶜ) = 0 := by
              rw [Measure.measure_toMeasurable_inter hm (measure_ne_top _ _)]
              have : α '' Nd u ∩ (⋃ n, M (n :: u))ᶜ = ∅ := by
                rw [Set.eq_empty_iff_forall_notMem]
                rintro s ⟨⟨z, hz, rfl⟩, hs⟩
                apply hs
                rw [Set.mem_iUnion]
                exact ⟨z u.length, hMsub _ ⟨z, (hNdcons _ _ _).2 ⟨hz, rfl⟩, rfl⟩⟩
              rw [this, measure_empty]
            refine measure_mono_null ?_ h1
            rintro s ⟨hs, hs'⟩
            exact ⟨hs.1, hs'⟩
          have hex : ∀ u s, ∃ n, s ∈ M (n :: u) ∨ s ∈ (⋃ m, M (m :: u))ᶜ := by
            intro u s
            by_cases h : s ∈ ⋃ m, M (m :: u)
            · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
              exact ⟨n, Or.inl hn⟩
            · exact ⟨0, Or.inr h⟩
          let sel : List ℕ → S → ℕ := fun u s => Nat.find (hex u s)
          have hselm : ∀ u, Measurable (sel u) := by
            intro u
            apply measurable_find
            intro k
            exact (hMm _).union (MeasurableSet.iUnion fun n => hMm _).compl
          have hsel : ∀ u s, s ∈ ⋃ m, M (m :: u) → s ∈ M (sel u s :: u) := by
            intro u s h
            rcases Nat.find_spec (hex u s) with h' | h'
            · exact h'
            · exact absurd h h'
          let L : ℕ → S → List ℕ := fun k s => Nat.rec [] (fun _ l => sel l s :: l) k
          have hL0 : ∀ s, L 0 s = [] := fun s => rfl
          have hLs : ∀ k s, L (k + 1) s = sel (L k s) s :: L k s := fun k s => rfl
          have hLm : ∀ k u, MeasurableSet {s | L k s = u} := by
            intro k
            induction k with
            | zero =>
              intro u
              simp only [hL0]
              exact MeasurableSet.const _
            | succ k ih =>
              intro u
              cases u with
              | nil => simp [hLs]
              | cons n u =>
                have : {s | L (k+1) s = n :: u} = {s | L k s = u} ∩ sel u ⁻¹' {n} := by
                  ext s
                  simp only [hLs, Set.mem_setOf_eq, List.cons.injEq, Set.mem_inter_iff, Set.mem_preimage,
                    Set.mem_singleton_iff]
                  constructor
                  · rintro ⟨h1, h2⟩
                    rw [h2] at h1
                    exact ⟨h2, h1⟩
                  · rintro ⟨h1, h2⟩
                    rw [h1]
                    exact ⟨h2, rfl⟩
                rw [this]
                exact (ih u).inter (hselm u (measurableSet_singleton n))
          let z : S → ℕ → ℕ := fun s k => sel (L k s) s
          have hzm : Measurable z := by
            rw [measurable_pi_iff]
            intro k
            apply measurable_to_countable'
            intro n
            have : (fun s => z s k) ⁻¹' {n} = ⋃ u, {s | L k s = u} ∩ sel u ⁻¹' {n} := by
              ext s
              simp [z]
            rw [this]
            exact MeasurableSet.iUnion fun u => (hLm k u).inter (hselm u (measurableSet_singleton n))
          have hLlen : ∀ k s, (L k s).length = k := by
            intro k s
            induction k with
            | zero => rfl
            | succ k ih => rw [hLs, List.length_cons, ih]
          have hNdz : ∀ k s w, w ∈ Nd (L k s) → ∀ i < k, w i = z s i := by
            intro k s
            induction k with
            | zero => intro w _ i hi; omega
            | succ k ih =>
              intro w hw i hi
              rw [hLs, hNdcons, hLlen] at hw
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
              · exact ih w hw.1 i h
              · rw [h]; exact hw.2
          refine ⟨fun s => (ψ (z s)).2, ?_, ?_⟩
          · exact (measurable_snd.comp hψ.measurable).comp hzm
          · have hae : ∀ᵐ s ∂p, ∀ u, s ∉ M u \ ⋃ n, M (n :: u) := by
              rw [ae_all_iff]
              intro u
              exact measure_eq_zero_iff_ae_notMem.1 (hnull u)
            filter_upwards [hae] with s hs hx
            obtain ⟨x, hx⟩ := hx
            have h0 : s ∈ M [] := by
              apply hMsub
              rw [← hr] at hx
              obtain ⟨w, hw⟩ := hx
              exact ⟨w, hNd0 w, by simp only [α, hw]⟩
            have hk : ∀ k, s ∈ M (L k s) := by
              intro k
              induction k with
              | zero => exact h0
              | succ k ih =>
                rw [hLs]
                apply hsel
                by_contra hcon
                exact hs _ ⟨ih, hcon⟩
            have hw : ∀ k : ℕ, ∃ w ∈ Nd (L k s), dist s (α w) < 1 / ((k : ℝ) + 1) := by
              intro k
              obtain ⟨b, ⟨w, hw, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 (hk k).2 (1 / ((k : ℝ) + 1)) (by positivity)
              exact ⟨w, hw, hb⟩
            choose w hwN hwd using hw
            have hwz : Tendsto w atTop (𝓝 (z s)) := by
              rw [tendsto_pi_nhds]
              intro i
              apply tendsto_const_nhds.congr'
              filter_upwards [eventually_gt_atTop i] with k hki
              exact (hNdz k s (w k) (hwN k) i hki).symm
            have h1 : Tendsto (fun k => α (w k)) atTop (𝓝 (α (z s))) := (hα.tendsto _).comp hwz
            have h2 : Tendsto (fun k => α (w k)) atTop (𝓝 s) := by
              rw [tendsto_iff_dist_tendsto_zero]
              refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
              rw [dist_comm]
              exact (hwd k).le
            have h3 : α (z s) = s := tendsto_nhds_unique h1 h2
            have h4 : (s, (ψ (z s)).2) = ψ (z s) := Prod.ext h3.symm rfl
            show (s, (ψ (z s)).2) ∈ B
            rw [h4, ← hr]
            exact Set.mem_range_self _

        have L2 : ∀ (p : Measure S), IsFiniteMeasure p → ∀ (φ : S × (ℕ → ℕ) → ℝ≥0∞), Measurable φ →
            ∀ R : ℝ≥0∞, R ≠ ⊤ → (∀ y, φ y ≤ R) → ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ →
            ∃ g : S → (ℕ → ℕ), Measurable g ∧ ∀ᵐ s ∂p, ∀ x, φ (s, x) ≤ φ (s, g s) + ε := by
          classical
          intro p hpf φ hφ R hR hφR ε hε hεt
          obtain ⟨K, hK⟩ := ENNReal.exists_nat_mul_gt hε hR
          have hBm : ∀ n : ℕ, MeasurableSet {y | (n : ℝ≥0∞) * ε ≤ φ y} := fun n =>
            measurableSet_le measurable_const hφ
          choose g hg hgae using fun n : ℕ => L1 p hpf _ (hBm n)
          let N : S → ℕ := fun s => Nat.findGreatest (fun n => (n : ℝ≥0∞) * ε ≤ φ (s, g n s)) K
          have hN : Measurable N := by
            apply measurable_findGreatest
            intro k hk
            exact measurableSet_le measurable_const (hφ.comp (measurable_id.prodMk (hg k)))
          refine ⟨fun s => g (N s) s, ?_, ?_⟩
          · have h1 : Measurable (fun y : S × ℕ => g y.2 y.1) :=
              measurable_from_prod_countable_left fun n => hg n
            exact h1.comp (measurable_id.prodMk hN)
          · have hae : ∀ᵐ s ∂p, ∀ n : ℕ, (∃ x, (s, x) ∈ {y | (n : ℝ≥0∞) * ε ≤ φ y}) →
                (s, g n s) ∈ {y | (n : ℝ≥0∞) * ε ≤ φ y} := ae_all_iff.2 hgae
            filter_upwards [hae] with s hs x
            let m := Nat.findGreatest (fun n => (n : ℝ≥0∞) * ε ≤ φ (s, x)) K
            have hm : (m : ℝ≥0∞) * ε ≤ φ (s, x) :=
              Nat.findGreatest_spec (P := fun n : ℕ => (n : ℝ≥0∞) * ε ≤ φ (s, x)) (Nat.zero_le K) (by simp)
            have hm1 : φ (s, x) ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ε := by
              by_cases hmK : m < K
              · have := Nat.findGreatest_is_greatest (P := fun n : ℕ => (n : ℝ≥0∞) * ε ≤ φ (s, x))
                  (n := K) (k := m + 1) (Nat.lt_succ_self _) hmK
                exact (not_le.1 this).le
              · have : K ≤ m + 1 := by omega
                calc φ (s, x) ≤ R := hφR _
                  _ ≤ K * ε := hK.le
                  _ ≤ _ := by gcongr
            have h2 : (m : ℝ≥0∞) * ε ≤ φ (s, g m s) := hs m ⟨x, hm⟩
            have h3 : m ≤ N s := Nat.le_findGreatest (Nat.findGreatest_le K) h2
            have h4 : (N s : ℝ≥0∞) * ε ≤ φ (s, g (N s) s) :=
              Nat.findGreatest_spec (P := fun n : ℕ => (n : ℝ≥0∞) * ε ≤ φ (s, g n s)) (Nat.zero_le K) (by simp)
            calc φ (s, x) ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ε := hm1
              _ = (m : ℝ≥0∞) * ε + ε := by push_cast; ring
              _ ≤ (N s : ℝ≥0∞) * ε + ε := by gcongr
              _ ≤ _ := by gcongr

        have L2A : ∀ (p : Measure S), IsFiniteMeasure p → ∀ (φ : S × A → ℝ≥0∞), Measurable φ →
            ∀ R : ℝ≥0∞, R ≠ ⊤ → (∀ y, φ y ≤ R) → ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ →
            ∃ g : S → A, Measurable g ∧ ∀ᵐ s ∂p, ∀ x, φ (s, x) ≤ φ (s, g s) + ε := by
          intro p hpf φ hφ R hR hφR ε hε hεt
          obtain ⟨c, hc, hcs⟩ : ∃ c : (ℕ → ℕ) → A, Measurable c ∧ Function.Surjective c := by
            letI := upgradeStandardBorel A
            obtain ⟨c, hc, hcs⟩ := PolishSpace.exists_nat_nat_continuous_surjective A
            exact ⟨c, hc.measurable, hcs⟩
          obtain ⟨g, hg, hgae⟩ := L2 p hpf (fun y => φ (y.1, c y.2))
            (hφ.comp (measurable_fst.prodMk (hc.comp measurable_snd))) R hR (fun y => hφR _) ε hε hεt
          refine ⟨fun s => c (g s), hc.comp hg, ?_⟩
          filter_upwards [hgae] with s hs x
          obtain ⟨w, rfl⟩ := hcs x
          exact hs w

        have L3 : ∃ H : ℕ → (ℕ → ℕ) × S → A, (∀ n, Measurable (H n)) ∧
            ∀ (μ : ℕ → Measure S), (∀ n, IsFiniteMeasure (μ n)) → ∀ f : ℕ → S → A, (∀ n, Measurable (f n)) →
              ∃ x : ℕ → ℕ, ∀ n, ∀ᵐ s ∂(μ n), H n (x, s) = f n s := by
          classical
          let := upgradeStandardBorel S
          let := TopologicalSpace.upgradeIsCompletelyMetrizable S
          obtain ⟨e, he, hei⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated A
          have hemb : MeasurableEmbedding e := he.measurableEmbedding hei
          obtain ⟨d, hd, hde⟩ := hemb.exists_measurable_extend (measurable_id (α := A)) (fun _ => ‹Nonempty A›)
          obtain ⟨O, hO⟩ := ((TopologicalSpace.countable_countableBasis S).insert ∅).exists_eq_range
            (Set.insert_nonempty _ _)
          have hOm : ∀ k, MeasurableSet (O k) := by
            intro k
            have h : O k ∈ insert ∅ (TopologicalSpace.countableBasis S) := by
              rw [hO]; exact Set.mem_range_self k
            rcases h with h | h
            · rw [h]; exact MeasurableSet.empty
            · exact (TopologicalSpace.isOpen_of_mem_countableBasis h).measurableSet
          have hOo : ∀ V : Set S, IsOpen V → ∃ y : ℕ → ℕ, V = ⋃ k, O (y k) := by
            intro V hV
            have hb := TopologicalSpace.isBasis_countableBasis S
            have hT : ({m | O m ⊆ V} : Set ℕ).Nonempty := by
              have h : ∅ ∈ Set.range O := by rw [← hO]; exact Set.mem_insert _ _
              obtain ⟨m, hm⟩ := h
              exact ⟨m, by show O m ⊆ V; rw [hm]; exact Set.empty_subset _⟩
            obtain ⟨y, hy⟩ := (Set.to_countable {m | O m ⊆ V}).exists_eq_range hT
            refine ⟨y, Set.Subset.antisymm ?_ ?_⟩
            · intro v hv
              obtain ⟨B, hB, hvB, hBV⟩ := hb.exists_subset_of_mem_open hv hV
              replace hB := Set.mem_insert_of_mem ∅ hB
              rw [hO] at hB
              obtain ⟨m, rfl⟩ := hB
              have hm : m ∈ {m | O m ⊆ V} := hBV
              rw [hy] at hm
              obtain ⟨k, rfl⟩ := hm
              exact Set.mem_iUnion.2 ⟨k, hvB⟩
            · refine Set.iUnion_subset fun k => ?_
              have hm : y k ∈ {m | O m ⊆ V} := by rw [hy]; exact Set.mem_range_self k
              exact hm
          let E : ℕ → ℕ → Set ((ℕ → ℕ) × S) := fun n i =>
            {y | ∀ j, ∃ k, y.2 ∈ O (y.1 (Nat.pair n (Nat.pair i (Nat.pair j k))))}
          have hEm : ∀ n i, MeasurableSet (E n i) := by
            intro n i
            simp only [E, Set.ofPred_forall, Set.ofPred_exists]
            refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun k => ?_
            have h1 : MeasurableSet {y : ℕ × S | y.2 ∈ O y.1} := by
              have : {y : ℕ × S | y.2 ∈ O y.1} = ⋃ m, {m} ×ˢ O m := by
                ext y; simp
              rw [this]
              exact MeasurableSet.iUnion fun m => (measurableSet_singleton m).prod (hOm m)
            exact (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd : Measurable
              (fun y : (ℕ → ℕ) × S => (y.1 (Nat.pair n (Nat.pair i (Nat.pair j k))), y.2))) h1
          refine ⟨fun n y => d (fun i => decide (y ∈ E n i)), ?_, ?_⟩
          · intro n
            refine hd.comp (measurable_pi_iff.2 fun i => ?_)
            exact measurable_to_bool (by
              have : (fun y => decide (y ∈ E n i)) ⁻¹' {true} = E n i := by ext y; simp
              rw [this]; exact hEm n i)
          · intro μ hμ f hf
            have key : ∀ n i, ∃ y : ℕ → ℕ → ℕ, ∀ᵐ s ∂(μ n), (∀ j, ∃ k, s ∈ O (y j k)) ↔ e (f n s) i = true := by
              intro n i
              have hFm : MeasurableSet {s | e (f n s) i = true} :=
                ((measurable_pi_apply i).comp (he.comp (hf n))) (measurableSet_singleton true)
              have hop : ∀ j : ℕ, ∃ V ⊇ {s | e (f n s) i = true}, IsOpen V ∧
                  μ n V < μ n {s | e (f n s) i = true} + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
                intro j
                exact Set.exists_isOpen_lt_add _ (measure_ne_top _ _) (by
                  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
              choose V hVs hVo hVμ using hop
              choose y hy using fun j => hOo (V j) (hVo j)
              refine ⟨y, ?_⟩
              have hset : ∀ s, (∀ j, ∃ k, s ∈ O (y j k)) ↔ s ∈ ⋂ j, V j := by
                intro s
                rw [Set.mem_iInter]
                refine forall_congr' fun j => ?_
                rw [hy j, Set.mem_iUnion]
              have hnull : μ n ((⋂ j, V j) \ {s | e (f n s) i = true}) = 0 := by
                have hsub : {s | e (f n s) i = true} ⊆ ⋂ j, V j := Set.subset_iInter hVs
                rw [measure_sdiff hsub hFm.nullMeasurableSet (measure_ne_top _ _)]
                rw [tsub_eq_zero_iff_le]
                have hlim : Tendsto (fun j : ℕ => μ n {s | e (f n s) i = true} + ENNReal.ofReal (1 / ((j : ℝ) + 1)))
                    atTop (𝓝 (μ n {s | e (f n s) i = true} + 0)) := by
                  refine Tendsto.add tendsto_const_nhds ?_
                  rw [← ENNReal.ofReal_zero]
                  exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
                rw [add_zero] at hlim
                refine ge_of_tendsto' hlim fun j => ?_
                exact (measure_mono (Set.iInter_subset _ j)).trans (hVμ j).le
              filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with s hs
              rw [hset]
              constructor
              · intro h
                by_contra hc
                exact hs ⟨h, hc⟩
              · intro h
                exact Set.mem_iInter.2 fun j => hVs j h
            choose y hy using key
            let x : ℕ → ℕ := fun m =>
              y m.unpair.1 m.unpair.2.unpair.1 m.unpair.2.unpair.2.unpair.1 m.unpair.2.unpair.2.unpair.2
            refine ⟨x, fun n => ?_⟩
            filter_upwards [ae_all_iff.2 (hy n)] with s hs
            have h1 : (fun i => decide ((x, s) ∈ E n i)) = e (f n s) := by
              funext i
              have h2 : (x, s) ∈ E n i ↔ e (f n s) i = true := by
                rw [← hs i]
                simp [E, x]
              rw [Bool.eq_iff_iff, decide_eq_true_iff]
              exact h2
            show d (fun i => decide ((x, s) ∈ E n i)) = f n s
            rw [h1]
            exact congrFun hde (f n s)

        have B : ∀ (P : Problem S A),
            (∀ (σ : Plan (S := S) (A := A)) s n, IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P σ s n)) ∧
            (∀ (σ : Plan (S := S) (A := A)) s n, IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P σ s n)) ∧
            (∀ (σ : Plan (S := S) (A := A)) n (G : Hist S A n → ℝ≥0∞), Measurable G →
                Measurable (fun s => ∫⁻ h, G h ∂DiscountedDP.Stationary.historyLaw P σ s n)) ∧
            (∀ (σ : Plan (S := S) (A := A)) s (G : S → ℝ≥0∞), Measurable G →
              ∫⁻ h, G h.2 ∂DiscountedDP.Stationary.historyLaw P σ s 0 = G s) ∧
            (∀ (σ : Plan (S := S) (A := A)) s n (G : S → ℝ≥0∞), Measurable G →
              ∫⁻ h, G h.2 ∂DiscountedDP.Stationary.historyLaw P σ s (n+1) =
                ∫⁻ h, ∫⁻ a, ∫⁻ t, G t ∂P.q (h.2, a) ∂σ.κ n h ∂DiscountedDP.Stationary.historyLaw P σ s n) ∧
            (∀ (σ : Plan (S := S) (A := A)) s n, ∀ᵐ h ∂DiscountedDP.Stationary.historyLaw P σ s n,
              NegativeDP.Stationary.Hist.init h = s) ∧
            (∀ (σ : Plan (S := S) (A := A)) s n (F : S × A × S → ℝ≥0∞), Measurable F →
              ∫⁻ x, F (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P σ s n =
                ∫⁻ h, ∫⁻ a, ∫⁻ t, F (h.2, a, t) ∂P.q (h.2, a) ∂σ.κ n h
                  ∂DiscountedDP.Stationary.historyLaw P σ s n) ∧
            (∀ (σ : Plan (S := S) (A := A)) n (p : Measure S), IsProbabilityMeasure p →
              ∃ μ : Measure S, IsFiniteMeasure μ ∧ ∀ Q : S → Prop, (∀ᵐ y ∂μ, Q y) →
                ∀ᵐ s ∂p, ∀ᵐ h ∂DiscountedDP.Stationary.historyLaw P σ s n, Q h.2) := by
          intro P
          have hq := P.q_markov
          let app : ∀ n, Hist S A n → A → S → Hist S A (n+1) := fun n h a t =>
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                    (Fin.last n)).symm ((h.2, a), h.1), t)
          have happ : ∀ n, Measurable (fun x : (Hist S A n × A) × S => app n x.1.1 x.1.2 x.2) := by
            intro n; simp only [app]; fun_prop
          have hnk : ∀ n, IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
            intro n; unfold DiscountedDP.Stationary.nextKernel; infer_instance
          have Q0 : ∀ (σ : Plan (S := S) (A := A)) s n,
              IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P σ s n) := by
            intro σ s n
            induction n with
            | zero => simp only [DiscountedDP.Stationary.historyLaw]; exact @Measure.dirac.isProbabilityMeasure (Hist S A 0) _ _
            | succ n ih =>
              have := σ.κ_markov n
              have := hnk n
              simp only [DiscountedDP.Stationary.historyLaw]
              exact Measure.isProbabilityMeasure_map (happ n).aemeasurable
          have Q1 : ∀ (σ : Plan (S := S) (A := A)) s n (G : Hist S A (n+1) → ℝ≥0∞), Measurable G →
              ∫⁻ h, G h ∂DiscountedDP.Stationary.historyLaw P σ s (n+1) =
                ∫⁻ h, ∫⁻ a, ∫⁻ t, G (app n h a t) ∂P.q (h.2, a) ∂σ.κ n h
                  ∂DiscountedDP.Stationary.historyLaw P σ s n := by
            intro σ s n G hG
            have := σ.κ_markov n
            have := Q0 σ s n
            have := hnk n
            simp only [DiscountedDP.Stationary.historyLaw]
            rw [lintegral_map hG (happ n)]
            refine (Measure.lintegral_compProd (hG.comp (happ n))).trans ?_
            refine (Measure.lintegral_compProd ?_).trans ?_
            · exact (hG.comp (happ n)).lintegral_kernel_prod_right'
            · refine lintegral_congr fun h => lintegral_congr fun a => ?_
              simp only [DiscountedDP.Stationary.nextKernel]
              rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
              rfl
          have Q2 : ∀ (σ : Plan (S := S) (A := A)) n (G : Hist S A n → ℝ≥0∞), Measurable G →
              Measurable (fun s => ∫⁻ h, G h ∂DiscountedDP.Stationary.historyLaw P σ s n) := by
            intro σ n
            induction n with
            | zero =>
              intro G hG
              simp only [DiscountedDP.Stationary.historyLaw]
              have : ∀ s, ∫⁻ h, G h ∂(Measure.dirac ((fun i : Fin 0 => Fin.elim0 i), s) : Measure (Hist S A 0)) = G ((fun i : Fin 0 => Fin.elim0 i), s) := fun s => lintegral_dirac' _ hG
              simp_rw [this]
              exact hG.comp (measurable_const.prodMk measurable_id)
            | succ n ih =>
              intro G hG
              simp_rw [Q1 σ _ n G hG]
              apply ih
              have := σ.κ_markov n
              have := hnk n
              have e : (fun x : Hist S A n × A => ∫⁻ t, G (app n x.1 x.2 t) ∂P.q (x.1.2, x.2)) =
                  fun x => ∫⁻ t, G (app n x.1 x.2 t) ∂DiscountedDP.Stationary.nextKernel P n x := by
                funext x
                simp only [DiscountedDP.Stationary.nextKernel]
                rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
              have hm2 : Measurable (fun x : Hist S A n × A => ∫⁻ t, G (app n x.1 x.2 t) ∂P.q (x.1.2, x.2)) := by
                rw [e]; exact (hG.comp (happ n)).lintegral_kernel_prod_right'
              exact hm2.lintegral_kernel_prod_right'
          have Iapp : ∀ n (h : Hist S A n) a t, NegativeDP.Stationary.Hist.init (app n h a t) = NegativeDP.Stationary.Hist.init h := by
            intro n h a t
            cases n with
            | zero => rfl
            | succ n =>
              simp only [app, NegativeDP.Stationary.Hist.init, MeasurableEquiv.piFinSuccAbove_symm_apply]
              show (Fin.insertNth (α := fun _ : Fin (n+2) => S × A) (Fin.last (n+1)) (h.2, a) h.1 (Fin.castSucc 0)).1 = _
              rw [Fin.insertNth_last', Fin.snoc_castSucc]
          have Iae : ∀ σ s n, ∀ᵐ h ∂DiscountedDP.Stationary.historyLaw P σ s n, NegativeDP.Stationary.Hist.init h = s := by
            intro σ s n
            have hm : ∀ n, MeasurableSet {h : Hist S A n | NegativeDP.Stationary.Hist.init h ≠ s} := fun n =>
              ((NegativeDP.Stationary.Hist.measurable_init n) (measurableSet_singleton s)).compl
            rw [ae_iff]
            induction n with
            | zero => 
              change DiscountedDP.Stationary.historyLaw P σ s 0 {h | NegativeDP.Stationary.Hist.init h ≠ s} = 0
              simp only [DiscountedDP.Stationary.historyLaw]
              refine (Measure.dirac_apply' (α := Hist S A 0) _ (hm 0)).trans ?_
              refine Set.indicator_of_notMem ?_ _
              intro hh
              exact hh rfl
            | succ n ih =>
              have := σ.κ_markov n
              have := P.q_markov
              change DiscountedDP.Stationary.historyLaw P σ s (n+1) {h | NegativeDP.Stationary.Hist.init h ≠ s} = 0
              change DiscountedDP.Stationary.historyLaw P σ s n {h | NegativeDP.Stationary.Hist.init h ≠ s} = 0 at ih
              rw [← lintegral_indicator_one (hm (n+1)), Q1 σ s n _ ((measurable_one.indicator (hm (n+1))))]
              rw [← lintegral_indicator_one (hm n)] at ih
              rw [← ih]
              refine lintegral_congr fun h => ?_
              have e : ∀ a t, Set.indicator {h : Hist S A (n+1) | NegativeDP.Stationary.Hist.init h ≠ s} (1 : Hist S A (n+1) → ℝ≥0∞) (app n h a t) = Set.indicator {h : Hist S A n | NegativeDP.Stationary.Hist.init h ≠ s} (1 : Hist S A n → ℝ≥0∞) h := by
                intro a t
                have hI := Iapp n h a t
                by_cases hh : NegativeDP.Stationary.Hist.init h = s
                · rw [Set.indicator_of_notMem (by simpa [hI] using hh), Set.indicator_of_notMem (by simpa using hh)]
                · rw [Set.indicator_of_mem (by simpa [hI] using hh), Set.indicator_of_mem (by simpa using hh)]
                  rfl
              simp only [e, lintegral_const, measure_univ, mul_one]

          refine ⟨Q0, ?_, Q2, ?_, ?_, Iae, ?_, ?_⟩
          · intro σ s n
            have := σ.κ_markov n
            have := Q0 σ s n
            have := hnk n
            simp only [DiscountedDP.Stationary.stageLaw]
            infer_instance
          · intro σ s G hG
            exact lintegral_dirac' _ (hG.comp measurable_snd)
          · intro σ s n G hG
            exact Q1 σ s n (fun h => G h.2) (hG.comp measurable_snd)
          · intro σ s n F hF
            have := σ.κ_markov n
            have := Q0 σ s n
            have := hnk n
            simp only [DiscountedDP.Stationary.stageLaw]
            refine (Measure.lintegral_compProd (f := fun x : (Hist S A n × A) × S => F (x.1.1.2, x.1.2, x.2)) (by fun_prop)).trans ?_
            refine (Measure.lintegral_compProd ?_).trans ?_
            · exact (Measurable.lintegral_kernel_prod_right' (κ := DiscountedDP.Stationary.nextKernel P n) (f := fun x : (Hist S A n × A) × S => F (x.1.1.2, x.1.2, x.2)) (by fun_prop))
            · refine lintegral_congr fun h => lintegral_congr fun a => ?_
              simp only [DiscountedDP.Stationary.nextKernel]
              rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
          · intro σ n p hp
            have hsnd : Measurable (fun h : Hist S A n => h.2) := measurable_snd
            have hmeas : Measurable (fun s => (DiscountedDP.Stationary.historyLaw P σ s n).map (fun h => h.2)) := by
              refine Measure.measurable_of_measurable_coe _ fun D hD => ?_
              have e : (fun s => (DiscountedDP.Stationary.historyLaw P σ s n).map (fun h => h.2) D) =
                  fun s => ∫⁻ h, (D.indicator 1 : S → ℝ≥0∞) h.2 ∂DiscountedDP.Stationary.historyLaw P σ s n := by
                funext s
                rw [← lintegral_indicator_one hD, lintegral_map (measurable_one.indicator hD) hsnd]
              rw [e]
              exact Q2 σ n _ ((measurable_one.indicator hD).comp measurable_snd)
            refine ⟨p.bind (fun s => (DiscountedDP.Stationary.historyLaw P σ s n).map (fun h => h.2)), ?_, ?_⟩
            · refine ⟨?_⟩
              rw [Measure.bind_apply MeasurableSet.univ hmeas.aemeasurable]
              have : ∀ s, (DiscountedDP.Stationary.historyLaw P σ s n).map (fun h => h.2) Set.univ = 1 := by
                intro s
                have := Q0 σ s n
                rw [Measure.map_apply hsnd MeasurableSet.univ, Set.preimage_univ, measure_univ]
              simp only [this, lintegral_const, measure_univ, mul_one]
              exact ENNReal.one_lt_top
            · intro Q hQ
              obtain ⟨D, hDs, hDm, hD0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
              rw [Measure.bind_apply hDm hmeas.aemeasurable] at hD0
              have hm2 : Measurable (fun s => (DiscountedDP.Stationary.historyLaw P σ s n).map (fun h => h.2) D) :=
                (Measure.measurable_coe hDm).comp hmeas
              replace hD0 := (lintegral_eq_zero_iff hm2).1 hD0
              filter_upwards [hD0] with s hs
              have hs' : (DiscountedDP.Stationary.historyLaw P σ s n).map (fun h => h.2) D = 0 := hs
              rw [Measure.map_apply hsnd hDm] at hs'
              rw [ae_iff]
              refine measure_mono_null ?_ hs'
              intro h hh
              exact hDs hh

        have core : ∀ (P : Problem S A) (ρ : S × A × S → ℝ≥0∞) (γ C R : ℝ≥0∞), Measurable ρ → γ ≤ 1 →
            C ≠ ⊤ → R ≠ ⊤ → (∀ y, ρ y ≤ C) →
            (∀ (σ : Plan (S := S) (A := A)) s,
              ∑' n, γ ^ n * ∫⁻ x, ρ (x.1.1.2, x.1.2, x.2) ∂(DiscountedDP.Stationary.stageLaw P σ s n) ≤ R) →
            ∀ p : Measure S, IsProbabilityMeasure p → ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ →
            (∃ πhat : Plan (S := S) (A := A), IsSemiMarkov πhat ∧ ∀ᵐ s ∂p, ∀ σ : Plan (S := S) (A := A),
              ∑' n, γ ^ n * ∫⁻ x, ρ (x.1.1.2, x.1.2, x.2) ∂(DiscountedDP.Stationary.stageLaw P σ s n) ≤
              ∑' n, γ ^ n * ∫⁻ x, ρ (x.1.1.2, x.1.2, x.2) ∂(DiscountedDP.Stationary.stageLaw P πhat s n) + ε) ∧
            (γ < 1 → ∃ f : {g : S → A // Measurable g}, ∀ᵐ s ∂p, ∀ σ : Plan (S := S) (A := A),
              ∑' n, γ ^ n * ∫⁻ x, ρ (x.1.1.2, x.1.2, x.2) ∂(DiscountedDP.Stationary.stageLaw P σ s n) ≤
              ∑' n, γ ^ n * ∫⁻ x, ρ (x.1.1.2, x.1.2, x.2)
                ∂(DiscountedDP.Stationary.stageLaw P (stationary f).toPlan s n) + ε) := by
          classical
          intro P ρ γ C R hρ hγ hC hR hρC hbd p hp ε hε hεt
          have hq := P.q_markov
          obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8⟩ := B P
          obtain ⟨st, hst⟩ : ∃ st : Plan (S := S) (A := A) → S → ℕ → ℝ≥0∞, ∀ σ s n,
              st σ s n = ∫⁻ x, ρ (x.1.1.2, x.1.2, x.2) ∂(DiscountedDP.Stationary.stageLaw P σ s n) :=
            ⟨_, fun _ _ _ => rfl⟩
          obtain ⟨G, hG⟩ : ∃ G : Plan (S := S) (A := A) → S → ℝ≥0∞, ∀ σ s, G σ s =
              ∑' n, γ ^ n * ∫⁻ x, ρ (x.1.1.2, x.1.2, x.2) ∂(DiscountedDP.Stationary.stageLaw P σ s n) :=
            ⟨_, fun _ _ => rfl⟩
          have hGst : ∀ σ s, G σ s = ∑' n, γ ^ n * st σ s n := by
            intro σ s; rw [hG]; simp_rw [hst]
          simp only [← hG] at hbd ⊢
          have hγn : ∀ n, γ ^ n ≤ 1 := fun n => pow_le_one' hγ n
          have hγt : γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hγ
          -- the one-step value
          obtain ⟨W, hW⟩ : ∃ W : (S → ℝ≥0∞) → S × A → ℝ≥0∞, ∀ V y,
              W V y = ∫⁻ t, (ρ (y.1, y.2, t) + γ * V t) ∂P.q y := ⟨_, fun _ _ => rfl⟩
          have hρ1 : Measurable (fun z : (S × A) × S => ρ (z.1.1, z.1.2, z.2)) := hρ.comp (by fun_prop)
          have hWm : ∀ V, Measurable V → Measurable (W V) := by
            intro V hV
            have e : W V = fun y => ∫⁻ t, (fun z : (S × A) × S => ρ (z.1.1, z.1.2, z.2) + γ * V z.2) (y, t) ∂P.q y := by
              funext y; exact hW V y
            rw [e]
            exact Measurable.lintegral_kernel_prod_right' (hρ1.add ((hV.comp measurable_snd).const_mul γ))
          have hWmono : ∀ V V' : S → ℝ≥0∞, (∀ s, V s ≤ V' s) → ∀ y, W V y ≤ W V' y := by
            intro V V' h y
            rw [hW, hW]
            exact lintegral_mono fun t => add_le_add le_rfl (mul_le_mul_right (h t) γ)
          have hWadd : ∀ V (c : ℝ≥0∞), ∀ y, W (fun s => V s + c) y = W V y + γ * c := by
            intro V c y
            rw [hW, hW]
            have : ∀ t, ρ (y.1, y.2, t) + γ * (V t + c) = (ρ (y.1, y.2, t) + γ * V t) + γ * c := fun t => by ring
            simp_rw [this]
            rw [lintegral_add_right _ measurable_const]
            simp
          have hWbd : ∀ V (K : ℝ≥0∞), (∀ s, V s ≤ K) → ∀ y, W V y ≤ C + K := by
            intro V K hK y
            rw [hW]
            calc _ ≤ ∫⁻ t, C + K ∂P.q y := lintegral_mono fun t => add_le_add (hρC _) ((mul_le_mul' hγ (hK t)).trans (by rw [one_mul]))
              _ = C + K := by simp
          -- one-step formula
          have hstep : ∀ σ s n V, Measurable V →
              γ ^ n * st σ s n + γ ^ (n + 1) * ∫⁻ h, V h.2 ∂(DiscountedDP.Stationary.historyLaw P σ s (n + 1)) =
              γ ^ n * ∫⁻ h, ∫⁻ a, W V (h.2, a) ∂σ.κ n h ∂(DiscountedDP.Stationary.historyLaw P σ s n) := by
            intro σ s n V hV
            have := σ.κ_markov n
            rw [hst, B7 σ s n ρ hρ, B5 σ s n V hV, pow_succ, mul_assoc, ← mul_add]
            congr 1
            have hm1 : Measurable (fun y : S × A => ∫⁻ t, ρ (y.1, y.2, t) ∂P.q y) :=
              Measurable.lintegral_kernel_prod_right' hρ1
            have hm2 : Measurable (fun y : S × A => ∫⁻ t, V t ∂P.q y) :=
              Measurable.lintegral_kernel_prod_right' (f := fun z : (S × A) × S => V z.2) (hV.comp measurable_snd)
            have hn1 : Measurable (fun h : Hist S A n => ∫⁻ a, ∫⁻ t, ρ (h.2, a, t) ∂P.q (h.2, a) ∂σ.κ n h) :=
              Measurable.lintegral_kernel_prod_right' (κ := σ.κ n)
                (f := fun x : Hist S A n × A => ∫⁻ t, ρ (x.1.2, x.2, t) ∂P.q (x.1.2, x.2))
                (hm1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd : Measurable (fun x : Hist S A n × A => (x.1.2, x.2))))
            have hn2 : Measurable (fun h : Hist S A n => ∫⁻ a, ∫⁻ t, V t ∂P.q (h.2, a) ∂σ.κ n h) :=
              Measurable.lintegral_kernel_prod_right' (κ := σ.κ n)
                (f := fun x : Hist S A n × A => ∫⁻ t, V t ∂P.q (x.1.2, x.2))
                (hm2.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd : Measurable (fun x : Hist S A n × A => (x.1.2, x.2))))
            rw [← lintegral_const_mul γ hn2, ← lintegral_add_left hn1]
            refine lintegral_congr fun h => ?_
            have hk1 : Measurable (fun a : A => ∫⁻ t, ρ (h.2, a, t) ∂P.q (h.2, a)) :=
              hm1.comp (measurable_const.prodMk measurable_id)
            have hk2 : Measurable (fun a : A => ∫⁻ t, V t ∂P.q (h.2, a)) :=
              hm2.comp (measurable_const.prodMk measurable_id)
            rw [← lintegral_const_mul γ hk2, ← lintegral_add_left hk1]
            refine lintegral_congr fun a => ?_
            rw [hW, ← lintegral_const_mul γ hV, ← lintegral_add_left]
            exact hρ.comp (by fun_prop)
          -- finite horizon Markov values
          obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → (ℕ → S → A) → (S → ℝ≥0∞) → S → ℝ≥0∞,
              (∀ f V, F 0 f V = V) ∧
              ∀ n f V, F (n + 1) f V = F n f (fun s => W V (s, f n s)) :=
            ⟨fun n => Nat.rec (fun _ V => V) (fun n F f V => F f (fun s => W V (s, f n s))) n,
              fun _ _ => rfl, fun _ _ _ => rfl⟩
          have hTm : ∀ (g : S → A) V, Measurable g → Measurable V → Measurable (fun s => W V (s, g s)) :=
            fun g V hg hV => (hWm V hV).comp (measurable_id.prodMk hg)
          have hFm : ∀ n (f : ℕ → S → A) V, (∀ k, Measurable (f k)) → Measurable V → Measurable (F n f V) := by
            intro n
            induction n with
            | zero => intro f V _ hV; rw [hF0]; exact hV
            | succ n ih => intro f V hf hV; rw [hFs]; exact ih f _ hf (hTm _ _ (hf n) hV)
          have hFmono : ∀ n (f : ℕ → S → A) (V V' : S → ℝ≥0∞), (∀ s, V s ≤ V' s) → ∀ s, F n f V s ≤ F n f V' s := by
            intro n
            induction n with
            | zero => intro f V V' h s; rw [hF0, hF0]; exact h s
            | succ n ih => intro f V V' h s; rw [hFs, hFs]; exact ih f _ _ (fun t => hWmono _ _ h _) s
          have hFadd : ∀ n (f : ℕ → S → A) (V : S → ℝ≥0∞) (c : ℝ≥0∞), ∀ s,
              F n f (fun t => V t + c) s = F n f V s + γ ^ n * c := by
            intro n
            induction n with
            | zero => intro f V c s; rw [hF0, hF0]; simp
            | succ n ih =>
              intro f V c s
              rw [hFs, hFs]
              simp_rw [hWadd]
              rw [ih, pow_succ, mul_assoc]
          have hFcongr : ∀ n (f f' : ℕ → S → A) V, (∀ k < n, f k = f' k) → F n f V = F n f' V := by
            intro n
            induction n with
            | zero => intro f f' V _; rw [hF0, hF0]
            | succ n ih =>
              intro f f' V h
              rw [hFs, hFs, h n (Nat.lt_succ_self n)]
              exact ih f f' _ fun k hk => h k (Nat.lt_succ_of_lt hk)
          have hFfront : ∀ n (f : ℕ → S → A) V s,
              F (n + 1) f V s = W (F n (fun k => f (k + 1)) V) (s, f 0 s) := by
            intro n
            induction n with
            | zero => intro f V s; rw [hFs, hF0, hF0]
            | succ n ih =>
              intro f V s
              rw [hFs, ih, hFs]
          have hFol : ∀ σ s (f : ℕ → S → A), (∀ k, Measurable (f k)) →
              (∀ n, ∀ᵐ h ∂(DiscountedDP.Stationary.historyLaw P σ s n), σ.κ n h = Measure.dirac (f n h.2)) →
              ∀ n V, Measurable V → (∑ j ∈ Finset.range n, γ ^ j * st σ s j) +
                γ ^ n * ∫⁻ h, V h.2 ∂(DiscountedDP.Stationary.historyLaw P σ s n) = F n f V s := by
            intro σ s f hf hae n
            induction n with
            | zero => intro V hV; rw [B4 σ s V hV, hF0]; simp
            | succ n ih =>
              intro V hV
              rw [Finset.sum_range_succ, add_assoc, hstep σ s n V hV, hFs, ← ih _ (hTm _ _ (hf n) hV)]
              congr 2
              refine lintegral_congr_ae ((hae n).mono fun h hh => ?_)
              show ∫⁻ a, W V (h.2, a) ∂σ.κ n h = W V (h.2, f n h.2)
              rw [hh]
              exact lintegral_dirac' _ (show Measurable (fun a => W V (h.2, a)) from
                (hWm V hV).comp (measurable_const.prodMk measurable_id))
          have hGF : ∀ σ s (f : ℕ → S → A), (∀ k, Measurable (f k)) →
              (∀ n, ∀ᵐ h ∂(DiscountedDP.Stationary.historyLaw P σ s n), σ.κ n h = Measure.dirac (f n h.2)) →
              G σ s = ⨆ n, F n f (fun _ => 0) s := by
            intro σ s f hf hae
            rw [hGst, ENNReal.tsum_eq_iSup_nat]
            refine iSup_congr fun n => ?_
            rw [← hFol σ s f hf hae n _ measurable_const]
            simp
          have hmk : ∀ (m : MarkovPlan S A) s, G m.toPlan s = ⨆ n, F n (fun k => (m k).1) (fun _ => 0) s := by
            intro m s
            refine hGF m.toPlan s _ (fun k => (m k).2) (fun n => ae_of_all _ fun h => ?_)
            exact Kernel.deterministic_apply ((m n).2.comp measurable_snd) h
          have hstm : ∀ σ n, Measurable (fun s => st σ s n) := by
            intro σ n
            have := σ.κ_markov n
            simp_rw [hst, B7 σ _ n ρ hρ]
            refine B3 σ n _ ?_
            have hm1 : Measurable (fun y : S × A => ∫⁻ t, ρ (y.1, y.2, t) ∂P.q y) :=
              Measurable.lintegral_kernel_prod_right' hρ1
            exact Measurable.lintegral_kernel_prod_right' (κ := σ.κ n)
                (f := fun x : Hist S A n × A => ∫⁻ t, ρ (x.1.2, x.2, t) ∂P.q (x.1.2, x.2))
                (hm1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd : Measurable (fun x : Hist S A n × A => (x.1.2, x.2))))
          have hGm : ∀ σ, Measurable (G σ) := by
            intro σ
            have : G σ = fun s => ∑' n, γ ^ n * st σ s n := funext fun s => hGst σ s
            rw [this]
            exact Measurable.tsum fun n => (hstm σ n).const_mul _
          have hGi : ∀ σ (p : Measure S), IsProbabilityMeasure p → ∫⁻ s, G σ s ∂p ≤ R := by
            intro σ p hp
            calc _ ≤ ∫⁻ s, R ∂p := lintegral_mono fun s => hbd σ s
              _ = R := by simp
          have hgap : ∀ (a b : ℝ≥0∞), a ≠ ⊤ → b ≠ 0 → ∀ u : ℕ → ℝ≥0∞, (⨆ n, u n) = a → ∃ n, a ≤ u n + b := by
            intro a b ha hb u hu
            by_contra hcon
            push Not at hcon
            have h1 : a ≤ a - b := by
              rw [← hu]
              refine iSup_le fun n => ?_
              rw [hu]
              exact ENNReal.le_sub_of_add_le_right (by
                have := hcon n
                intro hbt
                rw [hbt] at this
                simp at this) (hcon n).le
            have ha0 : a ≠ 0 := by
              intro h0
              have := hcon 0
              rw [h0] at this
              simp at this
            exact absurd (ENNReal.sub_lt_self ha ha0 hb) (not_lt.2 h1)
          -- finite horizon purification
          have hfin : ∀ (p : Measure S), IsProbabilityMeasure p → ∀ σ : Plan (S := S) (A := A), ∀ n V (K : ℝ≥0∞),
              Measurable V → K ≠ ⊤ → (∀ s, V s ≤ K) → ∀ δ : ℝ≥0∞, δ ≠ 0 → δ ≠ ⊤ → ∃ m : MarkovPlan S A,
              ∫⁻ s, ((∑ j ∈ Finset.range n, γ ^ j * st σ s j) +
                γ ^ n * ∫⁻ h, V h.2 ∂(DiscountedDP.Stationary.historyLaw P σ s n)) ∂p ≤
              ∫⁻ s, F n (fun k => (m k).1) V s ∂p + δ := by
            intro p hp σ n
            induction n with
            | zero =>
              intro V K hV hK hVK δ hδ hδt
              refine ⟨fun _ => ⟨fun _ => Classical.arbitrary A, measurable_const⟩, ?_⟩
              refine le_trans (le_of_eq ?_) le_self_add
              refine lintegral_congr fun s => ?_
              rw [B4 σ s V hV, hF0]; simp
            | succ n ih =>
              intro V K hV hK hVK δ hδ hδt
              have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
              have hδ2t : δ / 2 ≠ ⊤ := ENNReal.div_ne_top hδt two_ne_zero
              obtain ⟨μ, hμf, hμ⟩ := B8 σ n p hp
              obtain ⟨f, hf, hfae⟩ := L2A μ hμf (W V) (hWm V hV) (C + K) (ENNReal.add_ne_top.2 ⟨hC, hK⟩)
                (hWbd V K hVK) (δ / 2) hδ2 hδ2t
              obtain ⟨m, hm⟩ := ih (fun s => W V (s, f s)) (C + K) (hTm f V hf hV)
                (ENNReal.add_ne_top.2 ⟨hC, hK⟩) (fun s => hWbd V K hVK _) (δ / 2) hδ2 hδ2t
              refine ⟨fun k => if k = n then ⟨f, hf⟩ else m k, ?_⟩
              have hF : F (n + 1) (fun k => ((fun k => if k = n then (⟨f, hf⟩ : {g : S → A // Measurable g}) else m k : MarkovPlan S A) k).1) V =
                  F n (fun k => (m k).1) (fun s => W V (s, f s)) := by
                rw [hFs]
                simp only [if_true]
                refine hFcongr n _ _ _ fun k hk => ?_
                simp [Nat.ne_of_lt hk]
              rw [hF]
              calc _ ≤ ∫⁻ s, (((∑ j ∈ Finset.range n, γ ^ j * st σ s j) +
                γ ^ n * ∫⁻ h, W V (h.2, f h.2) ∂(DiscountedDP.Stationary.historyLaw P σ s n)) + δ / 2) ∂p := by
                    refine lintegral_mono_ae ?_
                    filter_upwards [hμ _ hfae] with s hs
                    rw [Finset.sum_range_succ, add_assoc, hstep σ s n V hV, add_assoc]
                    refine add_le_add le_rfl ?_
                    have := σ.κ_markov n
                    have := B1 σ s n
                    have h1 : ∫⁻ h, ∫⁻ a, W V (h.2, a) ∂σ.κ n h ∂(DiscountedDP.Stationary.historyLaw P σ s n) ≤
                        ∫⁻ h, W V (h.2, f h.2) ∂(DiscountedDP.Stationary.historyLaw P σ s n) + δ / 2 := by
                      calc _ ≤ ∫⁻ h, (W V (h.2, f h.2) + δ / 2) ∂(DiscountedDP.Stationary.historyLaw P σ s n) := by
                            refine lintegral_mono_ae (hs.mono fun h hh => ?_)
                            calc _ ≤ ∫⁻ a, (W V (h.2, f h.2) + δ / 2) ∂σ.κ n h := lintegral_mono fun a => hh a
                              _ = _ := by simp
                        _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
                    calc _ ≤ γ ^ n * (∫⁻ h, W V (h.2, f h.2) ∂(DiscountedDP.Stationary.historyLaw P σ s n) + δ / 2) :=
                          mul_le_mul_right h1 _
                      _ ≤ _ := by
                        rw [mul_add]
                        exact add_le_add le_rfl ((mul_le_mul_left (hγn n) _).trans (by rw [one_mul]))
                _ = ∫⁻ s, ((∑ j ∈ Finset.range n, γ ^ j * st σ s j) +
                γ ^ n * ∫⁻ h, W V (h.2, f h.2) ∂(DiscountedDP.Stationary.historyLaw P σ s n)) ∂p + δ / 2 := by
                    rw [lintegral_add_right _ measurable_const]; simp
                _ ≤ (∫⁻ s, F n (fun k => (m k).1) (fun s => W V (s, f s)) s ∂p + δ / 2) + δ / 2 :=
                    add_le_add hm le_rfl
                _ = _ := by rw [add_assoc, ENNReal.add_halves]
          -- purification
          have hpur : ∀ (p : Measure S), IsProbabilityMeasure p → ∀ σ : Plan (S := S) (A := A), ∀ δ : ℝ≥0∞, δ ≠ 0 → δ ≠ ⊤ →
              ∃ m : MarkovPlan S A, ∫⁻ s, G σ s ∂p ≤ ∫⁻ s, G m.toPlan s ∂p + δ := by
            intro p hp σ δ hδ hδt
            have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
            have hδ2t : δ / 2 ≠ ⊤ := ENNReal.div_ne_top hδt two_ne_zero
            have hsup : (⨆ n, ∫⁻ s, ∑ j ∈ Finset.range n, γ ^ j * st σ s j ∂p) = ∫⁻ s, G σ s ∂p := by
              rw [← lintegral_iSup]
              · refine lintegral_congr fun s => ?_
                rw [hGst, ENNReal.tsum_eq_iSup_nat]
              · intro n
                exact Finset.measurable_sum _ fun j _ => (hstm σ j).const_mul _
              · intro n n' hnn s
                exact Finset.sum_le_sum_of_subset (Finset.range_mono hnn)
            obtain ⟨n, hn⟩ := hgap _ (δ / 2) (ne_top_of_le_ne_top hR (hGi σ p hp)) hδ2 _ hsup
            obtain ⟨m, hm⟩ := hfin p hp σ n (fun _ => 0) 0 measurable_const ENNReal.zero_ne_top (fun _ => le_rfl) (δ / 2) hδ2 hδ2t
            refine ⟨m, hn.trans ?_⟩
            have h1 : ∫⁻ s, F n (fun k => (m k).1) (fun _ => 0) s ∂p ≤ ∫⁻ s, G m.toPlan s ∂p := by
              refine lintegral_mono fun s => ?_
              rw [hmk]
              exact le_iSup (fun n => F n (fun k => (m k).1) (fun _ => 0) s) n
            simp only [lintegral_const, zero_mul, mul_zero, add_zero] at hm
            calc _ ≤ (∫⁻ s, F n (fun k => (m k).1) (fun _ => 0) s ∂p + δ / 2) + δ / 2 := add_le_add hm le_rfl
              _ = ∫⁻ s, F n (fun k => (m k).1) (fun _ => 0) s ∂p + δ := by rw [add_assoc, ENNReal.add_halves]
              _ ≤ _ := add_le_add h1 le_rfl
          -- coded Markov plans
          obtain ⟨H, hHm, hH⟩ := L3
          obtain ⟨φ, hφ⟩ : ∃ φ : S × (ℕ → ℕ) → ℝ≥0∞, ∀ s x, φ (s, x) =
              ⨆ n, F n (fun k y => H k (x, y)) (fun _ => 0) s := ⟨fun y => ⨆ n, F n (fun k z => H k (y.2, z)) (fun _ => 0) y.1, fun _ _ => rfl⟩
          have hHx : ∀ x k, Measurable (fun y => H k (x, y)) := fun x k =>
            (hHm k).comp (measurable_const.prodMk measurable_id)
          have hFj : ∀ n (V : (ℕ → ℕ) → S → ℝ≥0∞), Measurable (fun y : (ℕ → ℕ) × S => V y.1 y.2) →
              Measurable (fun y : (ℕ → ℕ) × S => F n (fun k z => H k (y.1, z)) (V y.1) y.2) := by
            intro n
            induction n with
            | zero => intro V hV; simp_rw [hF0]; exact hV
            | succ n ih =>
              intro V hV
              simp_rw [hFs]
              refine ih (fun x s => W (V x) (s, H n (x, s))) ?_
              simp_rw [hW]
              have hc : Measurable (fun y : (ℕ → ℕ) × S => (y.2, H n y)) := measurable_snd.prodMk (hHm n)
              have := Measurable.lintegral_kernel_prod_right' (κ := P.q.comap _ hc)
                (f := fun z : ((ℕ → ℕ) × S) × S => ρ (z.1.2, H n z.1, z.2) + γ * V z.1.1 z.2) (by
                  refine Measurable.add ?_ (Measurable.const_mul ?_ γ)
                  · exact hρ.comp ((measurable_snd.comp measurable_fst).prodMk
                      (((hHm n).comp measurable_fst).prodMk measurable_snd))
                  · exact hV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
              simpa only [Kernel.comap_apply] using this
          have hφm : Measurable φ := by
            have e : φ = fun y => ⨆ n, F n (fun k z => H k (y.2, z)) (fun _ => 0) y.1 := by
              funext y; exact hφ y.1 y.2
            rw [e]
            refine Measurable.iSup fun n => ?_
            exact (hFj n (fun _ _ => 0) measurable_const).comp (measurable_snd.prodMk measurable_fst)
          have hφR : ∀ y, φ y ≤ R := by
            rintro ⟨s, x⟩
            let m : MarkovPlan S A := fun k => ⟨fun y => H k (x, y), hHx x k⟩
            have : φ (s, x) = G m.toPlan s := by rw [hφ, hmk]
            rw [this]
            exact hbd _ _
          have hsupp : ∀ s σ (δ : ℝ≥0∞), δ ≠ 0 → δ ≠ ⊤ → ∃ x, G σ s ≤ φ (s, x) + δ := by
            intro s σ δ hδ hδt
            obtain ⟨m, hm⟩ := hpur (Measure.dirac s) inferInstance σ δ hδ hδt
            rw [lintegral_dirac, lintegral_dirac] at hm
            have hμ := fun n => B8 m.toPlan n (Measure.dirac s) inferInstance
            choose μ hμf hμ using hμ
            obtain ⟨x, hx⟩ := hH μ hμf (fun n => (m n).1) (fun n => (m n).2)
            refine ⟨x, hm.trans (add_le_add (le_of_eq ?_) le_rfl)⟩
            rw [hφ]
            refine hGF _ _ _ (hHx x) fun n => ?_
            have h1 := hμ n _ (hx n)
            rw [ae_dirac_eq] at h1
            have h2 : ∀ᵐ h ∂(DiscountedDP.Stationary.historyLaw P m.toPlan s n), H n (x, h.2) = (m n).1 h.2 := h1
            filter_upwards [h2] with h hh
            rw [hh]
            exact Kernel.deterministic_apply ((m n).2.comp measurable_snd) h
          -- semi-Markov plan
          have hsemi : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ → ∃ πhat : Plan (S := S) (A := A), IsSemiMarkov πhat ∧
              ∀ᵐ s ∂p, ∀ σ : Plan (S := S) (A := A), G σ s ≤ G πhat s + ε := by
            intro ε hε hεt
            obtain ⟨g, hg, hgae⟩ := L2 p inferInstance φ hφm R hR hφR ε hε hεt
            have hker : ∀ n, Measurable (fun h : Hist S A n => H n (g (NegativeDP.Stationary.Hist.init h), h.2)) :=
              fun n => (hHm n).comp ((hg.comp (NegativeDP.Stationary.Hist.measurable_init n)).prodMk measurable_snd)
            let πhat : Plan (S := S) (A := A) :=
              { κ := fun n => Kernel.deterministic _ (hker n)
                κ_markov := fun n => inferInstance }
            have hκ : ∀ n (h : Hist S A n), πhat.κ n h =
                Measure.dirac (H n (g (NegativeDP.Stationary.Hist.init h), h.2)) := fun n h =>
              Kernel.deterministic_apply (hker n) h
            refine ⟨πhat, ⟨fun n y => H n (g y.1, y.2), fun n => (hHm n).comp
              ((hg.comp measurable_fst).prodMk measurable_snd), hκ⟩, ?_⟩
            have hGπ : ∀ s, G πhat s = φ (s, g s) := by
              intro s
              rw [hφ]
              refine hGF _ _ _ (hHx (g s)) fun n => ?_
              filter_upwards [B6 πhat s n] with h hh
              rw [hκ, hh]
            filter_upwards [hgae] with s hs σ
            refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
            obtain ⟨x, hx⟩ := hsupp s σ δ (by exact_mod_cast hδ.ne') ENNReal.coe_ne_top
            rw [hGπ]
            exact hx.trans (add_le_add (hs x) le_rfl)
          refine ⟨hsemi ε hε hεt, fun hγ1 => ?_⟩
          -- a countable family of Markov plans
          have hεk : ∀ k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 ∧ ((k : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := by
            intro k
            constructor
            · rw [ENNReal.inv_ne_zero]
              exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
            · rw [ENNReal.inv_ne_top]; simp
          have hεlim : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
            have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
            simpa using this
          choose πk _ hπk using fun k : ℕ => hsemi _ (hεk k).1 (hεk k).2
          choose σk hσk using fun k : ℕ => hpur p hp (πk k) _ (hεk k).1 (hεk k).2
          have hmain : ∀ᵐ s ∂p, ∀ σ : Plan (S := S) (A := A), G σ s ≤ ⨆ k, G (σk k).toPlan s := by
            have hall : ∀ᵐ s ∂p, ∀ k, ∀ σ : Plan (S := S) (A := A), G σ s ≤ G (πk k) s + ((k : ℝ≥0∞) + 1)⁻¹ :=
              ae_all_iff.2 hπk
            have hw : ∀ᵐ s ∂p, ∀ σ : Plan (S := S) (A := A), G σ s ≤ ⨆ k, G (πk k) s := by
              filter_upwards [hall] with s hs σ
              have hl : Tendsto (fun k : ℕ => (⨆ k, G (πk k) s) + ((k : ℝ≥0∞) + 1)⁻¹) atTop
                  (𝓝 ((⨆ k, G (πk k) s) + 0)) := tendsto_const_nhds.add hεlim
              rw [add_zero] at hl
              refine ge_of_tendsto' hl fun k => (hs k σ).trans (add_le_add (le_iSup (fun k => G (πk k) s) k) le_rfl)
            have hle : (fun s => ⨆ k, G (σk k).toPlan s) ≤ᵐ[p] fun s => ⨆ k, G (πk k) s := by
              filter_upwards [hw] with s hs
              exact iSup_le fun k => hs _
            have hint : ∫⁻ s, (⨆ k, G (πk k) s) ∂p ≤ ∫⁻ s, (⨆ k, G (σk k).toPlan s) ∂p := by
              have hl : Tendsto (fun k : ℕ => ∫⁻ s, (⨆ k, G (σk k).toPlan s) ∂p + (((k : ℝ≥0∞) + 1)⁻¹ + ((k : ℝ≥0∞) + 1)⁻¹)) atTop
                  (𝓝 (∫⁻ s, (⨆ k, G (σk k).toPlan s) ∂p + (0 + 0))) := tendsto_const_nhds.add (hεlim.add hεlim)
              rw [add_zero, add_zero] at hl
              refine ge_of_tendsto' hl fun k => ?_
              calc _ ≤ ∫⁻ s, (G (πk k) s + ((k : ℝ≥0∞) + 1)⁻¹) ∂p := by
                    refine lintegral_mono_ae (hall.mono fun s hs => iSup_le fun k' => hs k _)
                _ = ∫⁻ s, G (πk k) s ∂p + ((k : ℝ≥0∞) + 1)⁻¹ := by
                    rw [lintegral_add_right _ measurable_const]; simp
                _ ≤ (∫⁻ s, G (σk k).toPlan s ∂p + ((k : ℝ≥0∞) + 1)⁻¹) + ((k : ℝ≥0∞) + 1)⁻¹ :=
                    add_le_add (hσk k) le_rfl
                _ ≤ _ := by
                    rw [add_assoc]
                    refine add_le_add (lintegral_mono fun s => ?_) le_rfl
                    exact le_iSup (fun k => G (σk k).toPlan s) k
            have heq := ae_eq_of_ae_le_of_lintegral_le hle (by
                refine ne_top_of_le_ne_top hR ?_
                calc _ ≤ ∫⁻ s, R ∂p := lintegral_mono fun s => iSup_le fun k => hbd _ _
                  _ = R := by simp)
              (Measurable.iSup fun k => hGm _).aemeasurable hint
            filter_upwards [hw, heq] with s hs he σ
            have he' : (⨆ k, G (σk k).toPlan s) = ⨆ k, G (πk k) s := he
            rw [he']
            exact hs σ
          -- stationary improvement
          let τ : ℕ → MarkovPlan S A := fun j n => σk j.unpair.1 (n + j.unpair.2)
          obtain ⟨u, hu⟩ : ∃ u : S → ℝ≥0∞, ∀ s, u s = ⨆ j, G (τ j).toPlan s := ⟨_, fun _ => rfl⟩
          have huR : ∀ s, u s ≤ R := fun s => by rw [hu]; exact iSup_le fun j => hbd _ _
          have hum : Measurable u := by
            have : u = fun s => ⨆ j, G (τ j).toPlan s := funext hu
            rw [this]
            exact Measurable.iSup fun j => hGm _
          have hτ : ∀ j s, G (τ j).toPlan s ≤ W u (s, (τ j 0).1 s) := by
            intro j s
            rw [hmk]
            refine iSup_le fun n => ?_
            calc F n (fun k => (τ j k).1) (fun _ => 0) s
                ≤ F (n + 1) (fun k => (τ j k).1) (fun _ => 0) s := by
                  rw [hFs]; exact hFmono _ _ _ _ (fun t => zero_le) s
              _ = W (F n (fun k => (τ j (k + 1)).1) (fun _ => 0)) (s, (τ j 0).1 s) := hFfront _ _ _ _
              _ ≤ _ := by
                  refine hWmono _ _ (fun t => ?_) _
                  let j' := Nat.pair j.unpair.1 (j.unpair.2 + 1)
                  have hj : ∀ k, τ j (k + 1) = τ j' k := by
                    intro k
                    simp only [τ, j', Nat.unpair_pair]
                    congr 1
                    omega
                  simp_rw [hj]
                  rw [hu]
                  refine le_trans ?_ (le_iSup (fun j => G (τ j).toPlan t) j')
                  rw [hmk]
                  exact le_iSup (fun n => F n (fun k => (τ j' k).1) (fun _ => 0) t) n
          have h1γ : 1 - γ ≠ 0 := (tsub_pos_of_lt hγ1).ne'
          have h1γt : 1 - γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
          have hε' : ε * (1 - γ) ≠ 0 := mul_ne_zero hε h1γ
          have hex : ∀ s, ∃ j, u s ≤ W u (s, (τ j 0).1 s) + ε * (1 - γ) := by
            intro s
            obtain ⟨j, hj⟩ := hgap (u s) _ (ne_top_of_le_ne_top hR (huR s)) hε' _ (hu s).symm
            exact ⟨j, hj.trans (add_le_add (hτ j s) le_rfl)⟩
          have hNm : Measurable (fun s => Nat.find (hex s)) := by
            apply measurable_find
            intro j
            exact measurableSet_le hum ((hTm _ _ (τ j 0).2 hum).add measurable_const)
          have hfm : Measurable (fun s => (τ (Nat.find (hex s)) 0).1 s) := by
            have h1 : Measurable (fun y : S × ℕ => (τ y.2 0).1 y.1) :=
              measurable_from_prod_countable_left fun j => (τ j 0).2
            exact h1.comp (measurable_id.prodMk hNm)
          refine ⟨⟨_, hfm⟩, ?_⟩
          let ff : ℕ → S → A := fun _ s => (τ (Nat.find (hex s)) 0).1 s
          have hstat : ∀ s, G (stationary ⟨_, hfm⟩).toPlan s = ⨆ n, F n ff (fun _ => 0) s := fun s => hmk _ s
          have hu1 : ∀ s, u s ≤ W u (s, ff 0 s) + ε * (1 - γ) := fun s => Nat.find_spec (hex s)
          have hiter : ∀ n s, u s ≤ F n ff u s + ∑ j ∈ Finset.range n, γ ^ j * (ε * (1 - γ)) := by
            intro n s
            induction n with
            | zero => rw [hF0]; simp
            | succ n ih =>
              refine ih.trans ?_
              rw [Finset.sum_range_succ, hFs, add_comm (∑ j ∈ Finset.range n, _), ← add_assoc, ← hFadd]
              exact add_le_add (hFmono _ _ _ _ hu1 s) le_rfl
          have hfinal : ∀ s, u s ≤ G (stationary ⟨_, hfm⟩).toPlan s + ε := by
            intro s
            have hl : Tendsto (fun n : ℕ => G (stationary ⟨_, hfm⟩).toPlan s + γ ^ n * R + ε) atTop
                (𝓝 (G (stationary ⟨_, hfm⟩).toPlan s + 0 * R + ε)) :=
              (tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
                (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hγ1) (Or.inr hR))).add tendsto_const_nhds
            rw [zero_mul, add_zero] at hl
            refine ge_of_tendsto' hl fun n => (hiter n s).trans (add_le_add ?_ ?_)
            · calc F n ff u s ≤ F n ff (fun t => 0 + R) s := hFmono _ _ _ _ (fun t => by rw [zero_add]; exact huR t) s
                _ = F n ff (fun t => 0) s + γ ^ n * R := hFadd n ff (fun _ => 0) R s
                _ ≤ _ := by
                  rw [hstat]
                  exact add_le_add (le_iSup (fun n => F n ff (fun _ => 0) s) n) le_rfl
            · calc _ ≤ ∑' j, γ ^ j * (ε * (1 - γ)) := ENNReal.sum_le_tsum _
                _ = (1 - γ)⁻¹ * (ε * (1 - γ)) := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
                _ = ε := by
                  rw [mul_comm ε, ← mul_assoc, ENNReal.inv_mul_cancel h1γ h1γt, one_mul]
          filter_upwards [hmain] with s hs σ
          refine (hs σ).trans (le_trans ?_ (hfinal s))
          rw [hu]
          refine iSup_le fun k => ?_
          have : σk k = τ (Nat.pair k 0) := by
            funext n
            simp only [τ, Nat.unpair_pair, add_zero]
          rw [this]
          exact le_iSup (fun j => G (τ j).toPlan s) _

        classical
        refine ⟨?_, ?_⟩
        · intro P p hp ε hε
          obtain ⟨_, B2, _⟩ := B P
          obtain ⟨C, hC⟩ := P.r_bounded
          have hβ0 := P.β_nonneg
          have hβ1 := P.β_lt_one
          have mr : Measurable P.r := P.r_measurable
          have hρm : Measurable (fun y => ENNReal.ofReal (P.r y + C)) :=
            ENNReal.measurable_ofReal.comp (mr.add_const C)
          have hρ0 : ∀ y, 0 ≤ P.r y + C := fun y => by linarith [neg_abs_le (P.r y), hC y]
          have hρC : ∀ y, ENNReal.ofReal (P.r y + C) ≤ ENNReal.ofReal (2 * C) := fun y =>
            ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (P.r y), hC y])
          have hγ1 : ENNReal.ofReal P.β < 1 := by
            rw [← ENNReal.ofReal_one]
            exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hβ1
          obtain ⟨st, hst⟩ : ∃ st : Plan (S := S) (A := A) → S → ℕ → ℝ≥0∞, ∀ σ s n, st σ s n =
              ∫⁻ x, ENNReal.ofReal (P.r (x.1.1.2, x.1.2, x.2) + C) ∂(DiscountedDP.Stationary.stageLaw P σ s n) :=
            ⟨_, fun _ _ _ => rfl⟩
          have hstC : ∀ σ s n, st σ s n ≤ ENNReal.ofReal (2 * C) := by
            intro σ s n
            have := B2 σ s n
            rw [hst]
            calc _ ≤ ∫⁻ x, ENNReal.ofReal (2 * C) ∂(DiscountedDP.Stationary.stageLaw P σ s n) :=
                  lintegral_mono fun x => hρC _
              _ = _ := by simp
          have hRt : (1 - ENNReal.ofReal P.β)⁻¹ * ENNReal.ofReal (2 * C) ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hγ1).ne') ENNReal.ofReal_ne_top
          have hR : ∀ (σ : Plan (S := S) (A := A)) s, ∑' n, ENNReal.ofReal P.β ^ n * st σ s n ≤
              (1 - ENNReal.ofReal P.β)⁻¹ * ENNReal.ofReal (2 * C) := by
            intro σ s
            calc _ ≤ ∑' n, ENNReal.ofReal P.β ^ n * ENNReal.ofReal (2 * C) :=
                  ENNReal.tsum_le_tsum fun n => mul_le_mul_right (hstC σ s n) _
              _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
          have hcore := (core P (fun y => ENNReal.ofReal (P.r y + C)) (ENNReal.ofReal P.β)
            (ENNReal.ofReal (2 * C)) _ hρm hγ1.le ENNReal.ofReal_ne_top hRt hρC
            (fun σ s => by have := hR σ s; simp_rw [hst] at this; exact this) p hp
            (ENNReal.ofReal ε) (by simpa using hε) ENNReal.ofReal_ne_top).2 hγ1
          obtain ⟨f, hf⟩ := hcore
          simp only [← hst] at hf
          have hI : ∀ σ s, I P σ s = (∑' n, ENNReal.ofReal P.β ^ n * st σ s n).toReal - C * (1 - P.β)⁻¹ := by
            intro σ s
            have hsr : ∀ n, DiscountedDP.Stationary.stageReward P σ s n = (st σ s n).toReal - C := by
              intro n
              have := B2 σ s n
              have hmx : Measurable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2)) :=
                mr.comp (by fun_prop)
              have hint : Integrable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
                  (DiscountedDP.Stationary.stageLaw P σ s n) :=
                Integrable.of_bound hmx.aestronglyMeasurable C (ae_of_all _ fun x => hC _)
              have h1 : ∫ x, (P.r (x.1.1.2, x.1.2, x.2) + C) ∂(DiscountedDP.Stationary.stageLaw P σ s n) =
                  (st σ s n).toReal := by
                rw [hst]
                exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => hρ0 _)
                  (hmx.add_const C).aestronglyMeasurable
              rw [integral_add hint (integrable_const C)] at h1
              simp at h1
              unfold DiscountedDP.Stationary.stageReward
              linarith
            have htop : ∀ n, ENNReal.ofReal P.β ^ n * st σ s n ≠ ⊤ := fun n =>
              ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
                (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hstC σ s n))
            have hsum := ENNReal.summable_toReal (ne_top_of_le_ne_top hRt (hR σ s))
            have hter : ∀ n, (ENNReal.ofReal P.β ^ n * st σ s n).toReal = P.β ^ n * (st σ s n).toReal := by
              intro n
              rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hβ0]
            rw [ENNReal.tsum_toReal_eq htop]
            simp only [hter] at hsum ⊢
            unfold DiscountedDP.Stationary.I
            have hg := summable_geometric_of_lt_one hβ0 hβ1
            rw [← tsum_geometric_of_lt_one hβ0 hβ1, ← tsum_mul_left, ← (hsum.tsum_sub (hg.mul_left C))]
            refine tsum_congr fun n => ?_
            rw [hsr]; ring
          refine ⟨f, ?_⟩
          unfold Disc.IsStrongPEOptimal
          filter_upwards [hf] with s hs
          have : Nonempty (Plan (S := S) (A := A)) := ⟨(stationary f).toPlan⟩
          rw [sub_le_iff_le_add]
          unfold DiscountedDP.Stationary.optReturn
          refine ciSup_le fun σ => ?_
          rw [hI, hI]
          have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hRt (hR _ s), ENNReal.ofReal_ne_top⟩) (hs σ)
          rw [ENNReal.toReal_add (ne_top_of_le_ne_top hRt (hR _ s)) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1
          linarith
        · intro P p hp ε hε
          obtain ⟨C, hC⟩ := P.r_bounded
          obtain ⟨R, hR0, hR⟩ := P.return_bounded
          have hIE : ∀ (σ : Plan (S := S) (A := A)) s, P.IE σ s = ∑' n, (1 : ℝ≥0∞) ^ n *
              ∫⁻ x, ENNReal.ofReal (P.r (x.1.1.2, x.1.2, x.2)) ∂(DiscountedDP.Stationary.stageLaw P.toDisc σ s n) := by
            intro σ s
            simp only [one_pow, one_mul]
            rfl
          obtain ⟨πhat, hsm, hae⟩ := (core P.toDisc (fun y => ENNReal.ofReal (P.r y)) 1 (ENNReal.ofReal C)
            (ENNReal.ofReal R) (ENNReal.measurable_ofReal.comp P.r_measurable) le_rfl ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top (fun y => ENNReal.ofReal_le_ofReal (hC y))
            (fun σ s => by rw [← hIE]; exact hR σ s) p hp (ENNReal.ofReal ε) (by simpa using hε)
            ENNReal.ofReal_ne_top).1
          simp only [← hIE] at hae
          refine ⟨πhat, hsm, ?_⟩
          unfold Pos.IsStrongPEOptimal
          filter_upwards [hae] with s hs
          have : Nonempty (Plan (S := S) (A := A)) := ⟨πhat⟩
          rw [sub_le_iff_le_add]
          unfold Pos.optReturn
          refine ciSup_le fun σ => ?_
          unfold Pos.I
          have ht : P.IE πhat s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hR πhat s)
          have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht, ENNReal.ofReal_ne_top⟩) (hs σ)
          rwa [ENNReal.toReal_add ht ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1
