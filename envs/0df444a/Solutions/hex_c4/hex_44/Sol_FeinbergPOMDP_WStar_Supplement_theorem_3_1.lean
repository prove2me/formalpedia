-- Prove2me | solution 1 for FeinbergPOMDP.WStar.Supplement.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:36.832654+00:00
-- url     : https://prove2.me/submissions/ea2e741a-421d-4afe-9c42-9c7b8a941ff0

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_f7.hex_3e.Def_FeinbergPOMDP_WStar_Model
import Definitions.hex_95.hex_63.Def_FeinbergPOMDP_WStar_Supplement_MDPValues
import Definitions.hex_56.hex_02.Def_FeinbergPOMDP_WStar_Supplement_COMDP

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter FeinbergLiang.ACOE FeinbergPOMDP.WStar

open FeinbergPOMDP
open FeinbergPOMDP.WStar
open FeinbergPOMDP.WStar.Supplement

/-- Feinberg, Kasyanov, Zgurovsky, arXiv:1401.2168v2, **Theorem 3.1** (p. 10; proved on p. 9 by
applying Theorem 2.1 to the COMDP): under (D) or (P), if the COMDP `(ℙ(𝕏), 𝔸, q, c̄)` satisfies
Assumption (W*) (`c̄` is `𝕂`-inf-compact on `ℙ(𝕏) × 𝔸` and `q` is weakly continuous), then
statements (i)–(vi) hold (`COMDPOptimality`).

Formalization Note. `𝕏, 𝕐, 𝔸` are Borel subsets of Polish spaces (p. 4), encoded as separable metrizable spaces
whose Borel σ-algebras are standard Borel (equivalently, Borel subsets of their completions;
`PolishSpace` is not assumed). The cost `c : 𝕏 × 𝔸 → ℝ ∪ {+∞}`, bounded below and Borel (p. 4), is
written `c(x, a) = lower + f x a` with `lower : ℝ` and `f : 𝕏 → 𝔸 → [0, ∞]` Borel, so that
`c̄(z, a) = lower + beliefCost f z a` (3.8). (D) is `0 ≤ α < 1`; (P) is `c ≥ 0` and `0 ≤ α ≤ 1`.
`q` is built from a filter `H` satisfying (3.3) (`IsFilter`); its choice does not affect `q` (p. 8).
`𝔸` is assumed nonempty: the COMDP has the action set `𝔸` at every state, and for `𝔸 = ∅` (with
`𝕏 ≠ ∅`) the nonemptiness of `A_{t,α}(z)` claimed in (ii) fails. -/
theorem solution {X Y A : Type*}
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] [StandardBorelSpace A]
    [Nonempty A]
    (P : Kernel (X × A) X) [IsMarkovKernel P] (Q : Kernel (A × X) Y) [IsMarkovKernel Q]
    (H : ProbabilityMeasure X → A → Y → ProbabilityMeasure X) (hH : IsFilter P Q H)
    (lower α : ℝ) (f : X → A → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (hDP : (0 ≤ α ∧ α < 1) ∨
      ((∀ (x : X) (a : A), (0 : EReal) ≤ (lower : EReal) + (f x a : EReal)) ∧ 0 ≤ α ∧ α ≤ 1))
    (hW₁ : KInfCompact (beliefCost f)) (hW₂ : BeliefTransitionWeaklyContinuous P Q H) :
    COMDPOptimality P Q H lower f α := by
      classical
      letI : TopologicalSpace.MetrizableSpace (Belief X) :=
        inferInstanceAs (TopologicalSpace.MetrizableSpace (ProbabilityMeasure X))
      have hKTheory : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          LowerSemicontinuous (Function.uncurry g) ∧
          (∀ C : Set A, IsClosed C → ∀ l : ℝ≥0,
            IsClosed {s | ∃ b ∈ C, g s b ≤ (l : ℝ≥0∞)}) := by
        intro g hK
        have hL : LowerSemicontinuous (Function.uncurry g) := by
          rw [lowerSemicontinuous_iff_isClosed_preimage]
          intro l
          by_cases hl : l = ⊤
          · simp [hl]
          lift l to ℝ≥0 using hl
          refine IsSeqClosed.isClosed (fun u p hu hup => ?_)
          have huf := continuous_fst.tendsto p |>.comp hup
          have hk := hK (insert p.1 (Set.range (fun n => (u n).1)))
            (Set.insert_nonempty _ _) huf.isCompact_insert_range l
          exact (hk.isClosed.mem_of_tendsto hup (Filter.Eventually.of_forall
            (fun n => ⟨Set.mem_insert_of_mem _ (Set.mem_range_self n), hu n⟩))).2
        refine ⟨hL, ?_⟩
        intro C hC l
        refine IsSeqClosed.isClosed (fun u s hu hus => ?_)
        choose b hbC hb using hu
        have hk := hK (insert s (Set.range u)) (Set.insert_nonempty _ _)
          hus.isCompact_insert_range l
        have hkC := hk.inter_right (hC.preimage continuous_snd)
        obtain ⟨p, hp, φ, hφ, hlim⟩ := hkC.tendsto_subseq
          (fun n => show (u n, b n) ∈ _ from
            ⟨⟨Set.mem_insert_of_mem _ (Set.mem_range_self n), hb n⟩, hbC n⟩)
        have heq : p.1 = s := tendsto_nhds_unique
          (continuous_fst.tendsto p |>.comp hlim) (hus.comp hφ.tendsto_atTop)
        exact ⟨p.2, hp.2, heq ▸ hp.1.2⟩
      have hCostLSC : LowerSemicontinuous (Function.uncurry (beliefCost f)) :=
        (hKTheory (beliefCost f) hW₁).1
      have hKMin : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ C : Set A, IsClosed C → C.Nonempty → ∀ z : Belief X,
          ∃ a ∈ C, ∀ b ∈ C, g z a ≤ g z b := by
        intro g hK C hC hCne z
        by_cases hall : ∀ a ∈ C, g z a = ⊤
        · obtain ⟨a, ha⟩ := hCne
          exact ⟨a, ha, fun b hb => by rw [hall b hb]; exact le_top⟩
        push_neg at hall
        obtain ⟨a, ha, hga⟩ := hall
        let l := (g z a).toNNReal
        have hl : g z a = (l : ℝ≥0∞) := (ENNReal.coe_toNNReal hga).symm
        let K : Set (Belief X × A) := {p | p.1 ∈ ({z} : Set (Belief X)) ∧
          g p.1 p.2 ≤ (l : ℝ≥0∞)} ∩ {p | p.2 ∈ C}
        have hk : IsCompact K := (hK {z} (Set.singleton_nonempty _) isCompact_singleton l).inter_right
          (hC.preimage continuous_snd)
        have hne : K.Nonempty := ⟨(z, a), ⟨⟨Set.mem_singleton _, hl.le⟩, ha⟩⟩
        obtain ⟨p, hp, hmin⟩ := ((hKTheory g hK).1.lowerSemicontinuousOn K).exists_isMinOn hne hk
        have hpz : p.1 = z := Set.mem_singleton_iff.mp hp.1.1
        refine ⟨p.2, hp.2, ?_⟩
        intro b hb
        by_cases hgb : g z b ≤ (l : ℝ≥0∞)
        · simpa [Function.uncurry, hpz] using hmin (a := (z, b)) ⟨⟨Set.mem_singleton _, hgb⟩, hb⟩
        · exact (hpz ▸ hp.1.2).trans (le_of_not_ge hgb)
      have hKValue : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ C : Set A, IsClosed C →
          LowerSemicontinuous (fun z => ⨅ a : C, g z a) := by
        intro g hK C hC
        rw [lowerSemicontinuous_iff_isClosed_preimage]
        intro l
        by_cases hl : l = ⊤
        · simp [hl]
        lift l to ℝ≥0 using hl
        have heq : {z : Belief X | (⨅ a : C, g z a) ≤ (l : ℝ≥0∞)} =
            {z | ∃ a ∈ C, g z a ≤ (l : ℝ≥0∞)} := by
          ext z
          constructor
          · intro hz
            by_cases hne : C.Nonempty
            · obtain ⟨a, ha, hmin⟩ := hKMin g hK C hC hne z
              exact ⟨a, ha, (le_iInf (fun b : C => hmin b b.2)).trans hz⟩
            · have hEmpty : IsEmpty C := ⟨fun a => hne ⟨a, a.2⟩⟩
              simp only [iInf_of_empty] at hz
              exact False.elim ((ENNReal.coe_lt_top (r := l)).not_ge hz)
          · rintro ⟨a, ha, hga⟩
            exact (iInf_le (fun b : C => g z b) ⟨a, ha⟩).trans hga
        rw [show (fun z => ⨅ a : C, g z a) ⁻¹' Set.Iic (l : ℝ≥0∞) =
          {z : Belief X | (⨅ a : C, g z a) ≤ (l : ℝ≥0∞)} from rfl, heq]
        exact (hKTheory g hK).2 C hC l
      have hSelect : ∀ F : Belief X → Set A,
          (∀ z, (F z).Nonempty) → (∀ z, IsCompact (F z)) →
          (∀ C : Set A, IsClosed C → MeasurableSet {z | (F z ∩ C).Nonempty}) →
          ∃ φ : Belief X → A, Measurable φ ∧ ∀ z, φ z ∈ F z := by
        intro F hne hcomp hhit
        letI : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
        let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
        have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
        let C : (n : ℕ) → (Fin n → ℕ) → Set A := fun n u =>
          ⋂ i : Fin n, Metric.closedBall (TopologicalSpace.denseSeq A (u i)) (r i)
        have hC (n) (u : Fin n → ℕ) : IsClosed (C n u) :=
          isClosed_iInter fun _ => Metric.isClosed_closedBall
        have hCEq (n) (u : Fin n → ℕ) (j : ℕ) :
            C (n + 1) (Fin.snoc u j) = C n u ∩ Metric.closedBall (TopologicalSpace.denseSeq A j) (r n) := by
          ext a
          simp only [C, Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ',
            Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]
        let V : ℕ → Type _ := fun n => {u : Belief X → Fin n → ℕ //
          Measurable u ∧ ∀ z, (F z ∩ C n (u z)).Nonempty}
        let next : (n : ℕ) → V n → V (n + 1) := fun n u => by
          have hex : ∀ z, ∃ j : ℕ,
              (F z ∩ (C n (u.val z) ∩ Metric.closedBall (TopologicalSpace.denseSeq A j) (r n))).Nonempty := by
            intro z
            obtain ⟨a, ha, hCa⟩ := u.property.2 z
            obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq A).exists_dist_lt a (hr n)
            exact ⟨j, a, ha, hCa, by simpa [Metric.mem_closedBall, dist_comm] using hj.le⟩
          have hm : ∀ j : ℕ, MeasurableSet {z |
              (F z ∩ (C n (u.val z) ∩ Metric.closedBall (TopologicalSpace.denseSeq A j) (r n))).Nonempty} := by
            intro j
            have heq : {z : Belief X |
                (F z ∩ (C n (u.val z) ∩ Metric.closedBall (TopologicalSpace.denseSeq A j) (r n))).Nonempty} =
                ⋃ v : Fin n → ℕ, {z | u.val z = v} ∩
                  {z | (F z ∩ (C n v ∩ Metric.closedBall (TopologicalSpace.denseSeq A j) (r n))).Nonempty} := by
              ext z
              simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
              constructor
              · intro hz; exact ⟨u.val z, rfl, hz⟩
              · rintro ⟨v, hv, hz⟩; simpa [hv] using hz
            rw [heq]
            exact MeasurableSet.iUnion fun v =>
              (measurableSet_eq_fun u.property.1 measurable_const).inter
                (hhit _ ((hC n v).inter Metric.isClosed_closedBall))
          have hfm : Measurable (fun z => Nat.find (hex z)) := measurable_find hex hm
          refine ⟨fun z => Fin.snoc (u.val z) (Nat.find (hex z)), ?_, ?_⟩
          · refine measurable_pi_lambda _ (fun i => ?_)
            refine Fin.lastCases ?_ (fun k => ?_) i
            · simpa using hfm
            · simpa [Function.comp_def] using (measurable_pi_apply k).comp u.property.1
          · intro z
            rw [hCEq n (u.val z) (Nat.find (hex z))]
            exact Nat.find_spec (hex z)
        let base : V 0 := ⟨fun _ i => i.elim0,
          measurable_pi_lambda _ (fun i => i.elim0), fun z => by simpa [C] using hne z⟩
        let v : (n : ℕ) → V n := Nat.rec base next
        have hvstep (n : ℕ) (z : Belief X) :
            ∃ j, (v (n + 1)).val z = Fin.snoc ((v n).val z) j := by
          dsimp [v, next]
          exact ⟨_, rfl⟩
        let K : Belief X → ℕ → Set A := fun z n => F z ∩ C n ((v n).val z)
        have hKdec (z) (n) : K z (n + 1) ⊆ K z n := by
          obtain ⟨j, hj⟩ := hvstep n z
          dsimp [K]
          rw [hj, hCEq n ((v n).val z) j]
          exact fun a ha => ⟨ha.1, ha.2.1⟩
        have hKne (z) : (⋂ n, K z n).Nonempty :=
          IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (K z)
            (hKdec z) (fun n => (v n).property.2 z)
            ((hcomp z).inter_right (hC 0 _))
            (fun n => (hcomp z).isClosed.inter (hC n _))
        choose φ hφ using hKne
        have hmem (z) : φ z ∈ F z := (Set.mem_iInter.mp (hφ z) 0).1
        let ψ : ℕ → Belief X → A := fun n z => TopologicalSpace.denseSeq A ((v (n + 1)).val z (Fin.last n))
        have hψ (n) : Measurable (ψ n) :=
          (measurable_of_countable (f := TopologicalSpace.denseSeq A)).comp
            ((measurable_pi_apply (Fin.last n)).comp (v (n + 1)).property.1)
        have hdist (n) (z) : dist (ψ n z) (φ z) ≤ r n := by
          have h := (Set.mem_iInter.mp (hφ z) (n + 1)).2
          dsimp [C] at h
          have hh := Set.mem_iInter.mp h (Fin.last n)
          simpa [ψ, Metric.mem_closedBall, dist_comm] using hh
        have hr0 : Tendsto r atTop (𝓝 0) := by
          simpa [r, Function.comp_def] using (tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
        refine ⟨φ, measurable_of_tendsto_metrizable hψ ?_, hmem⟩
        rw [tendsto_pi_nhds]
        intro z
        apply tendsto_iff_dist_tendsto_zero.mpr
        exact squeeze_zero (fun _ => dist_nonneg) (fun n => hdist n z) hr0
      have hKSelector : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          LowerSemicontinuous (fun z => ⨅ a, g z a) ∧
          (∃ φ : Belief X → A, Measurable φ ∧ ∀ z, g z (φ z) = ⨅ a, g z a) := by
        intro g hK
        let m : Belief X → ℝ≥0∞ := fun z => ⨅ a, g z a
        have hm : LowerSemicontinuous m := by
          simpa [m, iInf_subtype] using hKValue g hK Set.univ isClosed_univ
        have hmin : ∀ z, ∃ a, g z a = m z := by
          intro z
          obtain ⟨a, -, ha⟩ := hKMin g hK Set.univ isClosed_univ Set.univ_nonempty z
          exact ⟨a, le_antisymm (le_iInf (fun b => ha b (Set.mem_univ b))) (iInf_le _ a)⟩
        let a₀ : A := Classical.arbitrary A
        let F : Belief X → Set A := fun z => if m z = ⊤ then {a₀} else {a | g z a = m z}
        have hFne (z) : (F z).Nonempty := by
          dsimp [F]
          split_ifs
          · exact Set.singleton_nonempty _
          · obtain ⟨a, ha⟩ := hmin z; exact ⟨a, ha⟩
        have hFc (z) : IsCompact (F z) := by
          dsimp [F]
          split_ifs with hz
          · exact isCompact_singleton
          · have heq : {a : A | g z a = m z} =
                Prod.snd '' {p : Belief X × A | p.1 ∈ ({z} : Set (Belief X)) ∧
                  g p.1 p.2 ≤ (m z).toNNReal} := by
              ext a
              simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_singleton_iff]
              constructor
              · intro ha
                exact ⟨(z, a), ⟨rfl, by rw [ha, ENNReal.coe_toNNReal hz]⟩, rfl⟩
              · rintro ⟨⟨w, b⟩, ⟨hw, hg⟩, rfl⟩
                change w = z at hw
                subst w
                rw [ENNReal.coe_toNNReal hz] at hg
                exact le_antisymm hg (iInf_le _ b)
            rw [heq]
            exact (hK {z} (Set.singleton_nonempty _) isCompact_singleton _).image continuous_snd
        have hFhit (C : Set A) (hC : IsClosed C) :
            MeasurableSet {z | (F z ∩ C).Nonempty} := by
          let mC : Belief X → ℝ≥0∞ := fun z => ⨅ a : C, g z a
          have hmC : Measurable mC := (hKValue g hK C hC).measurable
          have heq : {z | (F z ∩ C).Nonempty} =
              ({z | m z = ⊤} ∩ {z : Belief X | a₀ ∈ C}) ∪
              ({z | m z ≠ ⊤} ∩ {z | mC z = m z}) := by
            ext z
            by_cases hz : m z = ⊤
            · simp [F, hz, Set.inter_nonempty]
            · simp only [F, hz, if_false, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
                false_and, not_false_eq_true, true_and, false_or]
              constructor
              · rintro ⟨a, ha, hCa⟩
                refine ⟨hz, ?_⟩
                exact le_antisymm ((iInf_le (fun b : C => g z b) ⟨a, hCa⟩).trans ha.le)
                  (le_iInf (fun b : C => iInf_le (g z) b))
              · rintro ⟨_, heq⟩
                have hCne : C.Nonempty := by
                  by_contra h
                  haveI : IsEmpty C := ⟨fun a => h ⟨a, a.2⟩⟩
                  have hh : mC z = ⊤ := by simp [mC]
                  exact hz (heq.symm.trans hh)
                obtain ⟨a, ha, hga⟩ := hKMin g hK C hC hCne z
                have hval : g z a = mC z := le_antisymm
                  (le_iInf (fun b : C => hga b b.2)) (iInf_le (fun b : C => g z b) ⟨a, ha⟩)
                exact ⟨a, hval.trans heq, ha⟩
          rw [heq]
          exact ((measurableSet_eq_fun hm.measurable measurable_const).inter
            (MeasurableSet.const _)).union
              ((measurableSet_eq_fun hm.measurable measurable_const).compl.inter
                (measurableSet_eq_fun hmC hm.measurable))
        obtain ⟨φ, hφm, hφ⟩ := hSelect F hFne hFc hFhit
        refine ⟨hm, φ, hφm, fun z => ?_⟩
        by_cases hz : m z = ⊤
        · change g z (φ z) = m z
          apply le_antisymm _ (iInf_le (g z) (φ z))
          change g z (φ z) ≤ m z
          rw [hz]
          exact le_top
        · simpa [F, hz] using hφ z
      have hLayer : ∀ (μ : ProbabilityMeasure (Belief X)) (g : Belief X → ℝ≥0∞),
          Measurable g →
          ∫⁻ x, g x ∂(μ : Measure (Belief X)) =
            ∫⁻ t : ℝ in Set.Ioi 0, (μ : Measure (Belief X)) {x | ENNReal.ofReal t < g x} := by
        intro μ g hg
        let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
        let F : Belief X × ℝ → ℝ≥0∞ :=
          {p | ENNReal.ofReal p.2 < g p.1}.indicator 1
        have hset : MeasurableSet {p : Belief X × ℝ | ENNReal.ofReal p.2 < g p.1} :=
          measurableSet_lt measurable_snd.ennreal_ofReal (hg.comp measurable_fst)
        have hF : Measurable F := measurable_one.indicator hset
        have hsec (t : ℝ) : MeasurableSet {x : Belief X | ENNReal.ofReal t < g x} :=
          measurableSet_lt measurable_const hg
        have htsec (x : Belief X) : MeasurableSet {t : ℝ | ENNReal.ofReal t < g x} :=
          measurableSet_lt measurable_id.ennreal_ofReal measurable_const
        have hx (x : Belief X) : ∫⁻ t, F (x, t) ∂ν = g x := by
          change ∫⁻ t, ({t : ℝ | ENNReal.ofReal t < g x}.indicator 1) t ∂ν = g x
          rw [lintegral_indicator_one (htsec x), Measure.restrict_apply (htsec x)]
          by_cases htop : g x = ⊤
          · simp [htop, ν, Real.volume_Ioi]
          · have heq : {t : ℝ | ENNReal.ofReal t < g x} ∩ Set.Ioi 0 = Set.Ioo 0 (g x).toReal := by
              ext t
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le htop).mp h1⟩
              · rintro ⟨h1, h2⟩
                exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le htop).mpr h2, h1⟩
            rw [heq, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal htop]
        calc
          ∫⁻ x, g x ∂(μ : Measure (Belief X)) =
              ∫⁻ x, ∫⁻ t, F (x, t) ∂ν ∂(μ : Measure (Belief X)) :=
            lintegral_congr fun x => (hx x).symm
          _ = ∫⁻ t, ∫⁻ x, F (x, t) ∂(μ : Measure (Belief X)) ∂ν :=
            lintegral_lintegral_swap hF.aemeasurable
          _ = ∫⁻ t : ℝ in Set.Ioi 0, (μ : Measure (Belief X)) {x | ENNReal.ofReal t < g x} := by
            apply lintegral_congr
            intro t
            exact lintegral_indicator_one (hsec t)
      have hFatouWeak : ∀ (g : Belief X → ℝ≥0∞), LowerSemicontinuous g →
          ∀ (μ : ProbabilityMeasure (Belief X)) (μs : ℕ → ProbabilityMeasure (Belief X)),
          Tendsto μs atTop (𝓝 μ) →
          ∫⁻ x, g x ∂(μ : Measure (Belief X)) ≤
            liminf (fun n => ∫⁻ x, g x ∂(μs n : Measure (Belief X))) atTop := by
        intro g hg μ μs hμs
        rw [hLayer μ g hg.measurable]
        simp_rw [hLayer _ g hg.measurable]
        calc
          _ ≤ ∫⁻ t : ℝ in Set.Ioi 0,
              liminf (fun n => (μs n : Measure (Belief X)) {x | ENNReal.ofReal t < g x}) atTop := by
            exact lintegral_mono fun t => ProbabilityMeasure.le_liminf_measure_open_of_tendsto
              hμs (hg.isOpen_preimage (ENNReal.ofReal t))
          _ ≤ _ := by
            exact lintegral_liminf_le fun n =>
              (Antitone.measurable (fun s t hst => measure_mono
                (fun x hx => (ENNReal.ofReal_le_ofReal hst).trans_lt hx)))
      have hHm : ∀ (z : ProbabilityMeasure X) (a : A),
          @Measurable Y (ProbabilityMeasure X) _ (borel (ProbabilityMeasure X)) (H z a) := by
        intro z a
        letI : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
        exact hH.measurable_joint_borel.comp (measurable_prodMk_left (x := (z, a)))
      have hT : ∀ g : ProbabilityMeasure X → ℝ≥0∞,
          @Measurable _ _ (borel (ProbabilityMeasure X)) _ g → ∀ (z : ProbabilityMeasure X) (a : A),
          ∫⁻ s, g s ∂(beliefTransition P Q H z a) =
            ∫⁻ x, ∫⁻ x', ∫⁻ y, g (H z a y) ∂(Q (a, x')) ∂(P (x, a)) ∂(z : Measure X) := by
        intro g hg z a
        letI : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
        have hgH : Measurable (fun y => g (H z a y)) := hg.comp (hHm z a)
        unfold beliefTransition
        rw [lintegral_map hg (hHm z a)]
        unfold obsLaw
        rw [ProbabilityMeasure.toMeasure_map, lintegral_map hgH measurable_snd]
        unfold jointLaw
        simp only [ProbabilityMeasure.coe_mk]
        rw [Measure.lintegral_compProd (f := fun p : X × Y => g (H z a p.2)) (hgH.comp measurable_snd)]
        rw [Measure.lintegral_bind (Kernel.aemeasurable _)]
        · simp only [Kernel.comap_apply]
        · exact (Measurable.lintegral_kernel (κ := Q.comap (fun x' => (a, x')) measurable_prodMk_left)
            hgH).aemeasurable
      have hExp : ∀ v : Belief X → EReal, Measurable v → ∀ (z : ProbabilityMeasure X) (a : A),
          expandedRHS P Q H lower f α v z a = bellmanRHS P Q H lower f α v z a := by
        intro v hv z a
        unfold expandedRHS bellmanRHS lintegralE
        have h1 := hT (fun s => (v s).toENNReal) hv.ereal_toENNReal z a
        have h2 := hT (fun s => (-(v s)).toENNReal) hv.neg.ereal_toENNReal z a
        unfold beliefCost Belief.toPM
        rw [← h1, ← h2]
        rfl
      have hGiry : @Measurable (ProbabilityMeasure X) (Measure X) (borel (ProbabilityMeasure X)) _
          (fun z => (z : Measure X)) := by
        letI : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
        haveI : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
        refine Measurable.measure_of_isPiSystem (S := {s : Set X | IsOpen s})
          (BorelSpace.measurable_eq.trans rfl) isPiSystem_isOpen ?_ ?_
        · intro G hG
          have hl : LowerSemicontinuous (fun z : ProbabilityMeasure X => (z : Measure X) G) := by
            rw [lowerSemicontinuous_iff_le_liminf]
            intro z
            exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := 𝓝 z)
              (μs := fun w => w) tendsto_id hG
          exact hl.measurable
        · simp only [measure_univ]
          exact measurable_const
      let κz : Kernel (Belief X × A) X :=
        ⟨fun p => ((Belief.toPM p.1 : ProbabilityMeasure X) : Measure X), hGiry.comp measurable_fst⟩
      haveI : IsMarkovKernel κz := ⟨fun p => by
        change IsProbabilityMeasure ((Belief.toPM p.1 : ProbabilityMeasure X) : Measure X)
        infer_instance⟩
      have hBCm : Measurable (fun p : Belief X × A => beliefCost f p.1 p.2) := by
        have := Measurable.lintegral_kernel_prod_right' (κ := κz)
          (f := fun q : (Belief X × A) × X => f q.2 q.1.2)
          (hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        exact this
      have hTm : ∀ g : Belief X → ℝ≥0∞, Measurable g →
          Measurable (fun p : Belief X × A => ∫⁻ s, g s ∂(beliefTransition P Q H p.1 p.2)) := by
        intro g hg
        have hJ : Measurable (fun r : ((Belief X × A) × X) × Y => g (H r.1.1.1 r.1.1.2 r.2)) :=
          hg.comp (hH.measurable_joint_borel.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        have hF1 : Measurable (fun q : (Belief X × A) × X => ∫⁻ y, g (H q.1.1 q.1.2 y) ∂(Q (q.1.2, q.2))) :=
          Measurable.lintegral_kernel_prod_right' (κ := Q.comap (fun q : (Belief X × A) × X => (q.1.2, q.2))
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
            (f := fun r : ((Belief X × A) × X) × Y => g (H r.1.1.1 r.1.1.2 r.2)) hJ
        have hF2 : Measurable (fun q : (Belief X × A) × X =>
            ∫⁻ x', ∫⁻ y, g (H q.1.1 q.1.2 y) ∂(Q (q.1.2, x')) ∂(P (q.2, q.1.2))) :=
          Measurable.lintegral_kernel_prod_right' (κ := P.comap (fun q : (Belief X × A) × X => (q.2, q.1.2))
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
            (f := fun r : ((Belief X × A) × X) × X => ∫⁻ y, g (H r.1.1.1 r.1.1.2 y) ∂(Q (r.1.1.2, r.2)))
            (hF1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        have hF3 := Measurable.lintegral_kernel_prod_right' (κ := κz) hF2
        convert hF3 using 1
        funext p
        exact hT g hg p.1 p.2
      have hRHSm : ∀ v : Belief X → EReal, Measurable v →
          Measurable (fun p : Belief X × A => bellmanRHS P Q H lower f α v p.1 p.2) := by
        intro v hv
        unfold bellmanRHS lintegralE
        have hp := hTm _ hv.ereal_toENNReal
        have hn := hTm _ ((continuous_neg (G := EReal)).measurable.comp hv).ereal_toENNReal
        simp_rw [sub_eq_add_neg]
        exact (measurable_const.add (measurable_coe_ennreal_ereal.comp hBCm)).add
          (measurable_const.mul ((measurable_coe_ennreal_ereal.comp hp).add
            ((continuous_neg (G := EReal)).measurable.comp (measurable_coe_ennreal_ereal.comp hn))))
      have hqm : Measurable (fun p : Belief X × A =>
          (beliefTransition P Q H p.1 p.2 : Measure (Belief X))) := by
        refine Measure.measurable_of_measurable_coe _ (fun D hD => ?_)
        have h := hTm (D.indicator 1) (measurable_one.indicator hD)
        simp only [lintegral_indicator_one hD] at h
        exact h
      have hqP : ∀ p : Belief X × A,
          IsProbabilityMeasure (beliefTransition P Q H p.1 p.2 : Measure (Belief X)) := by
        intro p
        letI : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
        unfold beliefTransition
        exact Measure.isProbabilityMeasure_map (hHm p.1 p.2).aemeasurable
      have hq : ∀ p : Belief X × A,
          (COMDP P Q H lower f).q p = beliefTransition P Q H p.1 p.2 := by
        intro p
        show comdpKernel P Q H p = _
        unfold comdpKernel
        rw [dif_pos ⟨hqm, hqP⟩]
        rfl
      have hqCont : Continuous (kernelPM (COMDP P Q H lower f).q) := by
        apply continuous_iff_seqContinuous.mpr
        intro ps p hps
        apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
        intro g
        change Tendsto (fun n => ∫ s, g s ∂((COMDP P Q H lower f).q (ps n))) atTop
          (𝓝 (∫ s, g s ∂((COMDP P Q H lower f).q p)))
        simp_rw [hq]
        exact hW₂ p.1 p.2 (fun n => (ps n).1) (fun n => (ps n).2)
            (continuous_fst.tendsto p |>.comp hps) (continuous_snd.tendsto p |>.comp hps) g
      have hQLSC : ∀ v : Belief X → ℝ≥0∞, LowerSemicontinuous v →
          LowerSemicontinuous (fun p : Belief X × A => ∫⁻ s, v s ∂((COMDP P Q H lower f).q p)) := by
        intro v hv
        rw [lowerSemicontinuous_iff_isClosed_preimage]
        intro l
        refine IsSeqClosed.isClosed fun u p hu hup => ?_
        have hfat := hFatouWeak v hv (kernelPM (COMDP P Q H lower f).q p)
          (fun n => kernelPM (COMDP P Q H lower f).q (u n)) (hqCont.tendsto p |>.comp hup)
        apply hfat.trans
        calc
          liminf (fun n => ∫⁻ s, v s ∂((COMDP P Q H lower f).q (u n))) atTop ≤
              liminf (fun _ : ℕ => l) atTop :=
            liminf_le_liminf (Filter.Eventually.of_forall hu)
          _ = l := by simp
      let M := COMDP P Q H lower f
      let β : ℝ≥0∞ := ENNReal.ofReal α
      let B : (Belief X → A → ℝ≥0∞) → (Belief X → ℝ≥0∞) → Belief X → A → ℝ≥0∞ :=
        fun g v z a => g z a + β * ∫⁻ s, v s ∂(M.q (z, a))
      have hBmono (g : Belief X → A → ℝ≥0∞) {v w : Belief X → ℝ≥0∞}
          (hvw : v ≤ w) : B g v ≤ B g w := by
        intro z a
        exact add_le_add le_rfl (mul_le_mul_right (lintegral_mono hvw) β)
      have hBK : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ v : Belief X → ℝ≥0∞, LowerSemicontinuous v → KInfCompact (B g v) := by
        intro g hg v hv
        have hblsc : LowerSemicontinuous (Function.uncurry (B g v)) :=
          (hKTheory g hg).1.add
            ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
              (hQLSC v hv) (fun _ _ h => mul_le_mul_right h β))
        intro K hKne hK l
        have heq : {p : Belief X × A | p.1 ∈ K ∧ B g v p.1 p.2 ≤ (l : ℝ≥0∞)} =
            {p | p.1 ∈ K ∧ g p.1 p.2 ≤ (l : ℝ≥0∞)} ∩
              (Function.uncurry (B g v)) ⁻¹' Set.Iic (l : ℝ≥0∞) := by
          ext p
          simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
          constructor
          · intro h
            exact ⟨⟨h.1, le_trans (le_add_of_nonneg_right (zero_le)) h.2⟩, h.2⟩
          · exact fun h => ⟨h.1.1, h.2⟩
        rw [heq]
        exact (hg K hKne hK l).inter_right (hblsc.isClosed_preimage _)
      have hKSub : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ z : Belief X, ∀ l : ℝ≥0, IsCompact {a | g z a ≤ (l : ℝ≥0∞)} := by
        intro g hg z l
        have heq : {a | g z a ≤ (l : ℝ≥0∞)} =
            Prod.snd '' {p : Belief X × A | p.1 ∈ ({z} : Set (Belief X)) ∧
              g p.1 p.2 ≤ (l : ℝ≥0∞)} := by
          ext a
          constructor
          · intro ha; exact ⟨(z, a), ⟨Set.mem_singleton _, ha⟩, rfl⟩
          · rintro ⟨⟨w, b⟩, ⟨hw, hb⟩, rfl⟩
            have hwz : w = z := Set.mem_singleton_iff.mp hw
            simpa [hwz] using hb
        rw [heq]
        exact (hg {z} (Set.singleton_nonempty _) isCompact_singleton l).image continuous_snd
      let V : (Belief X → A → ℝ≥0∞) → ℕ → Belief X → ℝ≥0∞ :=
        fun g => Nat.rec (fun _ => 0) (fun _ v z => ⨅ a, B g v z a)
      let W : (Belief X → A → ℝ≥0∞) → Belief X → ℝ≥0∞ := fun g z => ⨆ n, V g n z
      have hVlsc : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ n, LowerSemicontinuous (V g n) := by
        intro g hg n
        induction n with
        | zero => exact lowerSemicontinuous_const
        | succ n ih => exact (hKSelector (B g (V g n)) (hBK g hg (V g n) ih)).1
      have hVmono (g : Belief X → A → ℝ≥0∞) : Monotone (V g) := by
        apply monotone_nat_of_le_succ
        intro n
        induction n with
        | zero => exact fun _ => zero_le
        | succ n ih =>
          intro z
          exact iInf_mono (fun a => hBmono g ih z a)
      have hVsel : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ n, ∃ φ : Belief X → A, Measurable φ ∧ ∀ z, B g (V g n) z (φ z) = V g (n + 1) z := by
        intro g hg n
        exact (hKSelector (B g (V g n)) (hBK g hg _ (hVlsc g hg n))).2
      have hWlsc : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g → LowerSemicontinuous (W g) := by
        intro g hg
        exact lowerSemicontinuous_iSup (hVlsc g hg)
      have hBW : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ z a, B g (W g) z a = ⨆ n, B g (V g n) z a := by
        intro g hg z a
        dsimp [B, W]
        rw [lintegral_iSup (fun n => (hVlsc g hg n).measurable)
          (fun n m h x => hVmono g h x), ENNReal.mul_iSup, ENNReal.add_iSup]
      have hWbell : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ z, W g z = ⨅ a, B g (W g) z a := by
        intro g hg z
        have hle : W g z ≤ ⨅ a, B g (W g) z a := by
          apply iSup_le
          intro n
          cases n with
          | zero => exact zero_le
          | succ n =>
            exact iInf_mono (fun a => hBmono g (fun w => le_iSup (fun n => V g n w) n) z a)
        apply le_antisymm hle
        by_cases htop : W g z = ⊤
        · rw [htop]; exact le_top
        let K : ℕ → Set A := fun n => {a | B g (V g n) z a ≤ W g z}
        have hkcompact (n) : IsCompact (K n) := by
          convert hKSub (B g (V g n)) (hBK g hg _ (hVlsc g hg n)) z (W g z).toNNReal using 1
          rw [ENNReal.coe_toNNReal htop]
        have hkne (n) : (K n).Nonempty := by
          obtain ⟨φ, -, hφ⟩ := hVsel g hg n
          exact ⟨φ z, (hφ z).le.trans (le_iSup (fun n => V g n z) (n + 1))⟩
        have hkdec (n) : K (n + 1) ⊆ K n := fun a ha =>
          (hBmono g (hVmono g (Nat.le_succ n)) z a).trans ha
        obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
          hkdec hkne (hkcompact 0) (fun n => (hkcompact n).isClosed)
        apply (iInf_le (fun a => B g (W g) z a) a).trans
        rw [hBW g hg]
        exact iSup_le fun n => Set.mem_iInter.mp ha n
      have hPathInit : ∀ (π : Policy (Belief X) A) (z : Belief X)
          (k : Belief X × A → ℝ≥0∞), Measurable k →
          ∫⁻ ω, k (ω 0) ∂(pathMeasure M π z) =
            ∫⁻ a, k (z, a) ∂(π.rule 0 (fun j => j.elim0, z)) := by
        intro π z k hk
        let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => Belief X × A)
        have hres : (pathMeasure M π z).map (Preorder.frestrictLe 0) =
            (initMeasure π z).map e.symm := by
          unfold pathMeasure Kernel.trajMeasure
          rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
            Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
        have h0 : (pathMeasure M π z).map (fun ω => ω 0) = initMeasure π z := by
          calc
            _ = ((pathMeasure M π z).map (Preorder.frestrictLe 0)).map e := by
              rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0)]
              rfl
            _ = ((initMeasure π z).map e.symm).map e := by rw [hres]
            _ = initMeasure π z := by
              rw [Measure.map_map e.measurable e.symm.measurable]
              exact Measure.map_id
        rw [← lintegral_map hk (measurable_pi_apply 0), h0]
        exact lintegral_map hk measurable_prodMk_left
      have hPathNext : ∀ (π : Policy (Belief X) A) (z : Belief X) (t : ℕ)
          (k : Belief X × A → ℝ≥0∞), Measurable k →
          ∫⁻ ω, k (ω (t + 1)) ∂(pathMeasure M π z) =
            ∫⁻ ω, ∫⁻ p, k p ∂(stepKernel M π t (Preorder.frestrictLe t ω))
              ∂(pathMeasure M π z) := by
        intro π z t k hk
        haveI : IsProbabilityMeasure (initMeasure π z) := by
          unfold initMeasure
          exact Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
        have h := congrArg
          (fun ν : Measure ((Π _ : Finset.Iic t, Belief X × A) × (Belief X × A)) =>
            ∫⁻ p, k p.2 ∂ν)
          (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ : ℕ => Belief X × A)
            (μ₀ := initMeasure π z) (κ := stepKernel M π) (a := t))
        rw [Measure.lintegral_compProd (f := fun p : (Π _ : Finset.Iic t, Belief X × A) × (Belief X × A) => k p.2)
          (by exact hk.comp measurable_snd)] at h
        rw [lintegral_map
          (f := fun p : (Π _ : Finset.Iic t, Belief X × A) × (Belief X × A) => k p.2)
          (g := fun ω : ℕ → Belief X × A => (Preorder.frestrictLe t ω, ω (t + 1)))
          (by exact hk.comp measurable_snd) (by fun_prop)] at h
        rw [lintegral_map
          (f := fun a : Π _ : Finset.Iic t, Belief X × A => ∫⁻ p, k p ∂(stepKernel M π t a))
          (g := fun ω : ℕ → Belief X × A => Preorder.frestrictLe t ω)
          (Measurable.lintegral_kernel hk) (by fun_prop)] at h
        exact h.symm
      have hPathStateNext : ∀ (π : Policy (Belief X) A) (z : Belief X) (t : ℕ)
          (v : Belief X → ℝ≥0∞), Measurable v →
          ∫⁻ ω, v (ω (t + 1)).1 ∂(pathMeasure M π z) =
            ∫⁻ ω, ∫⁻ s, v s ∂(M.q (ω t)) ∂(pathMeasure M π z) := by
        intro π z t v hv
        rw [hPathNext π z t (fun p => v p.1) (hv.comp measurable_fst)]
        apply lintegral_congr
        intro ω
        unfold stepKernel
        set_option backward.isDefEq.respectTransparency false in
          rw [Kernel.lintegral_compProd _ _ _ (by exact hv.comp measurable_fst)]
        simp only [Kernel.comap_apply, lintegral_const, measure_univ, mul_one]
        rfl
      have hPathInitialState : ∀ (π : Policy (Belief X) A) (z : Belief X)
          (v : Belief X → ℝ≥0∞), Measurable v →
          ∫⁻ ω, v (ω 0).1 ∂(pathMeasure M π z) = v z := by
        intro π z v hv
        rw [hPathInit π z (fun p => v p.1) (hv.comp measurable_fst)]
        simp
      have hPathAction : ∀ (φ : ℕ → Belief X → A) (hφ : ∀ t, Measurable (φ t))
          (z : Belief X) (t : ℕ) (k : Belief X × A → ℝ≥0∞), Measurable k →
          ∫⁻ ω, k (ω t) ∂(pathMeasure M (markovPolicy φ hφ) z) =
            ∫⁻ ω, k ((ω t).1, φ t (ω t).1) ∂(pathMeasure M (markovPolicy φ hφ) z) := by
        intro φ hφ z t k hk
        have hkm (t) : Measurable (fun p : Belief X × A => k (p.1, φ t p.1)) :=
          hk.comp (measurable_fst.prodMk ((hφ t).comp measurable_fst))
        cases t with
        | zero =>
          rw [hPathInit _ z k hk, hPathInit _ z _ (hkm 0)]
          simp [markovPolicy]
        | succ t =>
          rw [hPathNext _ z t k hk, hPathNext _ z t _ (hkm (t + 1))]
          apply lintegral_congr
          intro ω
          unfold stepKernel
          set_option backward.isDefEq.respectTransparency false in
            rw [Kernel.lintegral_compProd _ _ _ hk,
              Kernel.lintegral_compProd _ _ _ (hkm (t + 1))]
          simp [Kernel.comap_apply, markovPolicy]
      let E : Policy (Belief X) A → Belief X → ℕ → (Belief X → ℝ≥0∞) → ℝ≥0∞ :=
        fun π z t v => β ^ t * ∫⁻ ω, v (ω t).1 ∂(pathMeasure M π z)
      let G : (Belief X → A → ℝ≥0∞) → Policy (Belief X) A → Belief X → ℕ → ℝ≥0∞ :=
        fun g π z t => β ^ t * ∫⁻ ω, g (ω t).1 (ω t).2 ∂(pathMeasure M π z)
      let N : (Belief X → A → ℝ≥0∞) → Policy (Belief X) A → ℕ → Belief X → ℝ≥0∞ :=
        fun g π T z => ∑ t ∈ Finset.range T, G g π z t
      let D : (Belief X → A → ℝ≥0∞) → Policy (Belief X) A → Belief X → ℝ≥0∞ :=
        fun g π z => ∑' t, G g π z t
      have hBm : ∀ (g : Belief X → A → ℝ≥0∞), Measurable (Function.uncurry g) →
          ∀ v, Measurable v → Measurable (Function.uncurry (B g v)) := by
        intro g hg v hv
        exact hg.add (measurable_const.mul (Measurable.lintegral_kernel hv))
      have hStepFormula : ∀ (g : Belief X → A → ℝ≥0∞), Measurable (Function.uncurry g) →
          ∀ (v : Belief X → ℝ≥0∞), Measurable v → ∀ π z t,
          β ^ t * (∫⁻ ω, B g v (ω t).1 (ω t).2 ∂(pathMeasure M π z)) =
            G g π z t + E π z (t + 1) v := by
        intro g hg v hv π z t
        have hm : Measurable (fun ω : ℕ → Belief X × A => g (ω t).1 (ω t).2) :=
          hg.comp (measurable_pi_apply t)
        have hqv : Measurable (fun ω : ℕ → Belief X × A => ∫⁻ s, v s ∂(M.q (ω t))) :=
          (Measurable.lintegral_kernel hv).comp (measurable_pi_apply t)
        dsimp [B, G, E]
        set_option backward.isDefEq.respectTransparency false in
          rw [lintegral_add_aux (g := fun ω : ℕ → Belief X × A => β * ∫⁻ s, v s ∂(M.q (ω t))) hm (by exact measurable_const.mul hqv),
          lintegral_const_mul _ hqv, mul_add, ← mul_assoc, ← pow_succ,
          ← hPathStateNext π z t v hv]
      have hStepLower : ∀ (g : Belief X → A → ℝ≥0∞), Measurable (Function.uncurry g) →
          ∀ v w : Belief X → ℝ≥0∞, Measurable w →
          (∀ z a, v z ≤ B g w z a) → ∀ π z t,
          E π z t v ≤ G g π z t + E π z (t + 1) w := by
        intro g hg v w hw hb π z t
        calc
          _ ≤ β ^ t * (∫⁻ ω, B g w (ω t).1 (ω t).2 ∂(pathMeasure M π z)) :=
            mul_le_mul_right (lintegral_mono (fun ω => hb _ _)) _
          _ = _ := hStepFormula g hg w hw π z t
      have hStepEqual : ∀ (g : Belief X → A → ℝ≥0∞), Measurable (Function.uncurry g) →
          ∀ (φ : ℕ → Belief X → A) (hφ : ∀ t, Measurable (φ t)),
          ∀ v w : Belief X → ℝ≥0∞, Measurable w → ∀ z t,
          (∀ s, B g w s (φ t s) = v s) →
          E (markovPolicy φ hφ) z t v =
            G g (markovPolicy φ hφ) z t + E (markovPolicy φ hφ) z (t + 1) w := by
        intro g hg φ hφ v w hw z t hb
        calc
          _ = β ^ t * (∫⁻ ω, B g w (ω t).1 (φ t (ω t).1)
              ∂(pathMeasure M (markovPolicy φ hφ) z)) := by simp only [E, hb]
          _ = β ^ t * (∫⁻ ω, B g w (ω t).1 (ω t).2
              ∂(pathMeasure M (markovPolicy φ hφ) z)) := by
            exact congrArg (fun u : ℝ≥0∞ => β ^ t * u)
              (by simpa [Function.uncurry] using (hPathAction φ hφ z t
                (Function.uncurry (B g w)) (hBm g hg w hw)).symm)
          _ = _ := hStepFormula g hg w hw _ z t
      have hVlower : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ π z n t, E π z t (V g n) ≤
            ∑ k ∈ Finset.range n, G g π z (t + k) := by
        intro g hg π z n
        induction n with
        | zero => intro t; simp [E, V]
        | succ n ih =>
          intro t
          calc
            _ ≤ G g π z t + E π z (t + 1) (V g n) :=
              hStepLower g (hKTheory g hg).1.measurable _ _ (hVlsc g hg n).measurable
                (fun s a => iInf_le _ a) π z t
            _ ≤ G g π z t + ∑ k ∈ Finset.range n, G g π z (t + 1 + k) :=
              add_le_add le_rfl (ih (t + 1))
            _ = _ := by simp [Finset.sum_range_succ', Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, add_comm]
      have hVverify : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g → ∀ T,
          ∀ (φ : ℕ → Belief X → A) (hφ : ∀ t, Measurable (φ t)),
          (∀ t, t < T → ∀ z, B g (V g (T - 1 - t)) z (φ t z) = V g (T - t) z) →
          ∀ z, N g (markovPolicy φ hφ) T z = V g T z := by
        intro g hg T φ hφ hb z
        have heq : ∀ n t, t + n = T →
            E (markovPolicy φ hφ) z t (V g n) =
              ∑ k ∈ Finset.range n, G g (markovPolicy φ hφ) z (t + k) := by
          intro n
          induction n with
          | zero => intro t ht; simp [E, V]
          | succ n ih =>
            intro t ht
            have htT : t < T := by omega
            have h1 : T - 1 - t = n := by omega
            have h2 : T - t = n + 1 := by omega
            calc
              _ = G g (markovPolicy φ hφ) z t + E (markovPolicy φ hφ) z (t + 1) (V g n) :=
                hStepEqual g (hKTheory g hg).1.measurable φ hφ _ _ (hVlsc g hg n).measurable z t
                  (fun s => by simpa [h1, h2] using hb t htT s)
              _ = G g (markovPolicy φ hφ) z t +
                  ∑ k ∈ Finset.range n, G g (markovPolicy φ hφ) z (t + 1 + k) := by
                rw [ih (t + 1) (by omega)]
              _ = _ := by simp [Finset.sum_range_succ', Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, add_comm]
        have h := heq T 0 (by omega)
        simpa [E, N, hPathInitialState _ z _ (hVlsc g hg T).measurable] using h.symm
      have hVexists : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g → ∀ T,
          ∃ (φ : ℕ → Belief X → A) (hφ : ∀ t, Measurable (φ t)),
          ∀ z, N g (markovPolicy φ hφ) T z = V g T z := by
        intro g hg T
        choose ψ hψm hψ using hVsel g hg
        let φ := fun t => ψ (T - 1 - t)
        have hφm : ∀ t, Measurable (φ t) := fun t => hψm _
        refine ⟨φ, hφm, hVverify g hg T φ hφm ?_⟩
        intro t ht z
        have h : T - 1 - t + 1 = T - t := by omega
        simpa [φ, h] using hψ (T - 1 - t) z
      have hVopt : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ T z, V g T z = ⨅ π : Policy (Belief X) A, N g π T z := by
        intro g hg T z
        apply le_antisymm
        · apply le_iInf
          intro π
          have h := hVlower g hg π z T 0
          simpa [E, N, hPathInitialState π z _ (hVlsc g hg T).measurable] using h
        · obtain ⟨φ, hφm, hφ⟩ := hVexists g hg T
          exact (iInf_le (fun π => N g π T z) (markovPolicy φ hφm)).trans_eq (hφ z)
      have hNleD (g) (π : Policy (Belief X) A) (T) (z : Belief X) : N g π T z ≤ D g π z :=
        ENNReal.sum_le_tsum (Finset.range T)
      have hDsup (g) (π : Policy (Belief X) A) (z : Belief X) :
          D g π z = ⨆ T, N g π T z := ENNReal.tsum_eq_iSup_nat
      have hWlower : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ π z, W g z ≤ D g π z := by
        intro g hg π z
        apply iSup_le
        intro T
        exact (le_iInf_iff.mp (hVopt g hg T z).le π).trans (hNleD g π T z)
      have hWupper : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ (φ : ℕ → Belief X → A) (hφ : ∀ t, Measurable (φ t)),
          (∀ t z, B g (W g) z (φ t z) = W g z) →
          ∀ z, D g (markovPolicy φ hφ) z = W g z := by
        intro g hg φ hφ hb z
        have heq (t) : E (markovPolicy φ hφ) z t (W g) =
            G g (markovPolicy φ hφ) z t + E (markovPolicy φ hφ) z (t + 1) (W g) :=
          hStepEqual g (hKTheory g hg).1.measurable φ hφ _ _ (hWlsc g hg).measurable z t (hb t)
        have hsum : ∀ n t, (∑ k ∈ Finset.range n, G g (markovPolicy φ hφ) z (t + k)) ≤
            E (markovPolicy φ hφ) z t (W g) := by
          intro n
          induction n with
          | zero => intro t; simpa using (zero_le : (0 : ℝ≥0∞) ≤ E _ _ _ _)
          | succ n ih =>
            intro t
            calc
              _ = G g (markovPolicy φ hφ) z t +
                  ∑ k ∈ Finset.range n, G g (markovPolicy φ hφ) z (t + 1 + k) := by
                simp [Finset.sum_range_succ', Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, add_comm]
              _ ≤ G g (markovPolicy φ hφ) z t + E (markovPolicy φ hφ) z (t + 1) (W g) :=
                add_le_add le_rfl (ih (t + 1))
              _ = _ := (heq t).symm
        apply le_antisymm _ (hWlower g hg _ z)
        rw [hDsup]
        apply iSup_le
        intro T
        simpa [N, E, hPathInitialState _ z _ (hWlsc g hg).measurable] using hsum T 0
      have hWexists : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∃ (φ : Belief X → A) (hφ : Measurable φ),
          ∀ z, D g (Policy.ofStationary φ hφ) z = W g z := by
        intro g hg
        obtain ⟨φ, hφm, hφ⟩ := (hKSelector (B g (W g)) (hBK g hg _ (hWlsc g hg))).2
        refine ⟨φ, hφm, ?_⟩
        exact hWupper g hg (fun _ => φ) (fun _ => hφm)
          (fun _ z => (hφ z).trans (hWbell g hg z).symm)
      have hWfirst : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ (φ : ℕ → Belief X → A) (hφ : ∀ t, Measurable (φ t)), ∀ z,
          B g (W g) z (φ 0 z) ≤ D g (markovPolicy φ hφ) z := by
        intro g hg φ hφ z
        rw [hBW g hg]
        apply iSup_le
        intro n
        have hinit : β ^ 0 * (∫⁻ ω, B g (V g n) (ω 0).1 (ω 0).2
            ∂(pathMeasure M (markovPolicy φ hφ) z)) = B g (V g n) z (φ 0 z) := by
          rw [hPathInit _ z (fun p => B g (V g n) p.1 p.2)
            (by exact hBm g (hKTheory g hg).1.measurable _ (hVlsc g hg n).measurable)]
          simp [markovPolicy]
        rw [← hinit, hStepFormula g (hKTheory g hg).1.measurable _ (hVlsc g hg n).measurable]
        calc
          _ ≤ G g (markovPolicy φ hφ) z 0 +
              ∑ k ∈ Finset.range n, G g (markovPolicy φ hφ) z (1 + k) :=
            add_le_add le_rfl (hVlower g hg _ z n 1)
          _ = N g (markovPolicy φ hφ) (n + 1) z := by
            simp [N, Finset.sum_range_succ', Nat.add_comm, add_comm]
          _ ≤ _ := hNleD g _ _ z
      have hWiff : ∀ (g : Belief X → A → ℝ≥0∞), KInfCompact g →
          ∀ (φ : Belief X → A) (hφ : Measurable φ),
          (∀ z, D g (Policy.ofStationary φ hφ) z = W g z) ↔
          ∀ z, B g (W g) z (φ z) = W g z := by
        intro g hg φ hφ
        constructor
        · intro h z
          exact le_antisymm ((hWfirst g hg (fun _ => φ) (fun _ => hφ) z).trans_eq (h z))
            (by rw [hWbell g hg z]; exact iInf_le _ (φ z))
        · intro h
          exact hWupper g hg (fun _ => φ) (fun _ => hφ) (fun _ => h)
      have hParts (c : ℝ) (u : ℝ≥0∞) :
          ((c : EReal) + (u : EReal)).toENNReal + ENNReal.ofReal (-c) =
            u + ENNReal.ofReal c + (-((c : EReal) + (u : EReal))).toENNReal := by
        by_cases hu : u = ⊤
        · simp [hu]
        lift u to ℝ≥0 using hu
        change ENNReal.ofReal (c + (u : ℝ)) + ENNReal.ofReal (-c) =
          (u : ℝ≥0∞) + ENNReal.ofReal c + ENNReal.ofReal (-(c + (u : ℝ)))
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness)]
        simp only [ENNReal.toReal_ofReal', ENNReal.coe_toReal]
        simp only [max_def]
        split_ifs <;> linarith [u.coe_nonneg]
      have hBalance : ∀ p n u cp cn : ℝ≥0∞, n ≠ ⊤ → cp ≠ ⊤ → cn ≠ ⊤ →
          p + cn = u + cp + n →
          (p : EReal) - (n : EReal) = (cp : EReal) - (cn : EReal) + (u : EReal) := by
        intro p n u cp cn hn hcp hcn heq
        by_cases hu : u = ⊤
        · have hp : p = ⊤ := by
            have h : p + cn = ⊤ := by simpa [hu] using heq
            exact (ENNReal.add_eq_top.mp h).resolve_right hcn
          lift n to ℝ≥0 using hn
          lift cp to ℝ≥0 using hcp
          lift cn to ℝ≥0 using hcn
          simp [hu, hp, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
        · have hp : p ≠ ⊤ := by
            intro hp
            rw [hp, top_add] at heq
            exact (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hu, hcp⟩, hn⟩) heq.symm
          have heqR := congrArg ENNReal.toReal heq
          rw [ENNReal.toReal_add hp hcn,
            ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hu, hcp⟩) hn,
            ENNReal.toReal_add hu hcp] at heqR
          rw [← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn,
            ← EReal.coe_ennreal_toReal hcp, ← EReal.coe_ennreal_toReal hcn,
            ← EReal.coe_ennreal_toReal hu, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
          congr 1
          linarith
      have hIntPartsState : ∀ (μ : Measure (Belief X)) [IsProbabilityMeasure μ]
          (u : (Belief X) → ℝ≥0∞), Measurable u → ∀ c : ℝ,
          ((∫⁻ x, ((c : EReal) + (u x : EReal)).toENNReal ∂μ) + ENNReal.ofReal (-c) =
            (∫⁻ x, u x ∂μ) + ENNReal.ofReal c +
              ∫⁻ x, (-((c : EReal) + (u x : EReal))).toENNReal ∂μ) ∧
          (∫⁻ x, (-((c : EReal) + (u x : EReal))).toENNReal ∂μ) ≤ ENNReal.ofReal (-c) := by
        intro μ _ u hu c
        have hcm : Measurable (fun x => (c : EReal) + (u x : EReal)) :=
          measurable_const.add (measurable_coe_ennreal_ereal.comp hu)
        have hpm := hcm.ereal_toENNReal
        have hnm := hcm.neg.ereal_toENNReal
        constructor
        · have hh := congrArg (fun v : (Belief X) → ℝ≥0∞ => ∫⁻ x, v x ∂μ)
            (funext (fun x => hParts c (u x)))
          set_option backward.isDefEq.respectTransparency false in
            rw [lintegral_add_aux (f := fun x => ((c : EReal) + (u x : EReal)).toENNReal)
              (g := fun _ => ENNReal.ofReal (-c)) (by exact hpm) measurable_const,
              lintegral_add_aux (f := fun x => u x + ENNReal.ofReal c)
                (g := fun x => (-((c : EReal) + (u x : EReal))).toENNReal)
                (by exact hu.add measurable_const) (by exact hnm),
              lintegral_add_aux (f := u) (g := fun _ => ENNReal.ofReal c) hu measurable_const] at hh
          simpa only [lintegral_const, measure_univ, mul_one] using hh
        · calc
            _ ≤ ∫⁻ _x : (Belief X), ENNReal.ofReal (-c) ∂μ := by
              apply lintegral_mono
              intro x
              simpa only [← EReal.coe_neg, EReal.real_coe_toENNReal] using
                EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr
                  (show (c : EReal) ≤ (c : EReal) + (u x : EReal) from
                    le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)))
            _ = _ := by simp
      have hIntPartsPath : ∀ (μ : Measure (ℕ → Belief X × A)) [IsProbabilityMeasure μ]
          (u : (ℕ → Belief X × A) → ℝ≥0∞), Measurable u → ∀ c : ℝ,
          ((∫⁻ x, ((c : EReal) + (u x : EReal)).toENNReal ∂μ) + ENNReal.ofReal (-c) =
            (∫⁻ x, u x ∂μ) + ENNReal.ofReal c +
              ∫⁻ x, (-((c : EReal) + (u x : EReal))).toENNReal ∂μ) ∧
          (∫⁻ x, (-((c : EReal) + (u x : EReal))).toENNReal ∂μ) ≤ ENNReal.ofReal (-c) := by
        intro μ _ u hu c
        have hcm : Measurable (fun x => (c : EReal) + (u x : EReal)) :=
          measurable_const.add (measurable_coe_ennreal_ereal.comp hu)
        have hpm := hcm.ereal_toENNReal
        have hnm := hcm.neg.ereal_toENNReal
        constructor
        · have hh := congrArg (fun v : (ℕ → Belief X × A) → ℝ≥0∞ => ∫⁻ x, v x ∂μ)
            (funext (fun x => hParts c (u x)))
          set_option backward.isDefEq.respectTransparency false in
            rw [lintegral_add_aux (f := fun x => ((c : EReal) + (u x : EReal)).toENNReal)
              (g := fun _ => ENNReal.ofReal (-c)) (by exact hpm) measurable_const,
              lintegral_add_aux (f := fun x => u x + ENNReal.ofReal c)
                (g := fun x => (-((c : EReal) + (u x : EReal))).toENNReal)
                (by exact hu.add measurable_const) (by exact hnm),
              lintegral_add_aux (f := u) (g := fun _ => ENNReal.ofReal c) hu measurable_const] at hh
          simpa only [lintegral_const, measure_univ, mul_one] using hh
        · calc
            _ ≤ ∫⁻ _x : (ℕ → Belief X × A), ENNReal.ofReal (-c) ∂μ := by
              apply lintegral_mono
              intro x
              simpa only [← EReal.coe_neg, EReal.real_coe_toENNReal] using
                EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr
                  (show (c : EReal) ≤ (c : EReal) + (u x : EReal) from
                    le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)))
            _ = _ := by simp
      have hIntegralShift : ∀ (μ : Measure (Belief X)) [IsProbabilityMeasure μ]
          (u : Belief X → ℝ≥0∞), Measurable u → ∀ c : ℝ,
          lintegralE μ (fun s => (c : EReal) + (u s : EReal)) =
            (c : EReal) + ((∫⁻ s, u s ∂μ : ℝ≥0∞) : EReal) := by
        intro μ _ u hu c
        obtain ⟨heq, hneg⟩ := hIntPartsState μ u hu c
        have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hneg
        have hc : (ENNReal.ofReal c : EReal) - (ENNReal.ofReal (-c) : EReal) = (c : EReal) :=
          (EReal.coe_real_ereal_eq_coe_toNNReal_sub_coe_toNNReal c).symm
        exact (hBalance _ _ _ _ _ hn ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top heq).trans
          (by rw [hc])
      have hPathProb (π : Policy (Belief X) A) (z : Belief X) :
          IsProbabilityMeasure (pathMeasure M π z) := by
        haveI : IsProbabilityMeasure (initMeasure π z) := by
          unfold initMeasure
          exact Measure.isProbabilityMeasure_map measurable_prodMk_left.aemeasurable
        unfold pathMeasure
        infer_instance
      have hSeriesShift : ∀ (g : Belief X → A → ℝ≥0∞), Measurable (Function.uncurry g) →
          ∀ (π : Policy (Belief X) A) (z : Belief X) (w : ℕ → ℝ≥0∞), (∑' t, w t) ≠ ⊤ → ∀ c : ℝ,
          ((∑' t, w t * ∫⁻ ω, ((c : EReal) + (g (ω t).1 (ω t).2 : EReal)).toENNReal
              ∂(pathMeasure M π z) : ℝ≥0∞) : EReal) -
            ((∑' t, w t * ∫⁻ ω, (-((c : EReal) + (g (ω t).1 (ω t).2 : EReal))).toENNReal
              ∂(pathMeasure M π z) : ℝ≥0∞) : EReal) =
            (((∑' t, w t).toReal * c : ℝ) : EReal) +
              ((∑' t, w t * ∫⁻ ω, g (ω t).1 (ω t).2 ∂(pathMeasure M π z) : ℝ≥0∞) : EReal) := by
        intro g hg π z w hw c
        haveI := hPathProb π z
        let p : ℕ → ℝ≥0∞ := fun t => ∫⁻ ω,
          ((c : EReal) + (g (ω t).1 (ω t).2 : EReal)).toENNReal ∂(pathMeasure M π z)
        let n : ℕ → ℝ≥0∞ := fun t => ∫⁻ ω,
          (-((c : EReal) + (g (ω t).1 (ω t).2 : EReal))).toENNReal ∂(pathMeasure M π z)
        let u : ℕ → ℝ≥0∞ := fun t => ∫⁻ ω, g (ω t).1 (ω t).2 ∂(pathMeasure M π z)
        have hp (t) : p t + ENNReal.ofReal (-c) = u t + ENNReal.ofReal c + n t :=
          (hIntPartsPath _ _ (hg.comp (measurable_pi_apply t)) c).1
        have hn (t) : n t ≤ ENNReal.ofReal (-c) :=
          (hIntPartsPath _ _ (hg.comp (measurable_pi_apply t)) c).2
        have hbal : (∑' t, w t * p t) + (∑' t, w t) * ENNReal.ofReal (-c) =
            (∑' t, w t * u t) + (∑' t, w t) * ENNReal.ofReal c + ∑' t, w t * n t := by
          calc
            _ = ∑' t, w t * (p t + ENNReal.ofReal (-c)) := by
              simp_rw [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
            _ = ∑' t, w t * (u t + ENNReal.ofReal c + n t) := by simp_rw [hp]
            _ = _ := by
              simp_rw [mul_add]
              rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right]
        have hneg : (∑' t, w t * n t) ≤ (∑' t, w t) * ENNReal.ofReal (-c) := by
          rw [← ENNReal.tsum_mul_right]
          exact ENNReal.tsum_le_tsum fun t => mul_le_mul_right (hn t) (w t)
        have hcp : (∑' t, w t) * ENNReal.ofReal c ≠ ⊤ := ENNReal.mul_ne_top hw ENNReal.ofReal_ne_top
        have hcn : (∑' t, w t) * ENNReal.ofReal (-c) ≠ ⊤ := ENNReal.mul_ne_top hw ENNReal.ofReal_ne_top
        have hc : (((∑' t, w t) * ENNReal.ofReal c : ℝ≥0∞) : EReal) -
            (((∑' t, w t) * ENNReal.ofReal (-c) : ℝ≥0∞) : EReal) =
            (((∑' t, w t).toReal * c : ℝ) : EReal) := by
          rw [← EReal.coe_ennreal_toReal hcp, ← EReal.coe_ennreal_toReal hcn, ← EReal.coe_sub]
          congr 1
          simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal']
          have hc : max c 0 - max (-c) 0 = c := by
            rcases le_total 0 c with h | h
            · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
            · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
          rw [← mul_sub, hc]
        exact (hBalance _ _ _ _ _ (ne_top_of_le_ne_top hcn hneg) hcp hcn hbal).trans
          (by rw [hc])
      have hα0 : 0 ≤ α := hDP.elim (fun h => h.1) (fun h => h.2.1)
      have hα1 : α ≤ 1 := hDP.elim (fun h => h.2.le) (fun h => h.2.2)
      have hCostRepresentation : ∃ (c : ℝ) (g : Belief X → A → ℝ≥0∞),
          KInfCompact g ∧ (c = 0 ∨ α < 1) ∧
          ∀ z a, oneStepCost M z a = (c : EReal) + (g z a : EReal) := by
        by_cases ha : α < 1
        · exact ⟨lower, beliefCost f, hW₁, Or.inr ha, fun _ _ => rfl⟩
        · have hnonneg : ∀ z a, (0 : EReal) ≤ (lower : EReal) + (beliefCost f z a : EReal) := by
            have hpoint := hDP.resolve_left (fun h => ha h.2) |>.1
            intro z a
            by_cases hc : 0 ≤ lower
            · exact add_nonneg (EReal.coe_nonneg.mpr hc) (EReal.coe_ennreal_nonneg _)
            · have hl : lower ≤ 0 := le_of_not_ge hc
              have hfx (x : X) : ENNReal.ofReal (-lower) ≤ f x a := by
                have h := hParts lower (f x a)
                rw [ENNReal.ofReal_of_nonpos hl,
                  EReal.toENNReal_of_nonpos (x := -((lower : EReal) + (f x a : EReal)))
                    (by simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr (hpoint x a))] at h
                simp only [add_zero] at h
                rw [← h]
                exact le_add_of_nonneg_left zero_le
              have hbc : ENNReal.ofReal (-lower) ≤ beliefCost f z a := by
                calc
                  _ = ∫⁻ _x : X, ENNReal.ofReal (-lower) ∂(z : Measure X) := by simp
                  _ ≤ _ := lintegral_mono hfx
              have h0 : (lower : EReal) + (ENNReal.ofReal (-lower) : EReal) = 0 := by
                rw [← EReal.real_coe_toENNReal (-lower), EReal.coe_toENNReal (EReal.coe_nonneg.mpr (neg_nonneg.mpr hl)),
                  ← EReal.coe_add]
                simp
              rw [← h0]
              exact add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hbc)
          let g : Belief X → A → ℝ≥0∞ := fun z a =>
            ((lower : EReal) + (beliefCost f z a : EReal)).toENNReal
          have hglsc : LowerSemicontinuous (Function.uncurry g) :=
            EReal.continuous_toENNReal.comp_lowerSemicontinuous
              (lowerSemicontinuous_const.add'
                (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hCostLSC
                  (fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))
                (fun _ => EReal.continuousAt_add (.inl (EReal.coe_ne_top lower))
                  (.inl (EReal.coe_ne_bot lower))))
              (fun _ _ h => EReal.toENNReal_le_toENNReal h)
          have hgK : KInfCompact g := by
            intro K hKne hK l
            let L : ℝ≥0 := l + Real.toNNReal (-lower)
            have hsub : {p : Belief X × A | p.1 ∈ K ∧ g p.1 p.2 ≤ (l : ℝ≥0∞)} ⊆
                {p | p.1 ∈ K ∧ beliefCost f p.1 p.2 ≤ (L : ℝ≥0∞)} := by
              intro p hp
              refine ⟨hp.1, ?_⟩
              have h := hParts lower (beliefCost f p.1 p.2)
              have hb : beliefCost f p.1 p.2 ≤ g p.1 p.2 + ENNReal.ofReal (-lower) := by
                rw [h]
                exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
              exact hb.trans (by simpa [L, ENNReal.coe_add, ENNReal.ofReal] using add_le_add hp.2 (le_rfl : ENNReal.ofReal (-lower) ≤ ENNReal.ofReal (-lower)))
            exact (hW₁ K hKne hK L).of_isClosed_subset
              ((hK.isClosed.preimage continuous_fst).inter (hglsc.isClosed_preimage l)) hsub
          refine ⟨0, g, hgK, Or.inl rfl, ?_⟩
          intro z a
          simpa [g, oneStepCost, M, COMDP] using (EReal.coe_toENNReal (hnonneg z a)).symm
      obtain ⟨c, g, hgK, hcα, hcg⟩ := hCostRepresentation
      have hpow (t : ℕ) : ENNReal.ofReal (α ^ t) = β ^ t := ENNReal.ofReal_pow hα0 t
      have hFiniteTsum (u : ℕ → ℝ≥0∞) (T : ℕ) :
          (∑' t, if t < T then u t else 0) = ∑ t ∈ Finset.range T, u t := by
        rw [tsum_eq_sum (s := Finset.range T) (fun t ht => by
          simp only [Finset.mem_range] at ht; simp [ht])]
        exact Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_range.mp ht))
      let sN : ℕ → ℝ≥0∞ := fun T => ∑ t ∈ Finset.range T, β ^ t
      let sD : ℝ≥0∞ := ∑' t, β ^ t
      let lN : ℕ → ℝ := fun T => (sN T).toReal * c
      let lD : ℝ := if c = 0 then 0 else sD.toReal * c
      have hsN (T) : sN T ≠ ⊤ := by
        exact ENNReal.sum_ne_top.mpr (fun t ht => ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      have hsD (ha : α < 1) : sD ≠ ⊤ := by
        dsimp only [sD]
        rw [ENNReal.tsum_geometric]
        apply ENNReal.inv_ne_top.mpr
        exact ne_of_gt (tsub_pos_iff_lt.mpr (by simpa [β] using (ENNReal.ofReal_lt_one.mpr ha)))
      have hgmeas : Measurable (Function.uncurry g) := (hKTheory g hgK).1.measurable
      have hPosMeas (t) : Measurable (fun ω : ℕ → Belief X × A =>
          ((c : EReal) + (g (ω t).1 (ω t).2 : EReal)).toENNReal) :=
        (measurable_const.add (measurable_coe_ennreal_ereal.comp (hgmeas.comp (measurable_pi_apply t)))).ereal_toENNReal
      have hNegMeas (t) : Measurable (fun ω : ℕ → Belief X × A =>
          (-((c : EReal) + (g (ω t).1 (ω t).2 : EReal))).toENNReal) :=
        (measurable_const.add (measurable_coe_ennreal_ereal.comp (hgmeas.comp (measurable_pi_apply t)))).neg.ereal_toENNReal
      have hFinInt : ∀ π z T (u : ℕ → (ℕ → Belief X × A) → ℝ≥0∞),
          (∀ t, Measurable (u t)) →
          ∫⁻ ω, ∑ t ∈ Finset.range T, β ^ t * u t ω ∂(pathMeasure M π z) =
            ∑ t ∈ Finset.range T, β ^ t * ∫⁻ ω, u t ω ∂(pathMeasure M π z) := by
        intro π z T u hu
        rw [lintegral_finsetSum (f := fun t ω => β ^ t * u t ω) _
          (fun t ht => by exact measurable_const.mul (hu t))]
        exact Finset.sum_congr rfl (fun t ht => lintegral_const_mul _ (hu t))
      have hInfInt : ∀ π z (u : ℕ → (ℕ → Belief X × A) → ℝ≥0∞),
          (∀ t, Measurable (u t)) →
          ∫⁻ ω, ∑' t, β ^ t * u t ω ∂(pathMeasure M π z) =
            ∑' t, β ^ t * ∫⁻ ω, u t ω ∂(pathMeasure M π z) := by
        intro π z u hu
        rw [lintegral_tsum (f := fun t ω => β ^ t * u t ω)
          (fun t => (show Measurable (fun ω => β ^ t * u t ω) from measurable_const.mul (hu t)).aemeasurable)]
        exact tsum_congr (fun t => lintegral_const_mul _ (hu t))
      have hHorizonShift (π : Policy (Belief X) A) (T : ℕ) (z : Belief X) :
          horizonCost M π T α z = (lN T : EReal) + (N g π T z : EReal) := by
        have hs := hSeriesShift g hgmeas π z (fun t => if t < T then β ^ t else 0)
          (by rw [hFiniteTsum]; exact hsN T) c
        simp only [ite_mul, zero_mul, hFiniteTsum] at hs
        unfold horizonCost
        simp_rw [hcg, hpow]
        rw [hFinInt π z T _ hPosMeas, hFinInt π z T _ hNegMeas]
        exact hs
      have hDiscountShift (π : Policy (Belief X) A) (z : Belief X) :
          discountedCost M π α z = (lD : EReal) + (D g π z : EReal) := by
        by_cases hc : c = 0
        · have hneg (s : Belief X) (a : A) : (-(g s a : EReal)).toENNReal = 0 :=
            EReal.toENNReal_of_nonpos (by
              simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg (g s a)))
          unfold discountedCost
          simp_rw [hcg, hc, EReal.coe_zero, zero_add, EReal.toENNReal_coe, hneg,
            mul_zero, tsum_zero, lintegral_zero, EReal.coe_ennreal_zero, sub_zero, hpow]
          rw [hInfInt π z (fun t ω => g (ω t).1 (ω t).2)
            (fun t => by exact hgmeas.comp (measurable_pi_apply t))]
          simp only [lD, hc, if_pos, EReal.coe_zero, zero_add]
          rfl
        · have ha : α < 1 := hcα.resolve_left hc
          have hs := hSeriesShift g hgmeas π z (fun t => β ^ t) (hsD ha) c
          unfold discountedCost
          simp_rw [hcg, hpow]
          rw [hInfInt π z _ hPosMeas, hInfInt π z _ hNegMeas]
          simpa only [lD, hc, if_false] using hs
      have hlN0 : lN 0 = 0 := by simp [lN, sN]
      have hsNrec (T : ℕ) : sN (T + 1) = 1 + β * sN T := by
        simp [sN, Finset.sum_range_succ', pow_succ', Finset.mul_sum, add_comm]
      have hlNrec (T : ℕ) : lN (T + 1) = c + α * lN T := by
        dsimp [lN]
        rw [hsNrec, ENNReal.toReal_add ENNReal.one_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hsN T)), ENNReal.toReal_one,
          ENNReal.toReal_mul]
        simp only [β, ENNReal.toReal_ofReal hα0]
        ring
      have hlDrec : lD = c + α * lD := by
        by_cases hc : c = 0
        · simp [lD, hc]
        · have ha : α < 1 := hcα.resolve_left hc
          have hsd : sD = 1 + β * sD := by
            change (∑' t, β ^ t) = 1 + β * ∑' t, β ^ t
            calc
              _ = β ^ 0 + ∑' t, β ^ (t + 1) := tsum_eq_zero_add' ENNReal.summable
              _ = _ := by simp only [pow_zero, pow_succ', ENNReal.tsum_mul_left]
          have hh := congrArg ENNReal.toReal hsd
          rw [ENNReal.toReal_add ENNReal.one_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hsD ha)), ENNReal.toReal_one,
            ENNReal.toReal_mul] at hh
          simp only [β, ENNReal.toReal_ofReal hα0] at hh
          dsimp only [lD]
          rw [if_neg hc]
          change sD.toReal * c = c + α * (sD.toReal * c)
          calc
            _ = (1 + α * sD.toReal) * c := congrArg (fun r : ℝ => r * c) hh
            _ = _ := by ring
      have hlLimit : Tendsto lN atTop (𝓝 lD) := by
        by_cases hc : c = 0
        · simpa [lN, lD, hc] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
        · have ha : α < 1 := hcα.resolve_left hc
          have hsum : Tendsto sN atTop (𝓝 sD) := ENNReal.summable.hasSum.tendsto_sum_nat
          have ht := ((ENNReal.tendsto_toReal (hsD ha)).comp hsum).mul_const c
          simpa only [lN, lD, hc, if_false, Function.comp_def] using ht
      have hValueShift (T : ℕ) (z : Belief X) :
          optHorizonCost M T α z = (lN T : EReal) + ENNReal.toEReal (V g T z) := by
        apply le_antisymm
        · obtain ⟨φ, hφm, hφ⟩ := hVexists g hgK T
          exact (iInf_le (fun π => horizonCost M π T α z) (markovPolicy φ hφm)).trans_eq
            ((hHorizonShift _ T z).trans (by rw [hφ z]))
        · apply le_iInf
          intro π
          rw [hHorizonShift]
          exact add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
            (by rw [hVopt g hgK]; exact iInf_le _ π))
      have hDiscValueShift (z : Belief X) :
          optDiscountedCost M α z = (lD : EReal) + (↑(W g z) : EReal) := by
        apply le_antisymm
        · obtain ⟨φ, hφm, hφ⟩ := hWexists g hgK
          exact (iInf_le (fun π => discountedCost M π α z) (Policy.ofStationary φ hφm)).trans_eq
            ((hDiscountShift _ z).trans (by rw [hφ z]))
        · apply le_iInf
          intro π
          rw [hDiscountShift]
          exact add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hWlower g hgK π z))
      have hValueFun (T : ℕ) : optHorizonCost M T α =
          fun z => (lN T : EReal) + ENNReal.toEReal (V g T z) := funext (hValueShift T)
      have hDiscValueFun : optDiscountedCost M α =
          fun z => (lD : EReal) + ENNReal.toEReal (W g z) := funext hDiscValueShift
      have hShiftLSC : ∀ (v : Belief X → ℝ≥0∞), LowerSemicontinuous v → ∀ d : ℝ,
          LowerSemicontinuous (fun z => (d : EReal) + (v z : EReal)) := by
        intro v hv d
        exact lowerSemicontinuous_const.add'
          (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hv
            (fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))
          (fun _ => EReal.continuousAt_add (.inl (EReal.coe_ne_top d)) (.inl (EReal.coe_ne_bot d)))
      have hRHSShift : ∀ (v : Belief X → ℝ≥0∞), Measurable v → ∀ d e : ℝ,
          e = c + α * d → ∀ z a,
          bellmanRHS P Q H lower f α (fun s => (d : EReal) + (v s : EReal)) z a =
            (e : EReal) + (↑(B g v z a) : EReal) := by
        intro v hv d e he z a
        haveI : IsProbabilityMeasure (beliefTransition P Q H z a : Measure (Belief X)) := hqP (z, a)
        change oneStepCost M z a + (α : EReal) *
          lintegralE (S := Belief X) (beliefTransition P Q H z a) (fun s => (d : EReal) + (v s : EReal)) = _
        set_option backward.isDefEq.respectTransparency false in
          rw [hcg, hIntegralShift (beliefTransition P Q H z a : Measure (Belief X)) v hv d]
        rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hα0) (EReal.coe_ne_top α)]
        dsimp only [B]
        rw [hq (z, a), EReal.coe_ennreal_add, EReal.coe_ennreal_mul]
        have hβ : (β : EReal) = (α : EReal) := by
          exact EReal.coe_toENNReal (EReal.coe_nonneg.mpr hα0)
        rw [hβ, he, EReal.coe_add, EReal.coe_mul]
        ac_rfl
      have hRHST (T : ℕ) (z : Belief X) (a : A) :
          bellmanRHS P Q H lower f α (optHorizonCost M T α) z a =
            (lN (T + 1) : EReal) + (↑(B g (V g T) z a) : EReal) := by
        rw [hValueFun]
        exact hRHSShift _ (hVlsc g hgK T).measurable _ _ (hlNrec T) z a
      have hRHSD (z : Belief X) (a : A) :
          bellmanRHS P Q H lower f α (optDiscountedCost M α) z a =
            (lD : EReal) + (↑(B g (W g) z a) : EReal) := by
        rw [hDiscValueFun]
        exact hRHSShift _ (hWlsc g hgK).measurable _ _ hlDrec z a
      have hShiftEq (d : ℝ) (u v : ℝ≥0∞) :
          (d : EReal) + (u : EReal) = (d : EReal) + (v : EReal) ↔ u = v :=
        (EReal.addLECancellable_coe d).inj.trans EReal.coe_ennreal_eq_coe_ennreal_iff
      have hAT (T : ℕ) (z : Belief X) : optActionsT P Q H lower f α T z =
          {a | V g (T + 1) z = B g (V g T) z a} := by
        ext a
        change optHorizonCost M (T + 1) α z =
          bellmanRHS P Q H lower f α (optHorizonCost M T α) z a ↔ _
        rw [hValueShift, hRHST, hShiftEq]
        rfl
      have hAD (z : Belief X) : optActions P Q H lower f α z =
          {a | W g z = B g (W g) z a} := by
        ext a
        change optDiscountedCost M α z =
          bellmanRHS P Q H lower f α (optDiscountedCost M α) z a ↔ _
        rw [hDiscValueShift, hRHSD, hShiftEq]
        rfl
      have hHorizonVerify : ∀ T : ℕ, ∀ (φ : ℕ → Belief X → A) (hφ : ∀ t, Measurable (φ t)),
          (∀ t, t < T → ∀ z, φ (T - 1 - t) z ∈ optActionsT P Q H lower f α t z) →
          IsHorizonOptimal M (markovPolicy φ hφ) T α := by
        intro T φ hφ hmem
        have hv := hVverify g hgK T φ hφ (by
          intro t ht z
          have hrem : T - 1 - t < T := by omega
          have hh := hmem (T - 1 - t) hrem z
          rw [hAT] at hh
          have hidx : T - 1 - (T - 1 - t) = t := by omega
          have hnum : T - 1 - t + 1 = T - t := by omega
          simpa only [Set.mem_setOf_eq, hidx, hnum] using hh.symm)
        intro z
        rw [hHorizonShift, hValueShift, hv z]
      have hATcompact (T : ℕ) (z : Belief X)
          (hfin : optHorizonCost M (T + 1) α z < ⊤) :
          IsCompact (optActionsT P Q H lower f α T z) := by
        have hvfin : V g (T + 1) z ≠ ⊤ := by
          intro h
          rw [hValueShift, h, EReal.coe_ennreal_top, EReal.coe_add_top] at hfin
          exact lt_irrefl _ hfin
        have heq : optActionsT P Q H lower f α T z =
            {a | B g (V g T) z a ≤ ((V g (T + 1) z).toNNReal : ℝ≥0∞)} := by
          rw [hAT, ENNReal.coe_toNNReal hvfin]
          ext a
          exact ⟨fun h => h.ge, fun h => le_antisymm (iInf_le _ a) h⟩
        rw [heq]
        exact hKSub _ (hBK g hgK _ (hVlsc g hgK T)) z _
      have hADcompact (z : Belief X) (hfin : optDiscountedCost M α z < ⊤) :
          IsCompact (optActions P Q H lower f α z) := by
        have hvfin : W g z ≠ ⊤ := by
          intro h
          rw [hDiscValueShift, h, EReal.coe_ennreal_top, EReal.coe_add_top] at hfin
          exact lt_irrefl _ hfin
        have heq : optActions P Q H lower f α z =
            {a | B g (W g) z a ≤ ((W g z).toNNReal : ℝ≥0∞)} := by
          rw [hAD, ENNReal.coe_toNNReal hvfin]
          ext a
          exact ⟨fun h => h.ge, fun h => le_antisymm (by rw [hWbell g hgK z]; exact iInf_le _ a) h⟩
        rw [heq]
        exact hKSub _ (hBK g hgK _ (hWlsc g hgK)) z _
      have hBH : ∀ (t : ℕ) (z : Belief X),
          (∃ a₀ : A, optHorizonCost (COMDP P Q H lower f) (t + 1) α z =
            bellmanRHS P Q H lower f α (optHorizonCost (COMDP P Q H lower f) t α) z a₀) ∧
          ∀ a : A, optHorizonCost (COMDP P Q H lower f) (t + 1) α z ≤
            bellmanRHS P Q H lower f α (optHorizonCost (COMDP P Q H lower f) t α) z a := by
        intro t z
        obtain ⟨φ, hφm, hφ⟩ := hVsel g hgK t
        constructor
        · refine ⟨φ z, ?_⟩
          rw [hValueShift, hRHST, hφ z]
        · intro a
          rw [hValueShift, hRHST]
          exact add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le _ a))
      have hBD : ∀ z : Belief X,
          (∃ a₀ : A, optDiscountedCost (COMDP P Q H lower f) α z =
            bellmanRHS P Q H lower f α (optDiscountedCost (COMDP P Q H lower f) α) z a₀) ∧
          ∀ a : A, optDiscountedCost (COMDP P Q H lower f) α z ≤
            bellmanRHS P Q H lower f α (optDiscountedCost (COMDP P Q H lower f) α) z a := by
        intro z
        obtain ⟨φ, hφm, hφ⟩ := (hKSelector (B g (W g)) (hBK g hgK _ (hWlsc g hgK))).2
        constructor
        · refine ⟨φ z, ?_⟩
          rw [hDiscValueShift, hRHSD, hφ z, ← hWbell g hgK z]
        · intro a
          rw [hDiscValueShift, hRHSD]
          exact add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
            (by rw [hWbell g hgK z]; exact iInf_le _ a))
      have hLH : ∀ t : ℕ, LowerSemicontinuous (optHorizonCost (COMDP P Q H lower f) t α) := by
        intro t
        change LowerSemicontinuous (optHorizonCost M t α)
        rw [hValueFun]
        exact hShiftLSC _ (hVlsc g hgK t) _
      have hLD : LowerSemicontinuous (optDiscountedCost (COMDP P Q H lower f) α) := by
        change LowerSemicontinuous (optDiscountedCost M α)
        rw [hDiscValueFun]
        exact hShiftLSC _ (hWlsc g hgK) _
      refine
      { lsc_horizon := hLH
        lsc_discounted := hLD
        tendsto_value := by
          intro z
          change Tendsto (fun t : ℕ => optHorizonCost M t α z) atTop (𝓝 (optDiscountedCost M α z))
          simp_rw [hValueShift, hDiscValueShift]
          exact (EReal.continuousAt_add (.inl (EReal.coe_ne_top lD))
            (.inl (EReal.coe_ne_bot lD))).tendsto.comp
              (((continuous_coe_real_ereal.tendsto lD).comp hlLimit).prodMk_nhds
                ((continuous_coe_ennreal_ereal.tendsto (W g z)).comp
                  (tendsto_atTop_iSup (fun n m h => hVmono g h z))))
        bellman_horizon := hBH
        bellman_horizon_expanded := ?_
        value_zero := ?_
        optActionsT_nonempty := ?_
        optActionsT_graph := ?_
        optActionsT_top := ?_
        optActionsT_compact := hATcompact
        markov_exists := by
          intro T hT
          obtain ⟨φ, hφm, hφ⟩ := hVexists g hgK T
          refine ⟨φ, hφm, fun z => ?_⟩
          rw [hHorizonShift, hValueShift, hφ z]
        markov_of_mem := by
          intro T hT φ hφ hmem
          exact hHorizonVerify T φ hφ hmem
        bellman_discounted := hBD
        bellman_discounted_expanded := ?_
        optActions_nonempty := ?_
        optActions_graph := ?_
        optActions_top := ?_
        optActions_compact := hADcompact
        stationary_exists := by
          obtain ⟨φ, hφm, hφ⟩ := hWexists g hgK
          refine ⟨φ, hφm, fun z => ?_⟩
          rw [hDiscountShift, hDiscValueShift, hφ z]
        stationary_iff := by
          intro φ hφ
          constructor
          · intro hopt
            have hD : ∀ z, D g (Policy.ofStationary φ hφ) z = W g z := by
              intro z
              apply (hShiftEq lD _ _).mp
              have hz := hopt z
              change discountedCost M (Policy.ofStationary φ hφ) α z = optDiscountedCost M α z at hz
              rw [hDiscountShift, hDiscValueShift] at hz
              exact hz
            have hh := (hWiff g hgK φ hφ).mp hD
            intro z
            rw [hAD]
            exact (hh z).symm
          · intro hmem
            have hh : ∀ z, B g (W g) z (φ z) = W g z := by
              intro z
              have h := hmem z
              rw [hAD] at h
              exact h.symm
            have hD := (hWiff g hgK φ hφ).mpr hh
            intro z
            rw [hDiscountShift, hDiscValueShift, hD z]
        infCompact_values := by
          intro hIC
          have hgIC (L : ℝ≥0) : IsCompact {p : Belief X × A | g p.1 p.2 ≤ (L : ℝ≥0∞)} := by
            have heq : {p : Belief X × A | g p.1 p.2 ≤ (L : ℝ≥0∞)} =
                {p | oneStepCost M p.1 p.2 ≤ ((c + (L : ℝ) : ℝ) : EReal)} := by
              ext p
              change g p.1 p.2 ≤ (L : ℝ≥0∞) ↔ oneStepCost M p.1 p.2 ≤ ((c + (L : ℝ) : ℝ) : EReal)
              rw [hcg, EReal.coe_add]
              change g p.1 p.2 ≤ (L : ℝ≥0∞) ↔
                (c : EReal) + (g p.1 p.2 : EReal) ≤ (c : EReal) + ((L : ℝ≥0∞) : EReal)
              rw [(EReal.addLECancellable_coe c).add_le_add_iff_left,
                EReal.coe_ennreal_le_coe_ennreal_iff]
            rw [heq]
            exact hIC (c + (L : ℝ))
          obtain ⟨ψ, hψm, hψ⟩ := (hKSelector g hgK).2
          have hVone (z : Belief X) : V g 1 z = ⨅ a, g z a := by simp [V, B]
          have hcompact : ∀ (v : Belief X → ℝ≥0∞), LowerSemicontinuous v →
              (∀ z, V g 1 z ≤ v z) → ∀ d : ℝ,
              InfCompact (fun z => (d : EReal) + (v z : EReal)) := by
            intro v hv hdom d level
            let L : ℝ≥0 := Real.toNNReal (level - d)
            have hcontainer := (hgIC L).image continuous_fst
            apply hcontainer.of_isClosed_subset ((hShiftLSC v hv d).isClosed_preimage level)
            intro z hz
            have hvE : (v z : EReal) ≤ ((level - d : ℝ) : EReal) := by
              apply EReal.addLECancellable_coe d
              have heq : (d : EReal) + ((level - d : ℝ) : EReal) = (level : EReal) := by
                rw [← EReal.coe_add]
                congr 1
                ring
              rw [heq]
              exact hz
            have hvEN : v z ≤ ENNReal.ofReal (level - d) := by
              simpa only [EReal.toENNReal_coe, EReal.real_coe_toENNReal] using
                EReal.toENNReal_le_toENNReal hvE
            refine ⟨(z, ψ z), ?_, rfl⟩
            change g z (ψ z) ≤ (L : ℝ≥0∞)
            rw [hψ z, ← hVone z]
            exact (hdom z).trans (by simpa only [L, ENNReal.ofReal] using hvEN)
          constructor
          · intro T hT
            change InfCompact (optHorizonCost M T α)
            rw [hValueFun]
            exact hcompact _ (hVlsc g hgK T) (fun z => hVmono g hT z) _
          · change InfCompact (optDiscountedCost M α)
            rw [hDiscValueFun]
            exact hcompact _ (hWlsc g hgK) (fun z => le_iSup (fun n => V g n z) 1) _ }
      · intro t z
        have hm : Measurable (optHorizonCost (COMDP P Q H lower f) t α) := (hLH t).measurable
        simp only [hExp _ hm z]
        exact hBH t z
      · intro z
        rw [hValueShift, hlN0]
        simp [V]
      · intro t z
        obtain ⟨⟨a₀, h⟩, -⟩ := hBH t z
        exact ⟨a₀, h⟩
      · intro t
        exact measurableSet_eq_fun ((hLH (t + 1)).measurable.comp measurable_fst)
          (hRHSm _ (hLH t).measurable)
      · intro t z htop
        ext a
        simp only [Set.mem_univ, iff_true]
        have h := (hBH t z).2 a
        show _ = _
        rw [htop] at h ⊢
        exact (top_le_iff.mp h).symm
      · intro z
        have hm : Measurable (optDiscountedCost (COMDP P Q H lower f) α) := hLD.measurable
        simp only [hExp _ hm z]
        exact hBD z
      · intro z
        obtain ⟨⟨a₀, h⟩, -⟩ := hBD z
        exact ⟨a₀, h⟩
      · exact measurableSet_eq_fun (hLD.measurable.comp measurable_fst) (hRHSm _ hLD.measurable)
      · intro z htop
        ext a
        simp only [Set.mem_univ, iff_true]
        have h := (hBD z).2 a
        show _ = _
        rw [htop] at h ⊢
        exact (top_le_iff.mp h).symm
