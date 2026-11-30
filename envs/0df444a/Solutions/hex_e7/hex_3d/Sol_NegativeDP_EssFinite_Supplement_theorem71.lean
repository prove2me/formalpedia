-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem71
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:35.218804+00:00
-- url     : https://prove2.me/submissions/65238359-b3e0-4bb8-920e-1bae0d7daa93

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 7.1 (p. 884), discounted case (first conjunct) and positive bounded case (second
conjunct): `v* = sup_π I(π)` is absolutely measurable, i.e. measurable for the completion of
every probability `p` on `S`. The negative case is the published `NegativeDP.OptEq.theorem71`. -/
theorem solution :
    (∀ (P : Problem S A) (p : Measure S), IsProbabilityMeasure p →
      NullMeasurable (optReturn P) p) ∧
    (∀ (P : Pos.Problem S A) (p : Measure S), IsProbabilityMeasure p →
      NullMeasurable (Pos.optReturn P) p) := by
        classical
        letI := upgradeStandardBorel S
        letI := TopologicalSpace.upgradeIsCompletelyMetrizable S
        have hanalytic : ∀ (p : Measure S), IsProbabilityMeasure p →
            ∀ E : Set S, AnalyticSet E → NullMeasurableSet E p := by
          intro p hp E hE
          letI := hp
          rw [AnalyticSet] at hE
          rcases hE with rfl | ⟨f, hf, rfl⟩
          · exact nullMeasurableSet_empty
          let C : List ℕ → Set (ℕ → ℕ) := fun t => {z | PiNat.res z t.length = t}
          let D : List ℕ → Set S := fun t => f '' C t
          let B : List ℕ → Set S := fun t => toMeasurable p (D t) ∩ closure (D t)
          have hBm : ∀ t, MeasurableSet (B t) := fun t =>
            (measurableSet_toMeasurable p (D t)).inter isClosed_closure.measurableSet
          have hDB : ∀ t, D t ⊆ B t := fun t x hx =>
            ⟨subset_toMeasurable p (D t) hx, subset_closure hx⟩
          have hcover : ∀ t, D t ⊆ ⋃ k : ℕ, B (k :: t) := by
            rintro t x ⟨z, hz, rfl⟩
            apply Set.mem_iUnion.mpr
            refine ⟨z t.length, hDB _ ?_⟩
            refine ⟨z, ?_, rfl⟩
            simpa only [C, Set.mem_setOf_eq, List.length_cons, PiNat.res_succ, List.cons.injEq,
              true_and] using hz
          have hdrop : ∀ t, p (B t \ ⋃ k : ℕ, B (k :: t)) = 0 := by
            intro t
            apply le_antisymm _ bot_le
            calc
              p (B t \ ⋃ k : ℕ, B (k :: t)) ≤
                  p (toMeasurable p (D t) ∩ (⋃ k : ℕ, B (k :: t))ᶜ) :=
                measure_mono (fun x hx => ⟨hx.1.1, hx.2⟩)
              _ = p (D t ∩ (⋃ k : ℕ, B (k :: t))ᶜ) :=
                Measure.measure_toMeasurable_inter (MeasurableSet.iUnion (fun k => hBm (k :: t))).compl
                  (measure_ne_top _ _)
              _ = 0 := by
                have : D t ∩ (⋃ k : ℕ, B (k :: t))ᶜ = ∅ :=
                  Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hx.2 (hcover t hx.1))
                rw [this, measure_empty]
          let N : Set S := ⋃ t : List ℕ, B t \ ⋃ k : ℕ, B (k :: t)
          have hN : p N = 0 := measure_iUnion_null hdrop
          refine (hBm []).nullMeasurableSet.congr ?_
          have hNae : ∀ᵐ x ∂p, x ∉ N := by simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hN
          filter_upwards [hNae] with x hx
          apply propext
          constructor
          · intro hxB
            have hex : ∀ t, x ∈ B t → ∃ k : ℕ, x ∈ B (k :: t) := by
              intro t ht
              by_contra! h
              exact hx (Set.mem_iUnion.mpr ⟨t, ht, by simpa only [Set.mem_iUnion, not_exists] using h⟩)
            let next : List ℕ → ℕ := fun t => if h : ∃ k : ℕ, x ∈ B (k :: t) then h.choose else 0
            let t : ℕ → List ℕ := Nat.rec [] (fun _ t => next t :: t)
            let z : ℕ → ℕ := fun n => next (t n)
            have htB : ∀ n, x ∈ B (t n) := by
              intro n
              induction n with
              | zero => exact hxB
              | succ n ih =>
                change x ∈ B (next (t n) :: t n)
                dsimp only [next]
                rw [dif_pos (hex (t n) ih)]
                exact (hex (t n) ih).choose_spec
            have hres : ∀ n, PiNat.res z n = t n := by
              intro n
              induction n with
              | zero => rfl
              | succ n ih => rw [PiNat.res_succ, ih]
            have hcl : ∀ n, x ∈ closure (f '' PiNat.cylinder z n) := by
              intro n
              have heq : C (t n) = PiNat.cylinder z n := by
                simp only [C, ← hres n, PiNat.res_length, PiNat.cylinder_eq_res]
              simpa only [D, heq] using (htB n).2
            have hxf : x = f z := by
              apply eq_of_forall_dist_le
              intro ε hε
              obtain ⟨v, ⟨w, n, rfl⟩, hz, hv⟩ :=
                (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
                  (show z ∈ f ⁻¹' Metric.ball (f z) ε by simp [hε])
                  (Metric.isOpen_ball.preimage hf)
              rw [← PiNat.mem_cylinder_iff_eq.mp hz] at hv
              have hsub : f '' PiNat.cylinder z n ⊆ Metric.closedBall (f z) ε := by
                rintro y ⟨u, hu, rfl⟩
                exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp (hv hu)).le
              exact (closure_minimal hsub Metric.isClosed_closedBall) (hcl n)
            exact ⟨z, hxf.symm⟩
          · rintro ⟨z, rfl⟩
            apply hDB []
            exact ⟨z, rfl, rfl⟩
        letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
        letI : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
        let d : ℕ → Lp ℝ 1 (volume : Measure unitInterval) := TopologicalSpace.denseSeq _
        let F : (ℕ → ℕ) × unitInterval → ℝ := fun w => limsup (fun n => d (w.1 n) w.2) atTop
        have hFm : Measurable F := by
          dsimp only [F]
          apply Measurable.limsup
          intro n
          change Measurable (fun w : (ℕ → ℕ) × unitInterval => d (w.1 n) w.2)
          have hm : Measurable (fun w : ℕ × unitInterval => d w.1 w.2) :=
            measurable_from_prod_countable_right (fun k => (Lp.stronglyMeasurable (d k)).measurable)
          exact hm.comp (show Measurable (fun w : (ℕ → ℕ) × unitInterval => (w.1 n, w.2)) from by fun_prop)
        have hF : ∀ (f : unitInterval → ℝ), MemLp f 1 volume →
            ∃ z : ℕ → ℕ, (fun u => F (z, u)) =ᵐ[volume] f := by
          intro f hflp
          have hcl : hflp.toLp f ∈ closure (Set.range d) := by
            rw [(TopologicalSpace.denseRange_denseSeq (Lp ℝ 1 (volume : Measure unitInterval))).closure_range]
            trivial
          obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
          choose q hq using hu
          have hconv : Tendsto (fun n => d (q n)) atTop (𝓝 (hflp.toLp f)) := by
            have heq : (fun n => d (q n)) = u := funext hq
            rw [heq]
            exact hlim
          obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
          refine ⟨fun n => q (ns n), ?_⟩
          filter_upwards [hns, hflp.coeFn_toLp] with x hx hxf
          exact hx.limsup_eq.trans hxf
        have hparam : ∀ (Y : Type _) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y],
            ∃ K : Kernel (ℕ → ℕ) Y, IsMarkovKernel K ∧
              ∀ μ : Measure Y, IsProbabilityMeasure μ → ∃ z : ℕ → ℕ, K z = μ := by
          intro Y mY hY neY
          let j : Y → ℝ := fun y => (unitInterval.sigmoid (embeddingReal Y y) : ℝ)
          have hj : MeasurableEmbedding j :=
            (MeasurableEmbedding.subtype_coe measurableSet_Icc).comp
              (measurableEmbedding_sigmoid_comp_embeddingReal Y)
          let G : (ℕ → ℕ) × unitInterval → Y := fun w => hj.invFun (F w)
          have hG : Measurable G := hj.measurable_invFun.comp hFm
          let K : Kernel (ℕ → ℕ) Y :=
            ⟨fun z => volume.map (fun u => G (z, u)),
              Measure.measurable_measure.mpr (fun E hE => by
                change Measurable (fun z => volume.map (fun u => G (z, u)) E)
                convert measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (hE.preimage hG) using 1
                ext z
                exact Measure.map_apply (hG.comp measurable_prodMk_left) hE)⟩
          have hK : IsMarkovKernel K := ⟨fun z => Measure.isProbabilityMeasure_map
            (hG.comp measurable_prodMk_left).aemeasurable⟩
          refine ⟨K, hK, ?_⟩
          intro μ hμ
          letI := hμ
          obtain ⟨g, hg, hgm⟩ := μ.exists_measurable_map_eq
          have hfg : MemLp (fun u => j (g u)) 1 (volume : Measure unitInterval) := by
            apply MemLp.of_bound (hj.measurable.comp hg).aestronglyMeasurable 1
            exact ae_of_all _ (fun u => by
              change |(unitInterval.sigmoid (embeddingReal Y (g u)) : ℝ)| ≤ 1
              rw [abs_of_nonneg (unitInterval.sigmoid (embeddingReal Y (g u))).2.1]
              exact (unitInterval.sigmoid (embeddingReal Y (g u))).2.2)
          obtain ⟨z, hz⟩ := hF (fun u => j (g u)) hfg
          refine ⟨z, ?_⟩
          change volume.map (fun u => G (z, u)) = μ
          rw [← hgm]
          apply Measure.map_congr
          filter_upwards [hz] with u hu
          change hj.invFun (F (z, u)) = g u
          rw [hu]
          exact hj.leftInverse_invFun (g u)
        letI : ∀ n : ℕ, StandardBorelSpace (Hist S A n) := fun n =>
          inferInstanceAs (StandardBorelSpace ((Fin n → S × A) × S))
        letI : ∀ n : ℕ, Nonempty (Hist S A n) := fun n =>
          inferInstanceAs (Nonempty ((Fin n → S × A) × S))
        have hnext : ∀ (P : Problem S A) (n : ℕ),
            IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
          intro P n
          letI := P.q_markov
          dsimp [DiscountedDP.Stationary.nextKernel]
          infer_instance
        have hhistProb : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ),
            IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P π s n) := by
          intro P π s n
          letI := P.q_markov
          induction n with
          | zero =>
            change IsProbabilityMeasure (Measure.dirac (((fun i : Fin 0 => Fin.elim0 i), s) : Hist S A 0))
            exact Measure.dirac.isProbabilityMeasure
          | succ n ih =>
            letI := π.κ_markov n
            letI := hnext P n
            letI := ih
            have hm : Measurable
                (fun x : (Hist S A n × A) × S =>
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                    (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2)) := by fun_prop
            apply Measure.isProbabilityMeasure_map hm.aemeasurable
        have hstageProb : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S) (n : ℕ),
            IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P π s n) := by
          intro P π s n
          letI := P.q_markov
          letI := π.κ_markov n
          letI := hhistProb P π s n
          letI := hnext P n
          dsimp [DiscountedDP.Stationary.stageLaw]
          infer_instance
        have hKn : ∀ n : ℕ, ∃ K : Kernel (ℕ → ℕ) (Hist S A n × A), IsMarkovKernel K ∧
            ∀ μ : Measure (Hist S A n × A), IsProbabilityMeasure μ → ∃ z : ℕ → ℕ, K z = μ := by
          intro n
          exact hparam (Hist S A n × A)
        choose K hK hKsur using hKn
        letI : ∀ n, IsMarkovKernel (K n) := hK
        let Z := ℕ → ℕ → ℕ
        let act : (n : ℕ) → Kernel (Z × Hist S A n) A := fun n =>
          (K n).condKernel.comap (fun w => (w.1 n, w.2)) (by fun_prop)
        let pol : Z → Plan (S := S) (A := A) := fun z =>
          { κ := fun n => (act n).sectR z
            κ_markov := fun n => by dsimp [act]; infer_instance }
        have hact : ∀ n, IsMarkovKernel (act n) := by intro n; dsimp [act]; infer_instance
        letI : ∀ n, IsMarkovKernel (act n) := hact
        have hrealize : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S),
            ∃ z : Z, ∀ n : ℕ, DiscountedDP.Stationary.stageLaw P (pol z) s n =
              DiscountedDP.Stationary.stageLaw P π s n := by
          intro P π s
          letI := P.q_markov
          letI : ∀ n, IsMarkovKernel (π.κ n) := π.κ_markov
          letI : ∀ n, IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P π s n) :=
            hhistProb P π s
          have hex : ∀ n, ∃ z : ℕ → ℕ, K n z =
              (DiscountedDP.Stationary.historyLaw P π s n).compProd (π.κ n) := by
            intro n
            exact hKsur n _ (by infer_instance)
          choose z hz using hex
          have hdis : ∀ n,
              (DiscountedDP.Stationary.historyLaw P π s n).compProd ((pol z).κ n) =
              (DiscountedDP.Stationary.historyLaw P π s n).compProd (π.κ n) := by
            intro n
            have hd := congrArg (fun k : Kernel (ℕ → ℕ) (Hist S A n × A) => k (z n))
              (Kernel.disintegrate (K n) (K n).condKernel)
            rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.fst_apply, hz n] at hd
            have hf : ((DiscountedDP.Stationary.historyLaw P π s n).compProd (π.κ n)).map
                Prod.fst = DiscountedDP.Stationary.historyLaw P π s n :=
              Measure.fst_compProd _ _
            rw [hf] at hd
            convert hd using 1
            congr 1
          have hhist : ∀ n, DiscountedDP.Stationary.historyLaw P (pol z) s n =
              DiscountedDP.Stationary.historyLaw P π s n := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
              simp only [DiscountedDP.Stationary.historyLaw, ih, hdis n]
          refine ⟨z, fun n => ?_⟩
          simp only [DiscountedDP.Stationary.stageLaw, hhist n, hdis n]
        have hstageBuild : ∀ (P : Problem S A) (n : ℕ)
            (H : Kernel (Z × S) (Hist S A n)), IsMarkovKernel H →
            (∀ w : Z × S, H w = DiscountedDP.Stationary.historyLaw P (pol w.1) w.2 n) →
            ∃ L : Kernel (Z × S) ((Hist S A n × A) × S), IsMarkovKernel L ∧
              ∀ w : Z × S, L w = DiscountedDP.Stationary.stageLaw P (pol w.1) w.2 n := by
          intro P n H hH hHeq
          letI := hH
          letI := hnext P n
          let a : Kernel ((Z × S) × Hist S A n) A :=
            (act n).comap (fun w => (w.1.1, w.2)) (by fun_prop)
          let q : Kernel ((Z × S) × (Hist S A n × A)) S :=
            (DiscountedDP.Stationary.nextKernel P n).comap Prod.snd measurable_snd
          let L : Kernel (Z × S) ((Hist S A n × A) × S) := (H ⊗ₖ a) ⊗ₖ q
          haveI : IsMarkovKernel a := by dsimp [a]; infer_instance
          haveI : IsMarkovKernel q := by dsimp [q]; infer_instance
          refine ⟨L, by dsimp [L]; infer_instance, fun w => ?_⟩
          dsimp only [L]
          rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR, hHeq w]
          have ha : a.sectR w = (pol w.1).κ n := by ext h; rfl
          have hq : q.sectR w = DiscountedDP.Stationary.nextKernel P n := by ext h; rfl
          rw [ha, hq]
          rfl
        have hhistKernel : ∀ (P : Problem S A) (n : ℕ),
            ∃ H : Kernel (Z × S) (Hist S A n), IsMarkovKernel H ∧
              ∀ w : Z × S, H w = DiscountedDP.Stationary.historyLaw P (pol w.1) w.2 n := by
          intro P n
          induction n with
          | zero =>
            let f : Z × S → Hist S A 0 := fun w => ((fun i : Fin 0 => Fin.elim0 i), w.2)
            have hf : Measurable f := by fun_prop
            refine ⟨Kernel.deterministic f hf, by infer_instance, fun w => rfl⟩
          | succ n ih =>
            obtain ⟨H, hH, hHeq⟩ := ih
            obtain ⟨L, hL, hLeq⟩ := hstageBuild P n H hH hHeq
            letI := hL
            let f : ((Hist S A n × A) × S) → Hist S A (n+1) := fun x =>
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                (Fin.last n)).symm ((x.1.1.2, x.1.2), x.1.1.1), x.2)
            have hf : Measurable f := by fun_prop
            refine ⟨L.map f, Kernel.IsMarkovKernel.map L hf, fun w => ?_⟩
            rw [Kernel.map_apply _ hf, hLeq w]
            rfl
        have hstageKernel : ∀ (P : Problem S A) (n : ℕ),
            ∃ L : Kernel (Z × S) ((Hist S A n × A) × S), IsMarkovKernel L ∧
              ∀ w : Z × S, L w = DiscountedDP.Stationary.stageLaw P (pol w.1) w.2 n := by
          intro P n
          obtain ⟨H, hH, hHeq⟩ := hhistKernel P n
          exact hstageBuild P n H hH hHeq
        have hstageMeas : ∀ (P : Problem S A) (n : ℕ),
            Measurable (fun w : Z × S => DiscountedDP.Stationary.stageReward P (pol w.1) w.2 n) := by
          intro P n
          obtain ⟨L, hL, hLeq⟩ := hstageKernel P n
          have hm : Measurable (fun x : ((Hist S A n × A) × S) => P.r (x.1.1.2, x.1.2, x.2)) :=
            P.r_measurable.comp (by fun_prop)
          have hi := (hm.stronglyMeasurable.integral_kernel (κ := L)).measurable
          convert hi using 1
          ext w
          rw [hLeq w]
          rfl
        have hdiscMeas : ∀ (P : Problem S A), Measurable (fun w : Z × S => I P (pol w.1) w.2) := by
          intro P
          exact Measurable.tsum (fun n => measurable_const.mul (hstageMeas P n))
        have hposMeas : ∀ (P : Pos.Problem S A), Measurable (fun w : Z × S => Pos.I P (pol w.1) w.2) := by
          intro P
          apply Measurable.ennreal_toReal
          apply Measurable.tsum
          intro n
          obtain ⟨L, hL, hLeq⟩ := hstageKernel P.toDisc n
          letI := hL
          have hm : Measurable (fun x : ((Hist S A n × A) × S) =>
              ENNReal.ofReal (P.r (x.1.1.2, x.1.2, x.2))) :=
            (P.r_measurable.comp (by fun_prop)).ennreal_ofReal
          have hi := hm.lintegral_kernel (κ := L)
          convert hi using 1
          ext w
          rw [hLeq w]
          rfl
        letI : Nonempty (Plan (S := S) (A := A)) := ⟨pol (fun _ _ => 0)⟩
        have hsup : ∀ (R : Plan (S := S) (A := A) → S → ℝ),
            Measurable (fun w : Z × S => R (pol w.1) w.2) →
            (∀ s, BddAbove (Set.range (fun π => R π s))) →
            (∀ π s, ∃ z : Z, R (pol z) s = R π s) →
            ∀ p : Measure S, IsProbabilityMeasure p → NullMeasurable (fun s => ⨆ π, R π s) p := by
          intro R hRm hRb hRrep p hp
          change @Measurable (NullMeasurableSpace S p) ℝ _ _ (fun s => ⨆ π, R π s)
          apply measurable_of_Ioi
          intro c
          change NullMeasurableSet {s | c < ⨆ π, R π s} p
          have heq : {s | c < ⨆ π, R π s} = Prod.snd '' {w : Z × S | c < R (pol w.1) w.2} := by
            ext s
            simp only [Set.mem_setOf_eq, lt_ciSup_iff (hRb s), Set.mem_image]
            constructor
            · rintro ⟨π, hπ⟩
              obtain ⟨z, hz⟩ := hRrep π s
              exact ⟨(z, s), by simpa only [hz] using hπ, rfl⟩
            · rintro ⟨⟨z, t⟩, hzt, rfl⟩
              exact ⟨pol z, hzt⟩
          rw [heq]
          exact hanalytic p hp _ ((measurableSet_lt measurable_const hRm).analyticSet_image measurable_snd)
        constructor
        · intro P p hp
          apply hsup (I P) (hdiscMeas P) _ _ p hp
          · obtain ⟨C, hC⟩ := P.r_bounded
            have hg : Summable (fun n : ℕ => P.β ^ n * C) :=
              (summable_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_right C
            have hs : ∀ (π : Plan (S := S) (A := A)) (s : S) (n : ℕ),
                |DiscountedDP.Stationary.stageReward P π s n| ≤ C := by
              intro π s n
              letI := hstageProb P π s n
              have h := norm_integral_le_of_norm_le_const (μ := DiscountedDP.Stationary.stageLaw P π s n)
                (ae_of_all _ (fun x : ((Hist S A n × A) × S) =>
                  show ‖P.r (x.1.1.2, x.1.2, x.2)‖ ≤ C from hC _))
              simpa [DiscountedDP.Stationary.stageReward] using h
            have hI : ∀ (π : Plan (S := S) (A := A)) (s : S),
                |I P π s| ≤ ∑' n : ℕ, P.β ^ n * C := by
              intro π s
              change ‖∑' n : ℕ, P.β ^ n * DiscountedDP.Stationary.stageReward P π s n‖ ≤ _
              apply tsum_of_norm_bounded hg.hasSum
              intro n
              rw [norm_mul, norm_pow, Real.norm_of_nonneg P.β_nonneg]
              exact mul_le_mul_of_nonneg_left (hs π s n) (pow_nonneg P.β_nonneg n)
            intro s
            refine ⟨∑' n : ℕ, P.β ^ n * C, ?_⟩
            rintro v ⟨π, rfl⟩
            exact (le_abs_self _).trans (hI π s)
          · intro π s
            obtain ⟨z, hz⟩ := hrealize P π s
            refine ⟨z, ?_⟩
            apply tsum_congr
            intro n
            simp only [DiscountedDP.Stationary.stageReward, hz n]
        · intro P p hp
          apply hsup (Pos.I P) (hposMeas P) _ _ p hp
          · obtain ⟨R, hRpos, hR⟩ := P.return_bounded
            intro s
            refine ⟨R, ?_⟩
            rintro v ⟨π, rfl⟩
            have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top : ENNReal.ofReal R ≠ ∞) (hR π s)
            simpa only [Pos.I, ENNReal.toReal_ofReal hRpos.le] using h
          · intro π s
            obtain ⟨z, hz⟩ := hrealize P.toDisc π s
            refine ⟨z, ?_⟩
            simp only [Pos.I, Pos.Data.IE, Pos.Data.stageGain, hz]
