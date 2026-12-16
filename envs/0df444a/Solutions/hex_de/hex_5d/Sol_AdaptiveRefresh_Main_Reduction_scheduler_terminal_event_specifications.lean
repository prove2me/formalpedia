-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_terminal_event_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T01:23:43.685936+00:00
-- url     : https://prove2.me/submissions/dbddf243-bd39-44bf-9b57-021a58a81271

import Definitions.hex_29.hex_22.Def_AdaptiveRefresh_Main_Reduction_SchedulerTerminalEvent
import Theorems.hex_af.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_measurable_machine_specifications
import Theorems.hex_be.hex_a0.Thm_AdaptiveRefresh_Main_Reduction_scheduler_state_observation_specifications
import Theorems.hex_c7.hex_19.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_reduction_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_7a.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_activation_law_specifications

set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

attribute [local instance] schedulerInteractionSpace

universe bundle_u1 bundle_u2 bundle_u3 bundle_u4

universe draw_u1 draw_u2 draw_u3 draw_u4

universe act_u1 act_u2 act_u3 act_u4

private theorem measurableSchedulerState_iff : (∀ {α : Type bundle_u2} [MeasurableSpace α] (s : α → InteractionState),
    Measurable s ↔ MeasurableOnlineState s ∧ ∀ i, Measurable (fun x => observedFrame (s x) i)) :=
  scheduler_state_observation_specifications.{0, bundle_u2, 0, 0}.2.2.1

private theorem schedulerState_measurableFields : (MeasurableOnlineState (id : InteractionState → InteractionState)) :=
  scheduler_state_observation_specifications.{0, 0, 0, 0}.2.2.2.1

private theorem measurableSchedulerStep : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S),
    Measurable (fun p : InteractionState × ℝ => onlineStep P n m b T ε G dec S (fun _ => p.2) p.1)) :=
  scheduler_state_observation_specifications.{0, 0, 0, 0}.2.2.2.2.2.1

private theorem measurableSchedulerInteraction_family : (∀ {α : Type bundle_u4} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i)) (k : ℕ),
    Measurable (fun p => interaction P n m b T ε G dec (S p) (ω p) k)) :=
  scheduler_state_observation_specifications.{0, 0, 0, bundle_u4}.2.2.2.2.2.2

private theorem spectralApprox_iff_energy : (∀ {n : ℕ} {ε : ℝ} {G H : Graph}, ValidGraph n G →
      (SpectralApprox n ε G H ↔ ∀ x : Fin n → ℝ,
        (1 - ε) * weightedEnergy n G x ≤ weightedEnergy n H x ∧
        weightedEnergy n H x ≤ (1 + ε) * weightedEnergy n G x)) :=
  scheduler_dense_reduction_specifications.2

private theorem optionalSchedulerDraw_preserves : (∀ {State : Type draw_u2} {Tape : Type draw_u3}
    [MeasurableSpace State] [MeasurableSpace Tape]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (ν : Measure Tape) [IsProbabilityMeasure ν]
    (pop : State → Tape → ℝ × Tape) (hPop : Measurable (Function.uncurry pop))
    (hSplit : ∀ ρ : Measure State, IsFiniteMeasure ρ →
      MeasurePreserving (fun p : State × Tape => (p.1,pop p.1 p.2))
        (ρ.prod ν) (ρ.prod (bucketUniform.prod ν))),
    MeasurePreserving (optionalSchedulerDraw draw advance pop) (μ.prod ν)
      ((nextStateLaw advance (μ.restrict draw) +
        (μ.restrict drawᶜ).map (fun s => advance s 0)).prod ν)) :=
  scheduler_draw_law_specifications.{0, draw_u2, draw_u3, 0}.2.2.1

private theorem optionalScheduler_same_event_law : (∀ {k : ℕ} {State : Type draw_u4} [MeasurableSpace State]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Fin (k+1)) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (event : Set State) (hEvent : MeasurableSet event)
    (absorb : ∀ s ∈ event, ∀ x, advance s x ∈ event),
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let single := optionalSchedulerDraw draw advance (fun _ tape => (tape 0,shiftBucketTape tape))
    (μ.prod (activationTapeLaw (k+1))) (⋃ t : ℕ, {p | (routed^[t] p).1 ∈ event}) =
      (μ.prod continuousTapeLaw) (⋃ t : ℕ, {p | (single^[t] p).1 ∈ event})) :=
  scheduler_draw_law_specifications.{0, 0, 0, draw_u4}.2.2.2.2.2.1

private theorem schedulerSequential_at : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (ticks : ℕ),
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := interaction P n m b T ε G dec S ω ticks
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      ({G := G},ω) = (s,fun i => ω (s.history.2.2.length+i))) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.1

private theorem scheduler_success_of_separate_budgets : (∀ {k m d : ℕ} (c : ℝ)
    (slots : k+1 ≤ (max 2 m)^d)
    (badDecomp good : Set (Fin (k+1) → BucketTape)) (badChild : Fin (k+1) → Set (Fin (k+1) → BucketTape))
    (meas : ∀ j, MeasurableSet (badChild j))
    (decomposer : activationTapeLaw (k+1) badDecomp ≤ ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (children : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(d : ℝ)))))
    (covers : goodᶜ ⊆ badDecomp ∪ ⋃ j, badChild j),
    ENNReal.ofReal (1-((max 2 m : ℕ) : ℝ)^(-c)) ≤ activationTapeLaw (k+1) good) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.1

private theorem adaptiveActivationDraw_preserves : (∀ {k : ℕ} {State : Type act_u1} [MeasurableSpace State]
    (historyLaw : Measure State) [SFinite historyLaw]
    (select : State → Fin (k + 1)) (hSelect : Measurable select),
    MeasurePreserving
      (fun p : State × (Fin (k + 1) → BucketTape) =>
        (p.1, popActivationTape (select p.1) p.2))
      (historyLaw.prod (activationTapeLaw (k + 1)))
      (historyLaw.prod (bucketUniform.prod (activationTapeLaw (k + 1))))) :=
  scheduler_activation_law_specifications.{act_u1, 0, 0, 0}.2.2.2.2.2.1

private theorem splitHeadBucketTape_preserves : (MeasurePreserving (fun stream : BucketTape => (stream 0, shiftBucketTape stream))
      continuousTapeLaw (bucketUniform.prod continuousTapeLaw)) :=
  scheduler_activation_law_specifications.{0, 0, 0, 0}.2.2.2.1

private theorem schedulerTerminalImported_measurable_edgeId : (Measurable Edge.id) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.1

private theorem schedulerTerminalImported_measurable_edgeU : (Measurable Edge.u) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.1

private theorem schedulerTerminalImported_measurable_edgeV : (Measurable Edge.v) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.1

private theorem schedulerTerminalImported_measurable_edgeWeight : (Measurable Edge.weight) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.1

private theorem schedulerTerminalImported_measurable_graphIds : (Measurable (fun G : Graph => G.map Edge.id)) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem schedulerTerminalImported_measurable_graphLength : (Measurable (List.length : Graph → ℕ)) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

private theorem schedulerTerminalImported_measurable_graphRead : (∀ (i : ℕ),
    Measurable (fun G : Graph => G[i]?.getD ⟨0,0,0,0⟩)) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.1

private theorem schedulerTerminalImported_measurableSet_ValidGraph : (∀ (n : ℕ),
    MeasurableSet {G : Graph | ValidGraph n G}) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem schedulerTerminalImported_measurableSet_allGraphEdges : (∀ (pred : Edge → Prop) (hp : MeasurableSet {e | pred e}),
    MeasurableSet {G : Graph | ∀ e ∈ G, pred e}) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.1

private theorem measurable_pairWeight (n : ℕ) (u v : Fin n) :
    Measurable (fun G : Graph => pairWeights n G u v) := by
  let weight (e : Edge) :=
    if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0
  have unit : Measurable weight := by
    have h₁ : MeasurableSet {e : Edge | e.u = u.val} := measurableSet_eq_fun schedulerTerminalImported_measurable_edgeU measurable_const
    have h₂ : MeasurableSet {e : Edge | e.u = v.val} := measurableSet_eq_fun schedulerTerminalImported_measurable_edgeU measurable_const
    have h₃ : MeasurableSet {e : Edge | e.v = u.val} := measurableSet_eq_fun schedulerTerminalImported_measurable_edgeV measurable_const
    have h₄ : MeasurableSet {e : Edge | e.v = v.val} := measurableSet_eq_fun schedulerTerminalImported_measurable_edgeV measurable_const
    exact schedulerTerminalImported_measurable_edgeWeight.ite ((h₁.inter h₄).union (h₃.inter h₂)) measurable_const
  let energy (k : ℕ) (G : Graph) :=
    ∑ j ∈ Finset.range k, weight (G[j]?.getD ⟨0,0,0,0⟩)
  have measurableFixed (k : ℕ) : Measurable (energy k) :=
    Finset.measurable_sum _ fun j _ => unit.comp (schedulerTerminalImported_measurable_graphRead j)
  have read : Measurable (fun p : ℕ × Graph => energy p.1 p.2) :=
    measurable_from_prod_countable_right measurableFixed
  have eval (G : Graph) : pairWeights n G u v = energy G.length G := by
    induction G with
    | nil => simp [pairWeights,energy]
    | cons e rest ih =>
      simp only [pairWeights,List.map_cons,List.sum_cons,List.length_cons,energy,
        Finset.sum_range_succ',List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at ih ⊢
      rw [ih]
      exact add_comm _ _
  have combined : Measurable (fun G : Graph => energy G.length G) :=
    read.comp (schedulerTerminalImported_measurable_graphLength.prodMk measurable_id)
  simpa only [← eval] using combined

/-- The additive guarantee is a measurable condition on the same
finite matrix of pair weights used to observe spectral guarantees. -/
private theorem measurableSet_additiveError (n : ℕ) (bound : ℝ) :
    MeasurableSet {p : Graph × Graph | opNorm (laplacian n p.2 - laplacian n p.1) ≤ bound} := by
  let W := Fin n → Fin n → ℝ
  let L : W → W := SpectralSparsify.Sampling.lapMat
  have lap : Continuous L := by
    apply continuous_pi
    intro u
    apply continuous_pi
    intro v
    have entry (z : Fin n) : Continuous (fun A : W => A u z) :=
      (continuous_apply z).comp (continuous_apply u)
    by_cases eq : u = v
    · subst v
      have diagonal (A : W) : L A u u = (∑ z, A u z) - A u u := by
        simp [L,SpectralSparsify.Sampling.lapMat,SpectralSparsify.Sampling.degMat,
          SpectralSparsify.Sampling.adjMat,SpectralSparsify.Sampling.wDegree,Matrix.of_apply]
      simp only [diagonal]
      exact (continuous_finsetSum Finset.univ (fun i _ => entry i)).sub (entry u)
    · have offDiagonal (A : W) : L A u v = -A u v := by
        simp [L,SpectralSparsify.Sampling.lapMat,SpectralSparsify.Sampling.degMat,
          SpectralSparsify.Sampling.adjMat,Matrix.of_apply,eq]
      simp only [offDiagonal]
      exact (entry v).neg
  let operator : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have ofContinuous : Continuous (Matrix.of : W → Matrix (Fin n) (Fin n) ℝ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply j).comp (continuous_apply i)
  have norm : Continuous (fun A : W => opNorm A) :=
    operator.continuous_of_finiteDimensional.norm.comp ofContinuous
  have weights : Measurable (fun G : Graph => (pairWeights n G : W)) :=
    measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun v => measurable_pairWeight n u v
  let graphLap : Graph → W := fun G => laplacian n G
  have fromGraph : Measurable graphLap := lap.measurable.comp weights
  exact measurableSet_le (norm.measurable.comp ((fromGraph.comp measurable_snd).sub
    (fromGraph.comp measurable_fst))) measurable_const

/-- At a checkpoint, spectral accuracy is a Borel condition on the
two observed graphs. The universal family of quadratic inequalities
is closed in the finite-dimensional space of pair weights. -/
private theorem measurableSet_validSpectralFrame (n : ℕ) (ε : ℝ) :
    MeasurableSet {p : Graph × Graph | ValidGraph n p.1 ∧ SpectralApprox n ε p.1 p.2} := by
  let W := (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)
  let values (p : Graph × Graph) : W := (pairWeights n p.1,pairWeights n p.2)
  have hv (u v : Fin n) := measurable_pairWeight n u v
  have weights : Measurable (pairWeights n) :=
    measurable_pi_iff.mpr (fun u => measurable_pi_iff.mpr (hv u))
  have measurableValues : Measurable values :=
    (weights.comp measurable_fst).prodMk (weights.comp measurable_snd)
  let energy (weight : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :=
    SpectralSparsify.Sampling.lapForm weight x
  have hcont (x : Fin n → ℝ) : Continuous (fun w : Fin n → Fin n → ℝ => energy w x) := by
    unfold energy SpectralSparsify.Sampling.lapForm
    fun_prop
  let inequalities (x : Fin n → ℝ) : Set W :=
    {w | (1-ε)*energy w.1 x ≤ energy w.2 x ∧ energy w.2 x ≤ (1+ε)*energy w.1 x}
  have closed (x : Fin n → ℝ) : IsClosed (inequalities x) :=
    (isClosed_le (continuous_const.mul ((hcont x).comp continuous_fst)) ((hcont x).comp continuous_snd)).inter
      (isClosed_le ((hcont x).comp continuous_snd) (continuous_const.mul ((hcont x).comp continuous_fst)))
  have check : MeasurableSet (values ⁻¹' (⋂ x, inequalities x)) :=
    measurableValues ((isClosed_iInter closed).measurableSet)
  have eq : {p : Graph × Graph | ValidGraph n p.1 ∧ SpectralApprox n ε p.1 p.2} =
      {p : Graph × Graph | ValidGraph n p.1} ∩ (values ⁻¹' (⋂ x, inequalities x)) := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_iInter]
    constructor <;> rintro ⟨valid,h⟩ <;> refine ⟨valid,?_⟩
    · exact (spectralApprox_iff_energy valid).mp h
    · exact (spectralApprox_iff_energy valid).mpr h
  rw [eq]
  exact (measurable_fst (schedulerTerminalImported_measurableSet_ValidGraph n)).inter check


private theorem measurableSet_reweightedFrame (n : ℕ) :
    MeasurableSet {p : Graph × Graph | ReweightedSubgraph n p.1 p.2} := by
  let row (G : Graph) (i : ℕ) := G[i]?.getD ⟨0,0,0,0⟩
  let source (p : Graph × Graph) (j : ℕ) := row p.1 j
  let output (p : Graph × Graph) (i : ℕ) := row p.2 i
  let same (e f : Edge) :=
    e.id = f.id ∧ ((e.u = f.u ∧ e.v = f.v) ∨ (e.u = f.v ∧ e.v = f.u))
  let available (p : Graph × Graph) (i j : ℕ) :=
    j < p.1.length ∧ same (output p i) (source p j)
  let rowOK (p : Graph × Graph) (i : ℕ) :=
    (output p i).u < n ∧ (output p i).v < n ∧ (output p i).u ≠ (output p i).v ∧
      0 ≤ (output p i).weight ∧ ∃ j, available p i j
  have ms (j : ℕ) : Measurable (fun p => source p j) := (schedulerTerminalImported_measurable_graphRead j).comp measurable_fst
  have mo (i : ℕ) : Measurable (fun p => output p i) := (schedulerTerminalImported_measurable_graphRead i).comp measurable_snd
  have ml := schedulerTerminalImported_measurable_graphLength
  have support (i j : ℕ) : MeasurableSet {p | available p i j} := by
    have a := schedulerTerminalImported_measurable_edgeId.comp (mo i)
    have b := schedulerTerminalImported_measurable_edgeId.comp (ms j)
    have u := schedulerTerminalImported_measurable_edgeU.comp (mo i)
    have v := schedulerTerminalImported_measurable_edgeV.comp (mo i)
    have x := schedulerTerminalImported_measurable_edgeU.comp (ms j)
    have y := schedulerTerminalImported_measurable_edgeV.comp (ms j)
    exact (measurableSet_lt measurable_const (ml.comp measurable_fst)).inter
      ((measurableSet_eq_fun a b).inter
        (((measurableSet_eq_fun u x).inter (measurableSet_eq_fun v y)).union
          ((measurableSet_eq_fun u y).inter (measurableSet_eq_fun v x))))
  have good (i : ℕ) : MeasurableSet {p : Graph × Graph | i < p.2.length → rowOK p i} := by
    have u := schedulerTerminalImported_measurable_edgeU.comp (mo i)
    have v := schedulerTerminalImported_measurable_edgeV.comp (mo i)
    have w := schedulerTerminalImported_measurable_edgeWeight.comp (mo i)
    have present : MeasurableSet {p : Graph × Graph | ∃ j, available p i j} := by
      simpa only [Set.setOf_exists] using MeasurableSet.iUnion (support i)
    have rowMeas : MeasurableSet {p | rowOK p i} :=
      (measurableSet_lt u (measurable_const (a := n))).inter
        ((measurableSet_lt v (measurable_const (a := n))).inter
        ((measurableSet_eq_fun u v).compl.inter ((measurableSet_le (measurable_const (a := 0)) w).inter present)))
    convert (measurableSet_lt (measurable_const (a := i)) (ml.comp measurable_snd)).compl.union rowMeas using 1
    ext p
    simp [imp_iff_not_or,Function.comp_def]
  have all : MeasurableSet {p : Graph × Graph | ∀ i, i < p.2.length → rowOK p i} := by
    simpa only [Set.setOf_forall] using MeasurableSet.iInter good
  have ids : MeasurableSet {p : Graph × Graph | (p.2.map Edge.id).Nodup} :=
    (schedulerTerminalImported_measurable_graphIds.comp measurable_snd) MeasurableSet.of_discrete
  have eq : {p : Graph × Graph | ReweightedSubgraph n p.1 p.2} =
      {p | (p.2.map Edge.id).Nodup} ∩ {p | ∀ i, i < p.2.length → rowOK p i} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,ReweightedSubgraph]
    constructor
    · rintro ⟨distinct, each⟩
      refine ⟨distinct,fun i hi => ?_⟩
      obtain ⟨hu,hv,hne,hw,f,hf,matchEdge⟩ := each p.2[i] (List.getElem_mem hi)
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hf
      refine ⟨?_,?_,?_,?_,j,hj,?_⟩
      all_goals first | simpa [output,row,List.getElem?_eq_getElem hi] using hu |
        simpa [output,row,List.getElem?_eq_getElem hi] using hv |
        simpa [output,row,List.getElem?_eq_getElem hi] using hne |
        simpa [output,row,List.getElem?_eq_getElem hi] using hw |
        simpa [same,output,source,row,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using matchEdge
    · rintro ⟨distinct, each⟩
      refine ⟨distinct,fun e he => ?_⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hu,hv,hne,hw,j,hj,matchEdge⟩ := each i hi
      refine ⟨?_,?_,?_,?_,p.1[j],List.getElem_mem hj,?_⟩
      all_goals first | simpa [output,row,List.getElem?_eq_getElem hi] using hu |
        simpa [output,row,List.getElem?_eq_getElem hi] using hv |
        simpa [output,row,List.getElem?_eq_getElem hi] using hne |
        simpa [output,row,List.getElem?_eq_getElem hi] using hw |
        simpa [same,output,source,row,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using matchEdge
  rw [eq]
  exact ids.inter all


private theorem schedulerTerminalEvent_persistent (P : OnlineProgram) (B : ResourceBounds) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (s : InteractionState)
    (h : s ∈ schedulerTerminalEvent B n m ε) (ω : ℕ → ℝ) :
    onlineStep P n m b T ε G dec S ω s ∈ schedulerTerminalEvent B n m ε := by
  have inactive : s.done = true ∨ s.machine.halted = true :=
    h.1.elim Or.inl (fun stopped => Or.inr stopped.1)
  simpa [onlineStep,inactive] using h

private theorem schedulerTerminalEvent_successful (P : OnlineProgram) (B : ResourceBounds) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (terminal : ∃ ticks, interaction P n m 0 T ε G false S ω ticks ∈ schedulerTerminalEvent B n m ε) :
    SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω := by
  obtain ⟨ticks,h⟩ := terminal
  let s := interaction P n m 0 T ε G false S ω ticks
  change s ∈ schedulerTerminalEvent B n m ε at h
  obtain ⟨inactive,positive,hInit,checks⟩ := h
  cases eq : s.outputs with
  | nil => simp [eq] at positive
  | cons first rest =>
    have measured : observedFrame s 0 = (first.G,first.H,first.work) := by simp [observedFrame,eq]
    refine ⟨ticks,inactive.elim Or.inl (fun stopped => Or.inr stopped.2),first,rest,eq,
      by simpa only [measured] using hInit,?_⟩
    intro i f hi
    change s.outputs[i]? = some f at hi
    have observed : observedFrame s i = (f.G,f.H,f.work) := by simp [observedFrame,hi]
    have bounds := checks i (List.getElem?_eq_some_iff.mp hi).1
    rw [observed,measured] at bounds
    exact ⟨bounds.2.2.1,bounds.2.1,bounds.2.2.2.1,bounds.2.2.2.2⟩

private noncomputable def observedSuccessEvent (B : ResourceBounds) (n m : ℕ) (ε : ℝ)
    (finished : Set InteractionState) (accuracy : Set (Graph × Graph)) : Set InteractionState :=
  {s | s ∈ finished ∧ 0 < s.outputs.length ∧
    ((observedFrame s 0).2.2 : ℝ) ≤ initBudget B n m ε ∧
    ∀ i, i < s.outputs.length → let f := observedFrame s i
      ReweightedSubgraph n f.1 f.2.1 ∧ (f.1,f.2.1) ∈ accuracy ∧
        (f.2.1.length : ℝ) ≤ sizeBudget B n m ε ∧
        (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i ε}

private theorem measurableSet_observedSuccessEvent (B : ResourceBounds) (n m : ℕ) (ε : ℝ)
    (finished : Set InteractionState) (accuracy : Set (Graph × Graph))
    (inactive : MeasurableSet finished) (accurate : MeasurableSet accuracy) :
    MeasurableSet (observedSuccessEvent B n m ε finished accuracy) := by
  obtain ⟨state,observations⟩ := (measurableSchedulerState_iff id).mp measurable_id
  have natWork (i : ℕ) : Measurable (fun s => ((observedFrame s i).2.2 : ℝ)) :=
    (measurable_from_nat : Measurable (fun x : ℕ => (x : ℝ))).comp
      (measurable_snd.comp (measurable_snd.comp (observations i)))
  have frame (i : ℕ) : MeasurableSet {s : InteractionState | i < s.outputs.length →
      let f := observedFrame s i
      ReweightedSubgraph n f.1 f.2.1 ∧ (f.1,f.2.1) ∈ accuracy ∧
        (f.2.1.length : ℝ) ≤ sizeBudget B n m ε ∧
        (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i ε} := by
    have outputs := measurable_fst.comp (measurable_snd.comp (observations i))
    have pair := (measurable_fst.comp (observations i)).prodMk outputs
    have size : Measurable (fun s => ((observedFrame s i).2.1.length : ℝ)) :=
      (measurable_from_nat : Measurable (fun x : ℕ => (x : ℝ))).comp (schedulerTerminalImported_measurable_graphLength.comp outputs)
    have allChecks : MeasurableSet {s : InteractionState | let f := observedFrame s i
        ReweightedSubgraph n f.1 f.2.1 ∧ (f.1,f.2.1) ∈ accuracy ∧
          (f.2.1.length : ℝ) ≤ sizeBudget B n m ε ∧
          (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i ε} := by
      convert (pair (measurableSet_reweightedFrame n)).inter
          ((pair accurate).inter
            ((measurableSet_le size (measurable_const (a := sizeBudget B n m ε))).inter
              (measurableSet_le ((natWork i).sub (natWork 0)) (measurable_const (a := updateBudget B m i ε))))) using 1
      ext s
      simp [Function.comp_def,Pi.sub_apply] <;> tauto
    convert (measurableSet_lt (measurable_const (a := i)) state.yields).compl.union allChecks using 1
    ext s
    simp [imp_iff_not_or]
  let good (i : ℕ) (s : InteractionState) :=
    i < s.outputs.length → let f := observedFrame s i
      ReweightedSubgraph n f.1 f.2.1 ∧ (f.1,f.2.1) ∈ accuracy ∧
        (f.2.1.length : ℝ) ≤ sizeBudget B n m ε ∧
        (f.2.2 : ℝ) - (observedFrame s 0).2.2 ≤ updateBudget B m i ε
  have allFrames : MeasurableSet {s : InteractionState | ∀ i, good i s} := by
    have h : {s : InteractionState | ∀ i, good i s} = ⋂ i, {s | good i s} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [h]
    exact MeasurableSet.iInter frame
  exact inactive.inter ((measurableSet_lt measurable_const state.yields).inter
    ((measurableSet_le (natWork 0) measurable_const).inter allFrames))

private theorem measurableSet_schedulerTerminalEvent (B : ResourceBounds) (n m : ℕ) (ε : ℝ) :
    MeasurableSet (schedulerTerminalEvent B n m ε) := by
  let finished : Set InteractionState := {s | s.done = true ∨ s.machine.halted = true ∧ ¬UnweightedInput s.G}
  let accuracy : Set (Graph × Graph) := {p | ValidGraph n p.1 ∧ SpectralApprox n ε p.1 p.2}
  have state := schedulerState_measurableFields
  have unit : MeasurableSet {G : Graph | UnweightedInput G} :=
    schedulerTerminalImported_measurableSet_allGraphEdges _ (measurableSet_eq_fun schedulerTerminalImported_measurable_edgeWeight measurable_const)
  have inactive : MeasurableSet finished :=
    (measurableSet_eq_fun state.done measurable_const).union
      ((measurableSet_eq_fun state.machine.halted measurable_const).inter (state.graph unit).compl)
  convert measurableSet_observedSuccessEvent B n m ε finished accuracy inactive (measurableSet_validSpectralFrame n ε) using 1
  ext s
  simp only [schedulerTerminalEvent,observedSuccessEvent,Set.mem_setOf_eq,finished,accuracy]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro i
  tauto

private theorem measurableSet_successful_family {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (B : ResourceBounds) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i))
    (accuracy : Set (Graph × Graph)) (accurate : MeasurableSet accuracy) :
    MeasurableSet {x | Successful P B n m b T ε G dec (S x) (fun H H' => (H,H') ∈ accuracy) (ω x)} := by
  let finished : Set InteractionState := {s | s.done = true}
  let run k x := interaction P n m b T ε G dec (S x) (ω x) k
  let event := observedSuccessEvent B n m ε finished accuracy
  have common : MeasurableSet event := measurableSet_observedSuccessEvent B n m ε finished accuracy
    (measurableSet_eq_fun schedulerState_measurableFields.done measurable_const) accurate
  have form (s : InteractionState) :
      (s.done = true ∧ ∃ first rest, s.outputs = first::rest ∧ (first.work : ℝ) ≤ initBudget B n m ε ∧
        ∀ j (o : Snapshot), s.outputs[j]? = some o → ReweightedSubgraph n o.G o.H ∧
          (o.G,o.H) ∈ accuracy ∧ (o.H.length : ℝ) ≤ sizeBudget B n m ε ∧
          (o.work : ℝ) - first.work ≤ updateBudget B m j ε) ↔ s ∈ event := by
    cases eq : s.outputs with
    | nil => simp [event,observedSuccessEvent,eq]
    | cons first rest =>
      have head : observedFrame s 0 = (first.G,first.H,first.work) := by simp [observedFrame,eq]
      simp only [event,observedSuccessEvent,finished,Set.mem_setOf_eq,List.cons.injEq,and_assoc,
        head,eq,List.length_cons,Nat.zero_lt_succ,true_and]
      apply and_congr_right; intro _
      constructor
      · rintro ⟨first',rest',rfl,rfl,work,all⟩
        refine ⟨work,fun i present => ?_⟩
        have hi : i < s.outputs.length := by rw [eq]; exact present
        have read : s.outputs[i]? = some s.outputs[i] := List.getElem?_eq_getElem hi
        simpa [observedFrame,read,head] using all i _ (by simpa [eq] using read)
      · rintro ⟨work,all⟩
        refine ⟨first,rest,rfl,rfl,work,fun i o seen => ?_⟩
        have get : s.outputs[i]? = some o := by simpa [eq] using seen
        have hi := (List.getElem?_eq_some_iff.mp get).1
        simpa [observedFrame,get,head] using all i (by simpa [eq] using hi)
  have events : {x | Successful P B n m b T ε G dec (S x) (fun H H' => (H,H') ∈ accuracy) (ω x)} =
      ⋃ k, run k ⁻¹' event := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_preimage,Successful]
    exact exists_congr (fun k => form (run k x))
  rw [events]
  exact MeasurableSet.iUnion fun k => (measurableSchedulerInteraction_family P n m b T ε G dec S hS ω hω k) common

private theorem measurableSet_schedulerDrawStates (P : OnlineProgram) :
    MeasurableSet (schedulerDrawStates P) := by
  have fields := schedulerState_measurableFields
  have pcs : MeasurableSet {j : ℕ | ∃ r, P[j]? = some (.uniform r)} := MeasurableSet.of_discrete
  exact (measurableSet_eq_fun fields.done measurable_const).inter
    ((measurableSet_eq_fun fields.machine.halted measurable_const).inter (fields.machine.pc pcs))

private theorem measurable_schedulerActiveSlot (slots : ℕ) : Measurable (schedulerActiveSlot slots) := by
  let index (j : ℕ) : Fin (slots+1) := if h : j < slots+1 then ⟨j,h⟩ else 0
  exact (measurable_of_countable index).comp (schedulerState_measurableFields.machine.nr 1)

private theorem scheduler_RAM_event_law (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S)
    (event : Set InteractionState) (hEvent : MeasurableSet event)
    (absorb : ∀ s ∈ event, ∀ x,
      onlineStep P n m b T ε G dec S (fun _ => x) s ∈ event) :
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    activationTapeLaw (slots+1) {tapes | ∃ ticks, ((routed^[ticks]) ({G := G},tapes)).1 ∈ event} =
      continuousTapeLaw {ω | ∃ ticks, interaction P n m b T ε G dec S ω ticks ∈ event} := by
  let initial : InteractionState := {G := G}
  let μ := Measure.dirac initial
  let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
  let select := schedulerActiveSlot slots
  let hSelect := measurable_schedulerActiveSlot slots
  let draw := schedulerDrawStates P
  let hDraw := measurableSet_schedulerDrawStates P
  have hm : Measurable (Function.uncurry advance) :=
    measurableSchedulerStep P n m b T ε G dec S hS
  have routedPop := adaptiveActivationDraw_preserves μ select hSelect
  have singlePop := (MeasurePreserving.id μ).prod splitHeadBucketTape_preserves
  have stepR := optionalSchedulerDraw_preserves draw hDraw advance hm μ
    (activationTapeLaw (slots+1)) (fun s => popActivationTape (select s))
      (measurable_snd.comp routedPop.measurable) (fun ρ hρ => by
        letI := hρ
        exact adaptiveActivationDraw_preserves ρ select hSelect)
  have stepS := optionalSchedulerDraw_preserves draw hDraw advance hm μ continuousTapeLaw
    (fun (_ : InteractionState) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
      (measurable_snd.comp singlePop.measurable)
      (fun ρ _ => (MeasurePreserving.id ρ).prod splitHeadBucketTape_preserves)
  have law := optionalScheduler_same_event_law draw hDraw select hSelect advance hm μ event hEvent absorb
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  let single := optionalSchedulerDraw draw advance
    (fun (_ : InteractionState) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
  let rEvent : Set (InteractionState × (Fin (slots+1) → BucketTape)) :=
    ⋃ t : ℕ, {p | (routed^[t] p).1 ∈ event}
  let sEvent : Set (InteractionState × BucketTape) :=
    ⋃ t : ℕ, {p | (single^[t] p).1 ∈ event}
  have mr : MeasurableSet rEvent :=
    MeasurableSet.iUnion fun t => (measurable_fst.comp (stepR.measurable.iterate t)) hEvent
  have ms : MeasurableSet sEvent :=
    MeasurableSet.iUnion fun t => (measurable_fst.comp (stepS.measurable.iterate t)) hEvent
  change ((Measure.dirac initial).prod (activationTapeLaw (slots+1))) rEvent =
    ((Measure.dirac initial).prod continuousTapeLaw) sEvent at law
  rw [Measure.dirac_prod,Measure.dirac_prod,
    Measure.map_apply (show Measurable (Prod.mk initial :
      (Fin (slots+1) → BucketTape) → _) from measurable_const.prodMk measurable_id) mr,
    Measure.map_apply (show Measurable (Prod.mk initial : BucketTape → _) from
      measurable_const.prodMk measurable_id) ms] at law
  dsimp only
  convert law using 2
  · ext tapes
    simp [rEvent,routed,initial,draw,advance,select]
  · ext ω
    simp only [sEvent,Set.mem_preimage,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · rintro ⟨ticks,h⟩
      have agree : (single^[ticks] (initial,ω)).1 = interaction P n m b T ε G dec S ω ticks :=
        congrArg Prod.fst (schedulerSequential_at P n m b T ε G dec S ω ticks)
      exact ⟨ticks,by rw [agree]; exact h⟩
    · rintro ⟨ticks,h⟩
      have agree : (single^[ticks] (initial,ω)).1 = interaction P n m b T ε G dec S ω ticks :=
        congrArg Prod.fst (schedulerSequential_at P n m b T ε G dec S ω ticks)
      exact ⟨ticks,by rw [← agree]; exact h⟩


/-- A pathwise correctness argument may work with separate activation
tapes. Its probability bound then certifies the executable online RAM. -/
private theorem scheduler_success_of_routed_checkpoints (slots : ℕ) (P : OnlineProgram)
    (B : ResourceBounds) (n m T : ℕ) (ε c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S) :
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    successLowerBound m c ≤ activationTapeLaw (slots+1)
      {tapes | ∃ k, ((routed^[k]) ({G := G},tapes)).1 ∈ schedulerTerminalEvent B n m ε} →
    successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω} := by
  dsimp only
  intro lower
  have law := scheduler_RAM_event_law slots P n m 0 T ε G false S hS
    (schedulerTerminalEvent B n m ε) (measurableSet_schedulerTerminalEvent B n m ε)
    (fun s h x => schedulerTerminalEvent_persistent P B n m 0 T ε G false S s h (fun _ => x))
  exact lower.trans (law.le.trans (measure_mono (fun ω h =>
    schedulerTerminalEvent_successful P B n m T ε G S ω h)))


/-- A correct path on which neither the decomposer nor any activated
piece fails is enough to establish the dense RAM's success probability. -/
private theorem scheduler_success_of_local_failures {slots d : ℕ} (P : OnlineProgram) (B : ResourceBounds)
    (n m T : ℕ) (ε c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (bounded : slots+1 ≤ (max 2 m)^d)
    (badDecomp : Set (Fin (slots+1) → BucketTape))
    (badChild : Fin (slots+1) → Set (Fin (slots+1) → BucketTape))
    (meas : ∀ j, MeasurableSet (badChild j))
    (decompBound : activationTapeLaw (slots+1) badDecomp ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (childBound : ∀ j, ∀ᵐ rest ∂activationTapeLaw slots,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(d : ℝ)))))
    (correct :
      let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun s => popActivationTape (schedulerActiveSlot slots s))
      ∀ tapes, tapes ∉ badDecomp → (∀ j, tapes ∉ badChild j) →
        ∃ k, ((routed^[k]) ({G := G},tapes)).1 ∈ schedulerTerminalEvent B n m ε) :
    successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω} := by
  classical
  apply scheduler_success_of_routed_checkpoints slots P B n m T ε c G S hS
  apply scheduler_success_of_separate_budgets c bounded badDecomp _ badChild meas decompBound childBound
  intro tapes outside
  by_contra allGood
  have clean : tapes ∉ badDecomp ∧ ∀ j, tapes ∉ badChild j := by
    simpa only [Set.mem_union,Set.mem_iUnion,not_or,not_exists] using allGood
  exact outside (correct tapes clean.1 clean.2)

#print axioms scheduler_success_of_local_failures

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
attribute [local instance] schedulerInteractionSpace

theorem solution :
  (∀ (n : ℕ) (bound : ℝ),
    MeasurableSet {p : Graph × Graph | opNorm (laplacian n p.2 - laplacian n p.1) ≤ bound}) ∧
  (∀ (n : ℕ) (ε : ℝ),
    MeasurableSet {p : Graph × Graph | ValidGraph n p.1 ∧ SpectralApprox n ε p.1 p.2}) ∧
  (∀ (n : ℕ),
    MeasurableSet {p : Graph × Graph | ReweightedSubgraph n p.1 p.2}) ∧
  (∀ (P : OnlineProgram) (B : ResourceBounds) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (s : InteractionState)
    (h : s ∈ schedulerTerminalEvent B n m ε) (ω : ℕ → ℝ),
    onlineStep P n m b T ε G dec S ω s ∈ schedulerTerminalEvent B n m ε) ∧
  (∀ (P : OnlineProgram) (B : ResourceBounds) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (terminal : ∃ ticks, interaction P n m 0 T ε G false S ω ticks ∈ schedulerTerminalEvent B n m ε),
    SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω) ∧
  (∀ (B : ResourceBounds) (n m : ℕ) (ε : ℝ),
    MeasurableSet (schedulerTerminalEvent B n m ε)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (B : ResourceBounds) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i))
    (accuracy : Set (Graph × Graph)) (accurate : MeasurableSet accuracy),
    MeasurableSet {x | Successful P B n m b T ε G dec (S x) (fun H H' => (H,H') ∈ accuracy) (ω x)}) ∧
  (∀ (P : OnlineProgram),
    MeasurableSet (schedulerDrawStates P)) ∧
  (∀ (slots : ℕ),
    Measurable (schedulerActiveSlot slots)) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S)
    (event : Set InteractionState) (hEvent : MeasurableSet event)
    (absorb : ∀ s ∈ event, ∀ x,
      onlineStep P n m b T ε G dec S (fun _ => x) s ∈ event),
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    activationTapeLaw (slots+1) {tapes | ∃ ticks, ((routed^[ticks]) ({G := G},tapes)).1 ∈ event} =
      continuousTapeLaw {ω | ∃ ticks, interaction P n m b T ε G dec S ω ticks ∈ event}) ∧
  (∀ (slots : ℕ) (P : OnlineProgram)
    (B : ResourceBounds) (n m T : ℕ) (ε c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S),
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    successLowerBound m c ≤ activationTapeLaw (slots+1)
      {tapes | ∃ k, ((routed^[k]) ({G := G},tapes)).1 ∈ schedulerTerminalEvent B n m ε} →
    successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω}) ∧
  (∀ {slots d : ℕ} (P : OnlineProgram) (B : ResourceBounds)
    (n m T : ℕ) (ε c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (bounded : slots+1 ≤ (max 2 m)^d)
    (badDecomp : Set (Fin (slots+1) → BucketTape))
    (badChild : Fin (slots+1) → Set (Fin (slots+1) → BucketTape))
    (meas : ∀ j, MeasurableSet (badChild j))
    (decompBound : activationTapeLaw (slots+1) badDecomp ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (childBound : ∀ j, ∀ᵐ rest ∂activationTapeLaw slots,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(d : ℝ)))))
    (correct :
      let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun s => popActivationTape (schedulerActiveSlot slots s))
      ∀ tapes, tapes ∉ badDecomp → (∀ j, tapes ∉ badChild j) →
        ∃ k, ((routed^[k]) ({G := G},tapes)).1 ∈ schedulerTerminalEvent B n m ε),
    successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω}) :=
  ⟨@measurableSet_additiveError,
    @measurableSet_validSpectralFrame,
    @measurableSet_reweightedFrame,
    @schedulerTerminalEvent_persistent,
    @schedulerTerminalEvent_successful,
    @measurableSet_schedulerTerminalEvent,
    @measurableSet_successful_family,
    @measurableSet_schedulerDrawStates,
    @measurable_schedulerActiveSlot,
    @scheduler_RAM_event_law,
    @scheduler_success_of_routed_checkpoints,
    @scheduler_success_of_local_failures⟩

#print axioms solution
