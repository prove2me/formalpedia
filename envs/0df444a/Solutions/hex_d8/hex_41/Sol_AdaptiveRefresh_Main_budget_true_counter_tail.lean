-- Prove2me | solution 1 for AdaptiveRefresh.Main.budget_true_counter_tail
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-10T19:52:37.056092+00:00
-- url     : https://prove2.me/submissions/9505920e-0dac-47f7-9627-47c704c0b9c0

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
import Mathlib
import Theorems.hex_49.hex_aa.Thm_AdaptiveRefresh_Main_contractive_freedman

/- CounterTapeFiltration -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory ProbabilityTheory
local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
def tapeCoordinateSpace (i : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap (fun ω => ω i) inferInstance
theorem tapeCoordinateSpace_le (i : ℕ) : tapeCoordinateSpace i ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  (measurable_pi_apply i).comap_le
/-- Information in analytical state i consists of coordinates 0 through i-1. -/
def tapePast : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq i := ⨆ j ∈ Set.Iio i, tapeCoordinateSpace j
  mono' i j hij := iSup_le fun k => iSup_le fun hk =>
    le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hk hij) le_rfl)
  le' i := iSup_le fun k => iSup_le fun _ => tapeCoordinateSpace_le k
theorem tapePast_measurable_coordinate {i j : ℕ} (h : j < i) :
    Measurable[tapePast i] (fun ω : ℕ → ℝ => ω j) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le j (le_iSup_of_le (show j ∈ Set.Iio i from h) le_rfl)
theorem continuousTapeLaw_fresh_indep (i : ℕ) :
    Indep (tapeCoordinateSpace i) (tapePast i) continuousTapeLaw := by
  have ht : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => ω k) continuousTapeLaw := by
    unfold continuousTapeLaw
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  have hs : Disjoint ({i} : Set ℕ) (Set.Iio i) := by simp
  have hind : Indep (⨆ j ∈ ({i} : Set ℕ), tapeCoordinateSpace j)
      (⨆ j ∈ Set.Iio i, tapeCoordinateSpace j) continuousTapeLaw :=
    indep_iSup_of_disjoint (m := tapeCoordinateSpace) tapeCoordinateSpace_le ht.iIndep hs
  rw [iSup_singleton] at hind
  exact hind
/-- Conditional expectation of a fixed function of the next draw is its ordinary
uniform expectation. -/
theorem continuousTapeLaw_condExp_fresh (i : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    continuousTapeLaw[fun ω => f (ω i) | tapePast i] =ᵐ[continuousTapeLaw]
      fun _ => ∫ x, f x ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
  have hmap : continuousTapeLaw.map (fun ω : ℕ → ℝ => ω i) =
      (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
    unfold continuousTapeLaw
    exact Measure.infinitePi_map_eval _ i
  have h : Measurable[tapeCoordinateSpace i] (fun ω : ℕ → ℝ => f (ω i)) :=
    hf.comp (Measurable.of_comap_le le_rfl)
  have hc := condExp_indep_eq (tapeCoordinateSpace_le i) (tapePast.le i)
    h.stronglyMeasurable (continuousTapeLaw_fresh_indep i)
  rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  exact hc
end AdaptiveRefresh.Main
end
/- CounterPredictableChoice -/
section
namespace AdaptiveRefresh.Main
open scoped BigOperators
open MeasureTheory
/-- A finite choice known from the past can be made inside a conditional
expectation. This applies to the current live edge set, contracted vertex,
and stop flag in the counter process. -/
theorem conditionalExpectation_finite_choice {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (pick : Ω → ι) (hPick : Measurable[m] pick)
    (f : ι → Ω → ℝ) (hInt : ∀ j, Integrable (f j) μ) (mean : ι → ℝ)
    (hMean : ∀ j, μ[f j | m] =ᵐ[μ] fun _ => mean j) :
    μ[fun ω => f (pick ω) ω | m] =ᵐ[μ] fun ω => mean (pick ω) := by
  classical
  let chosen (j : ι) : Set Ω := pick ⁻¹' {j}
  let g (j : ι) : Ω → ℝ := (chosen j).indicator (f j)
  have hs (j : ι) : MeasurableSet[m] (chosen j) := hPick (measurableSet_singleton j)
  have hG (j : ι) : Integrable (g j) μ := (hInt j).indicator (hm _ (hs j))
  have hSum : (fun ω => f (pick ω) ω) = ∑ j ∈ (Finset.univ : Finset ι), g j := by
    funext ω
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (pick ω)]
    · simp [g, chosen]
    · intro j _ hne
      simp [g, chosen, Ne.symm hne]
    · simp
  rw [hSum]
  refine (condExp_finsetSum (fun j _ => hG j) m).trans ?_
  have hEach (j : ι) : μ[g j | m] =ᵐ[μ] (chosen j).indicator (fun _ => mean j) := by
    refine (condExp_indicator (hInt j) (hs j)).trans ?_
    filter_upwards [hMean j] with ω hω
    by_cases h : ω ∈ chosen j <;> simp [h, hω]
  filter_upwards [ae_all_iff.mpr hEach] with ω hω
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single (pick ω)]
  · simpa [chosen] using hω (pick ω)
  · intro j _ hne
    rw [hω j]
    simp [chosen, Ne.symm hne]
  · simp
end AdaptiveRefresh.Main
end
/- IncidentDrawLaw -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
/-- The index used by the incident-edge draw. On the half-open unit interval the
upper clamp is inactive. -/
theorem incidentDraw_index_bucket (d k : ℕ) (hk : k < d) (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    min (Nat.floor (x * (d : ℝ))) (d - 1) = k ↔
      x ∈ Set.Ico ((k : ℝ) / d) (((k : ℝ) + 1) / d) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hx0 : 0 ≤ x * (d : ℝ) := mul_nonneg hx.1 hd.le
  have hxd : x * (d : ℝ) < d := by
    simpa using mul_lt_mul_of_pos_right hx.2 hd
  have hf : Nat.floor (x * (d : ℝ)) < d := (Nat.floor_lt hx0).mpr hxd
  rw [min_eq_left (show Nat.floor (x * (d : ℝ)) ≤ d - 1 by omega), Nat.floor_eq_iff hx0]
  simp only [Set.mem_Ico, div_le_iff₀ hd, lt_div_iff₀ hd]
/-- The indexed edge is returned on its bucket in the unit interval. -/
theorem incidentDraw_eq_getElem_of_bucket (E : Graph) (k : Fin E.length) (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (h : x ∈ Set.Ico ((k.val : ℝ) / E.length) (((k.val : ℝ) + 1) / E.length)) :
    incidentDraw E x = some E[k] := by
  have hi := (incidentDraw_index_bucket E.length k.val k.isLt x hx).mpr h
  unfold incidentDraw
  rw [hi, List.getElem?_eq_getElem k.isLt]
  rfl
end AdaptiveRefresh.Main
end
/- CounterControlCoverCheck -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
local instance : BorelSpace (List ℝ) := ⟨rfl⟩
/-- Enumerating a fixed-length tuple as a list is continuous in the tuple entries. -/
theorem continuous_realList_ofFn (n : ℕ) :
    Continuous (fun f : Fin n → ℝ => List.ofFn f) := by
  induction n with
  | zero => simpa [List.ofFn_zero] using (continuous_const : Continuous (fun _ : Fin 0 → ℝ => ([] : List ℝ)))
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact List.continuous_cons.comp
      ((continuous_apply (0 : Fin (n + 1))).prodMk
        (ih.comp (continuous_pi fun j => continuous_apply j.succ)))
/-- A list of already read tape entries is measurable with respect to the past. -/
theorem tapePast_measurable_history (i : ℕ) (indices : List ℕ)
    (h : ∀ j ∈ indices, j < i) :
    Measurable[tapePast i] (fun ω : ℕ → ℝ => indices.map ω) := by
  have hMeas : Measurable[tapePast i]
      (fun (ω : ℕ → ℝ) (j : Fin indices.length) => ω (indices[j])) := by
    letI : MeasurableSpace (ℕ → ℝ) := tapePast i
    exact measurable_pi_iff.mpr fun j => tapePast_measurable_coordinate (h _ (List.getElem_mem j.isLt))
  have he : (fun (ω : ℕ → ℝ) => indices.map ω) =
      (fun ω => List.ofFn (fun j : Fin indices.length => ω (indices[j]))) := by
    funext ω
    exact (List.ofFn_getElem_eq_map indices ω).symm
  rw [he]
  exact (continuous_realList_ofFn indices.length).measurable.comp hMeas
end AdaptiveRefresh.Main
end
/- CounterControlCoverCheck -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
open MeasureTheory
local instance : BorelSpace (List ℝ) := ⟨rfl⟩
local instance : BorelSpace (List ℕ) := ⟨rfl⟩
/-- For a fixed branch of execution, the only nonconstant part of the state is
the list of tape values exposed in the history. -/
structure CounterShell (n : ℕ) where
  state : RefreshState n
  read : List ℕ
def CounterShell.render {n : ℕ} (c : CounterShell n) (ω : ℕ → ℝ) : RefreshState n :=
  {c.state with history := (c.state.history.1, c.state.history.2.1, c.read.map ω)}
def CounterShell.strategyInput {n : ℕ} (c : CounterShell n) (ω : ℕ → ℝ) : History :=
  let s := c.render ω
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)
theorem CounterShell.strategyInput_measurable {n : ℕ} (c : CounterShell n) (i : ℕ)
    (hRead : ∀ j ∈ c.read, j < i) :
    Measurable[tapePast i] c.strategyInput := by
  change Measurable[tapePast i] (fun ω : ℕ → ℝ =>
    (c.state.history.1 ++ [c.state.H.length] ++ c.state.H.flatMap (fun e => [e.id, e.u, e.v]),
      c.state.history.2.1 ++ c.state.H.map Edge.weight, c.read.map ω))
  exact measurable_const.prodMk
    (measurable_const.prodMk (tapePast_measurable_history i c.read hRead))
instance : MeasurableSpace (Option ℕ) := ⊤
instance : DiscreteMeasurableSpace (Option ℕ) := by
  change @DiscreteMeasurableSpace (Option ℕ) ⊤
  infer_instance
def decodeDeleteCommand (cmd : List ℕ) : Option ℕ :=
  match cmd with
  | [1, id] => some id
  | _ => none
def decodeDeleteResponse (out : EncodedUpdate) : Option ℕ :=
  if out.2.length = 0 then decodeDeleteCommand out.1 else none
theorem decodeDeleteResponse_measurable : Measurable decodeDeleteResponse := by
  have hlen : Continuous (List.length : List ℝ → ℕ) :=
    continuous_iff_continuousAt.mpr List.continuousAt_length
  unfold decodeDeleteResponse
  refine Measurable.ite ?_ ((measurable_of_countable decodeDeleteCommand).comp measurable_fst)
    measurable_const
  exact (hlen.measurable.comp measurable_snd) (measurableSet_singleton 0)
theorem CounterShell.strategyDeletion_measurable {n : ℕ} (c : CounterShell n) (i : ℕ)
    (hRead : ∀ j ∈ c.read, j < i) (S : Strategy) (hS : Measurable S) :
    Measurable[tapePast i] (fun ω => decodeDeleteResponse (S (c.strategyInput ω))) :=
  decodeDeleteResponse_measurable.comp (hS.comp (c.strategyInput_measurable i hRead))
/-- Deterministic work chosen before reading the next tape entry. -/
inductive CounterControl (n : ℕ) where
  | idle
  | stop
  | sample (edge : Edge) (rest : Graph)
  | refresh (vertex : Fin n) (isCounter : Bool) (deletion : Option ℕ)
noncomputable def counterControl {n : ℕ} (Δ η : ℝ) (t : ℕ)
    (s : RefreshState n) (command : Option ℕ) : CounterControl n :=
  if s.stopped then .idle else
    match s.pending with
    | e :: es => .sample e es
    | [] =>
      match counterChoice Δ false s with
      | some u => .refresh u true none
      | none =>
        match degreeChoice η Δ s with
        | some u => .refresh u false none
        | none =>
          if t ≤ s.deletions then .stop else
            match command with
            | none => .stop
            | some id =>
              match s.live.find? (fun e => e.id = id) with
              | none => .stop
              | some e => if hu : e.u < n then .refresh ⟨e.u, hu⟩ false (some id) else .stop
def counterStrategyInput {n : ℕ} (s : RefreshState n) : History :=
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)
def counterWithDeletion {n : ℕ} (s : RefreshState n) (id : ℕ) : RefreshState n :=
  let hist := counterStrategyInput s
  {s with
    live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1,
    history := (hist.1 ++ [1, id], hist.2.1, hist.2.2)}
noncomputable def applyCounterControl {n : ℕ} (p x : ℝ) (s : RefreshState n) :
    CounterControl n → RefreshState n
  | .idle => s
  | .stop => {s with stopped := true}
  | .sample e es =>
    let H := if x < p then s.H ++ [{e with weight := p⁻¹}] else s.H
    {s with
      transient := s.transient ++ [e], H := H, pending := es,
      variance := fun v => s.variance v + if v.val = e.u ∨ v.val = e.v then p⁻¹ else 0,
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}
  | .refresh u isCounter none => contract u isCounter false x s
  | .refresh u isCounter (some id) => contract u isCounter false x (counterWithDeletion s id)
theorem refreshStep_applyCounterControl (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n) :
    refreshStep n G η t false S ω i s =
      applyCounterControl (samplingRate η (initialMaxDegree n G) G.length) (ω i) s
        (counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))) := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | cons e es => simp [refreshStep, counterControl, applyCounterControl, hst, hpend]
    | nil =>
      simp only [refreshStep, counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend,
        counterStrategyInput]
      cases hctr : counterChoice (initialMaxDegree n G) false s with
      | some u => simp [applyCounterControl, hpend]
      | none =>
        cases hdeg : degreeChoice η (initialMaxDegree n G) s with
        | some u => simp [applyCounterControl, hpend]
        | none =>
          by_cases ht : t ≤ s.deletions
          · simp [ht, applyCounterControl, hpend]
          · simp only [ht, ↓reduceIte]
            generalize S
              (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) = response
            rcases response with ⟨cmd, values⟩
            rcases values with _ | ⟨_, _⟩
            · rcases cmd with _ | ⟨tag, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨id, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨_, _⟩
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              simp only [Nat.zero_add, decodeDeleteResponse, List.length_nil, ↓reduceIte, decodeDeleteCommand]
              cases hfind : s.live.find? (fun e => e.id = id) with
              | none => simp [applyCounterControl, hpend]
              | some e =>
                by_cases hu : e.u < n <;>
                  simp [hu, applyCounterControl, counterWithDeletion, counterStrategyInput, hpend, hst]
            · cases cmd <;> simp [decodeDeleteResponse, applyCounterControl, hpend]
  · simp [refreshStep, counterControl, applyCounterControl, hst]
end AdaptiveRefresh.Main
end
/- CounterControlCoverCheck -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
open MeasureTheory
open MeasureTheory
def CounterShell.withDeletion {n : ℕ} (c : CounterShell n) (id : ℕ) : CounterShell n :=
  ⟨counterWithDeletion c.state id, c.read⟩
theorem CounterShell.render_withDeletion {n : ℕ} (c : CounterShell n) (id : ℕ) (ω : ℕ → ℝ) :
    (c.withDeletion id).render ω = counterWithDeletion (c.render ω) id := rfl
/-- Replace a draw by the left endpoint of its incident-index bucket. -/
noncomputable def incidentRepresentative (d : ℕ) (floor : ℕ) : ℝ :=
  ((min floor (d - 1) : ℕ) : ℝ) / (d : ℝ)
theorem incidentDraw_representative (E : Graph) (x : ℝ) :
    incidentDraw E (incidentRepresentative E.length (Nat.floor (x * (E.length : ℝ)))) =
      incidentDraw E x := by
  cases E with
  | nil => simp [incidentDraw]
  | cons e es =>
    let E : Graph := e :: es
    let d := E.length
    have hd : 0 < d := by simp [d, E]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    let j := min (Nat.floor (x * (d : ℝ))) (d - 1)
    have hj : j < d := by
      have h := min_le_right (Nat.floor (x * (d : ℝ))) (d - 1)
      change j ≤ d - 1 at h
      omega
    let k : Fin d := ⟨j, hj⟩
    have hk : ((j : ℝ) / d) ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hd']
      exact_mod_cast hj
    have hbucket : ((j : ℝ) / d) ∈ Set.Ico ((k.val : ℝ) / d) (((k.val : ℝ) + 1) / d) :=
      ⟨le_rfl, (div_lt_div_iff_of_pos_right hd').mpr (lt_add_one _)⟩
    change incidentDraw E ((j : ℝ) / d) = incidentDraw E x
    rw [incidentDraw_eq_getElem_of_bucket E k _ hk hbucket]
    unfold incidentDraw
    rw [List.getElem?_eq_getElem hj]
    rfl
theorem CounterShell.render_contract {n : ℕ} (c : CounterShell n)
    (u : Fin n) (isCounter : Bool) (rep : ℝ) (i : ℕ) (ω : ℕ → ℝ)
    (h : incidentDraw (incident c.state.live u.val) rep =
      incidentDraw (incident c.state.live u.val) (ω i)) :
    (CounterShell.mk (contract u isCounter false rep c.state) (c.read ++ [i])).render ω =
      contract u isCounter false (ω i) (c.render ω) := by
  simp [render, contract, h]
noncomputable def CounterShell.drawClass {n : ℕ} (c : CounterShell n)
    (p : ℝ) (ctl : CounterControl n) (x : ℝ) : Bool × ℕ :=
  match ctl with
  | .sample _ _ => (decide (x < p), 0)
  | .refresh u _ del =>
    let s := match del with | none => c.state | some id => (c.withDeletion id).state
    (false, Nat.floor (x * ((incident s.live u.val).length : ℝ)))
  | _ => (false, 0)
theorem CounterShell.drawClass_measurable {n : ℕ} (c : CounterShell n)
    (p : ℝ) (ctl : CounterControl n) : Measurable (c.drawClass p ctl) := by
  cases ctl with
  | idle => exact measurable_const
  | stop => exact measurable_const
  | sample e es =>
    have h : Measurable (fun x : ℝ => decide (x < p)) := by
      have he : (fun x : ℝ => decide (x < p)) = fun x => if x < p then true else false := by
        funext x
        by_cases hx : x < p <;> simp [hx]
      rw [he]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    exact h.prodMk measurable_const
  | refresh u flag del =>
    exact measurable_const.prodMk
      ((measurable_id.mul_const _).nat_floor)
noncomputable def CounterShell.applyClass {n : ℕ} (c : CounterShell n)
    (p : ℝ) (ctl : CounterControl n) (key : Bool × ℕ) (i : ℕ) : CounterShell n :=
  match ctl with
  | .idle => c
  | .stop => {c with state := {c.state with stopped := true}}
  | .sample e es =>
    ⟨applyCounterControl p (if key.1 then p - 1 else p) c.state (.sample e es), c.read ++ [i]⟩
  | .refresh u flag del =>
    let c' := match del with | none => c | some id => c.withDeletion id
    let rep := incidentRepresentative (incident c'.state.live u.val).length key.2
    ⟨contract u flag false rep c'.state, c'.read ++ [i]⟩
theorem CounterShell.render_applyClass {n : ℕ} (c : CounterShell n) (p : ℝ)
    (ctl : CounterControl n) (i : ℕ) (ω : ℕ → ℝ) :
    (c.applyClass p ctl (c.drawClass p ctl (ω i)) i).render ω =
      applyCounterControl p (ω i) (c.render ω) ctl := by
  cases ctl with
  | idle => rfl
  | stop => rfl
  | sample e es =>
    by_cases h : ω i < p <;> simp [applyClass, drawClass, applyCounterControl, render, h, sub_lt_self]
  | refresh u flag del =>
    cases del with
    | none =>
      exact c.render_contract u flag _ i ω (incidentDraw_representative _ _)
    | some id =>
      rw [applyCounterControl, ← render_withDeletion]
      exact (c.withDeletion id).render_contract u flag _ i ω (incidentDraw_representative _ _)
theorem CounterShell.read_applyClass {n : ℕ} (c : CounterShell n) (p : ℝ)
    (ctl : CounterControl n) (key : Bool × ℕ) (i : ℕ) (h : ∀ j ∈ c.read, j < i) :
    ∀ j ∈ (c.applyClass p ctl key i).read, j < i + 1 := by
  cases ctl with
  | idle => exact fun j hj => Nat.lt_succ_of_lt (h j hj)
  | stop => exact fun j hj => Nat.lt_succ_of_lt (h j hj)
  | sample =>
    intro j hj
    simp only [applyClass, List.mem_append, List.mem_singleton] at hj
    rcases hj with hmem | rfl
    · exact Nat.lt_succ_of_lt (h j hmem)
    · exact Nat.lt_succ_self _
  | refresh u flag del =>
    cases del <;> intro j hj <;>
      simp only [applyClass, withDeletion, List.mem_append, List.mem_singleton] at hj <;>
      rcases hj with hmem | rfl
    all_goals first | exact Nat.lt_succ_of_lt (h j hmem) | exact Nat.lt_succ_self _
end AdaptiveRefresh.Main
end
/- CounterControlCoverCheck -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
open MeasureTheory
open MeasureTheory
open MeasureTheory
/-- A countable measurable cover on which an execution state has a fixed shell. -/
def CounterShellCover {n : ℕ} (i : ℕ) (run : (ℕ → ℝ) → RefreshState n) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (cell : ι → Set (ℕ → ℝ)) (shell : ι → CounterShell n),
    (∀ j, MeasurableSet[tapePast i] (cell j)) ∧
    (∀ j k, k ∈ (shell j).read → k < i) ∧
    (∀ j ω, ω ∈ cell j → run ω = (shell j).render ω) ∧
    ∀ ω, ∃ j, ω ∈ cell j
theorem counterControl_render {n : ℕ} (Δ η : ℝ) (t : ℕ) (c : CounterShell n) (ω : ℕ → ℝ)
    (cmd : Option ℕ) : counterControl Δ η t (c.render ω) cmd = counterControl Δ η t c.state cmd := rfl
theorem counterStrategyInput_render {n : ℕ} (c : CounterShell n) (ω : ℕ → ℝ) :
    counterStrategyInput (c.render ω) = c.strategyInput ω := rfl
theorem counterShellCover_refreshRun (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (i : ℕ) :
    CounterShellCover i (fun ω => refreshRun n G η t false S ω i) := by
  classical
  induction i with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => ⟨{live := G, pending := G}, []⟩,
      fun _ => MeasurableSet.univ, ?_, ?_, fun _ => ⟨(), Set.mem_univ _⟩⟩
    · simp
    · intro j ω hω
      rfl
  | succ i ih =>
    obtain ⟨ι, hCount, cell, shell, hMeas, hRead, hRender, hCover⟩ := ih
    let Δ := initialMaxDegree n G
    let p := samplingRate η Δ G.length
    let cmd (j : ι) (ω : ℕ → ℝ) : Option ℕ := decodeDeleteResponse (S ((shell j).strategyInput ω))
    let ctl (j : ι) (k : Option ℕ) : CounterControl n := counterControl Δ η t (shell j).state k
    let key (j : ι) (k : Option ℕ) (ω : ℕ → ℝ) : Bool × ℕ :=
      (shell j).drawClass p (ctl j k) (ω i)
    let ι' := ι × Option ℕ × (Bool × ℕ)
    let cell' (a : ι') : Set (ℕ → ℝ) :=
      cell a.1 ∩ (cmd a.1 ⁻¹' {a.2.1}) ∩ (key a.1 a.2.1 ⁻¹' {a.2.2})
    let shell' (a : ι') := (shell a.1).applyClass p (ctl a.1 a.2.1) a.2.2 i
    letI : Countable ι := hCount
    have hle : tapePast i ≤ tapePast (i + 1) := tapePast.mono (Nat.le_succ i)
    have hcmd (j : ι) : Measurable[tapePast i] (cmd j) :=
      (shell j).strategyDeletion_measurable i (hRead j) S hS
    have hkey (j : ι) (k : Option ℕ) : Measurable[tapePast (i + 1)] (key j k) :=
      ((shell j).drawClass_measurable p (ctl j k)).comp
        (tapePast_measurable_coordinate (Nat.lt_succ_self i))
    refine ⟨ι', inferInstance, cell', shell', ?_, ?_, ?_, ?_⟩
    · intro a
      exact ((hle _ (hMeas a.1)).inter (hle _ (hcmd a.1 (measurableSet_singleton a.2.1)))).inter
        (hkey a.1 a.2.1 (measurableSet_singleton a.2.2))
    · intro a
      exact (shell a.1).read_applyClass p (ctl a.1 a.2.1) a.2.2 i (hRead a.1)
    · rintro ⟨j, k, b⟩ ω ⟨⟨hj, hk⟩, hb⟩
      change cmd j ω = k at hk
      change key j k ω = b at hb
      have hOld : refreshRun n G η t false S ω i = (shell j).render ω := hRender j ω hj
      change refreshStep n G η t false S ω i (refreshRun n G η t false S ω i) = _
      rw [hOld, refreshStep_applyCounterControl,
        counterStrategyInput_render, counterControl_render]
      change applyCounterControl p (ω i) ((shell j).render ω) (ctl j (cmd j ω)) =
        ((shell j).applyClass p (ctl j k) b i).render ω
      rw [hk, ← hb]
      exact ((shell j).render_applyClass p (ctl j k) i ω).symm
    · intro ω
      obtain ⟨j, hj⟩ := hCover ω
      exact ⟨(j, cmd j ω, key j (cmd j ω) ω), ⟨⟨hj, rfl⟩, rfl⟩⟩
/-- A history-independent observation of the selected control and current state
is measurable before the next tape draw. -/
theorem counterControl_observation_measurable {n : ℕ} {α : Type*} [MeasurableSpace α]
    (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) (hS : Measurable S) (i : ℕ)
    (observe : RefreshState n → CounterControl n → α)
    (hObserve : ∀ c ω a, observe (CounterShell.render c ω) a = observe c.state a) :
    Measurable[tapePast i] (fun ω =>
      let s := refreshRun n G η t false S ω i
      observe s (counterControl (initialMaxDegree n G) η t s
        (decodeDeleteResponse (S (counterStrategyInput s))))) := by
  classical
  obtain ⟨ι, hCount, cell, shell, hMeas, hRead, hRender, hCover⟩ := counterShellCover_refreshRun n G η t S hS i
  letI : Countable ι := hCount
  let cmd (j : ι) (ω : ℕ → ℝ) := decodeDeleteResponse (S ((shell j).strategyInput ω))
  let ctl (j : ι) (k : Option ℕ) := counterControl (initialMaxDegree n G) η t (shell j).state k
  intro s _
  have heq : {ω : ℕ → ℝ | (let a := refreshRun n G η t false S ω i
      observe a (counterControl (initialMaxDegree n G) η t a
        (decodeDeleteResponse (S (counterStrategyInput a))))) ∈ s} =
      ⋃ (j : ι), ⋃ (k : Option ℕ), ⋃ (_ : observe (shell j).state (ctl j k) ∈ s),
        cell j ∩ (cmd j ⁻¹' {k}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := hCover ω
      refine ⟨j, cmd j ω, ?_, hj, rfl⟩
      simpa only [hRender j ω hj, counterStrategyInput_render, counterControl_render, hObserve, ctl, cmd] using h
    · rintro ⟨j, k, hs, hj, hk⟩
      have hOld : refreshRun n G η t false S ω i = (shell j).render ω := hRender j ω hj
      rw [hOld, counterStrategyInput_render, counterControl_render, hObserve]
      change observe (shell j).state (ctl j (cmd j ω)) ∈ s
      rwa [hk]
  change MeasurableSet[tapePast i] {ω : ℕ → ℝ | (let a := refreshRun n G η t false S ω i
      observe a (counterControl (initialMaxDegree n G) η t a
        (decodeDeleteResponse (S (counterStrategyInput a))))) ∈ s}
  rw [heq]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    (hMeas j).inter ((shell j).strategyDeletion_measurable i (hRead j) S hS (measurableSet_singleton k))
end AdaptiveRefresh.Main
end
/- CounterDrawIncrement -/
section
namespace AdaptiveRefresh.Main
/-- The contribution to the estimated counter at v from a single incident draw. -/
noncomputable def counterDrawContribution {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (x : ℝ) : ℝ :=
  let edges := incident s.live u.val
  match incidentDraw edges x with
  | none => 0
  | some e => if v.val = (if e.u = u.val then e.v else e.u) then (edges.length : ℝ) else 0
/-- The diagonal increment after resetting the contracted vertex's coordinate. -/
noncomputable def counterDrawIncrement {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (x : ℝ) : ℝ :=
  (if v = u then 0 else (multiplicity s.live u.val v.val : ℝ)) -
    counterDrawContribution s u v x
theorem contract_counter_error_entry {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (isCounter : Bool) (x : ℝ) :
    (contract u isCounter false x s).trueCounter v -
        (contract u isCounter false x s).estimated v =
      (if v = u then 0 else s.trueCounter v - s.estimated v) +
        counterDrawIncrement s u v x := by
  classical
  cases hd : incidentDraw (incident s.live u.val) x with
  | none =>
    by_cases hv : v = u <;>
      simp [contract, counterDrawIncrement, counterDrawContribution, hd, hv,
        Function.update_apply] <;> ring
  | some e =>
    by_cases hv : v = u <;>
      simp [contract, counterDrawIncrement, counterDrawContribution, hd, hv,
        Function.update_apply] <;> ring
end AdaptiveRefresh.Main
end
/- CounterDrawBounds -/
section
namespace AdaptiveRefresh.Main
theorem multiplicity_le_incident_length (G : Graph) (u v : ℕ) :
    multiplicity G u v ≤ (incident G u).length := by
  let related (e : Edge) : Bool :=
    decide ((e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v))
  have h : G.filter related = (incident G u).filter related := by
    unfold incident
    rw [List.filter_filter]
    congr 1
    funext e
    by_cases hall : (e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v)
    · have hInc : e.u = u ∨ e.v = u := hall.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      simp only [related, hall, hInc, decide_true, Bool.and_self]
    · simp only [related, hall, decide_false]
      cases (decide (e.u = u ∨ e.v = u)) <;> rfl
  have he : multiplicity G u v = (G.filter related).length := by
    unfold multiplicity
    congr 1
    apply List.filter_congr
    intro e _
    simp [related, and_comm]
  rw [he, h]
  exact List.length_filter_le _ _
theorem counterDrawContribution_bounds {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (x : ℝ) :
    0 ≤ counterDrawContribution s u v x ∧
      counterDrawContribution s u v x ≤ ((incident s.live u.val).length : ℝ) := by
  classical
  cases hd : incidentDraw (incident s.live u.val) x with
  | none => simp [counterDrawContribution, hd]
  | some e =>
    by_cases h : v.val = (if e.u = u.val then e.v else e.u) <;>
      simp [counterDrawContribution, hd, h]
theorem counterDrawIncrement_abs_le {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (x : ℝ) (Δ : ℝ)
    (hdeg : ((incident s.live u.val).length : ℝ) ≤ Δ) :
    |counterDrawIncrement s u v x| ≤ Δ := by
  obtain ⟨hlo, hhi⟩ := counterDrawContribution_bounds s u v x
  have hmult : (multiplicity s.live u.val v.val : ℝ) ≤
      ((incident s.live u.val).length : ℝ) := by exact_mod_cast multiplicity_le_incident_length s.live u.val v.val
  have hzero : 0 ≤ (multiplicity s.live u.val v.val : ℝ) := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ ((incident s.live u.val).length : ℝ) := Nat.cast_nonneg _
  unfold counterDrawIncrement
  split <;> apply abs_le.mpr <;> constructor <;> linarith
theorem contract_trueCounter_le_previous_add_degree {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (isCounter exact : Bool) (x : ℝ) (Δ : ℝ)
    (hOld : 0 ≤ s.trueCounter v) (hdeg : ((incident s.live u.val).length : ℝ) ≤ Δ) :
    (contract u isCounter exact x s).trueCounter v ≤ s.trueCounter v + Δ := by
  have hΔ : 0 ≤ Δ := (Nat.cast_nonneg _).trans hdeg
  have hmult : (multiplicity s.live u.val v.val : ℝ) ≤ Δ :=
    (by exact_mod_cast multiplicity_le_incident_length s.live u.val v.val :
      (multiplicity s.live u.val v.val : ℝ) ≤ (incident s.live u.val).length).trans hdeg
  by_cases huv : v = u
  · subst v
    simpa [contract] using add_nonneg hOld hΔ
  · simp [contract, huv]
    linarith
end AdaptiveRefresh.Main
end
/- CounterMatrixRecurrence -/
section
namespace AdaptiveRefresh.Main
noncomputable def resetProjection {n : ℕ} (u : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => if v = u then 0 else 1)
theorem resetProjection_transpose {n : ℕ} (u : Fin n) :
    (resetProjection u).transpose = resetProjection u := by
  simp [resetProjection]
theorem resetProjection_diagonal {n : ℕ} (u : Fin n) (a : Fin n → ℝ) :
    resetProjection u * Matrix.diagonal a * (resetProjection u).transpose =
      Matrix.diagonal (fun v => if v = u then 0 else a v) := by
  rw [resetProjection_transpose]
  simp only [resetProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  by_cases h : v = u <;> simp [h]
theorem counterError_contract_matrix {n : ℕ} (s : RefreshState n) (u : Fin n)
    (flag : Bool) (x : ℝ) :
    counterError (contract u flag false x s) =
      resetProjection u * counterError s * (resetProjection u).transpose +
        Matrix.diagonal (fun v => counterDrawIncrement s u v x) := by
  unfold counterError
  rw [resetProjection_diagonal, Matrix.diagonal_add]
  congr 1
  funext v
  exact contract_counter_error_entry s u v flag x
/-- The predictable bound for the diagonal second moment has exactly the same
reset-and-add recurrence as the true counter, multiplied by the degree cap. -/
theorem trueCounter_contract_variance_matrix {n : ℕ} (s : RefreshState n) (u : Fin n)
    (flag : Bool) (x Δ : ℝ) :
    Matrix.diagonal (fun v => Δ * (contract u flag false x s).trueCounter v) =
      resetProjection u * Matrix.diagonal (fun v => Δ * s.trueCounter v) *
          (resetProjection u).transpose +
        Matrix.diagonal (fun v => if v = u then 0 else Δ * (multiplicity s.live u.val v.val : ℝ)) := by
  rw [resetProjection_diagonal, Matrix.diagonal_add]
  congr 1
  funext v
  by_cases h : v = u
  · simp [contract, h]
  · simp [contract, h, mul_add]
end AdaptiveRefresh.Main
end
/- CounterAccuracyBudget -/
section
namespace AdaptiveRefresh.Main
open AdaptiveRefresh.Main
private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact le_trans (le_max_left a b) (ih (max a b))
private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max bs (max a x))
    · exact ih hx
private lemma degree_le_initialMaxDegree (n : ℕ) (G : Graph) (u : Fin n) :
    degree n G u ≤ initialMaxDegree n G := by
  apply mem_le_foldl_max
  exact List.mem_ofFn.mpr ⟨u, rfl⟩
private lemma pairWeights_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]
end AdaptiveRefresh.Main
end
/- IncidentDrawIntegral -/
section
namespace AdaptiveRefresh.Main
open scoped BigOperators
open MeasureTheory
private def incidentBucket (d k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / d) (((k : ℝ) + 1) / d)
/-- Any scalar payoff of the sampled incident index has expectation equal to the
average of its values over the indices of the list. -/
theorem incidentDraw_index_integral (d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∫ x, f (min (Nat.floor (x * (d : ℝ))) (d - 1))
      ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))) =
       (d : ℝ)⁻¹ * ∑ k ∈ Finset.range d, f k := by
  classical
  let μ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  let loc (k : ℕ) : ℝ → ℝ := (incidentBucket d k).indicator (fun _ => f k)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  letI := hμ
  have hMeas (k : ℕ) : MeasurableSet (incidentBucket d k) := measurableSet_Ico
  have hInt (k : ℕ) : Integrable (loc k) μ := (integrable_const (f k)).indicator (hMeas k)
  have hAE : (fun x => f (min (Nat.floor (x * (d : ℝ))) (d - 1))) =ᵐ[μ]
      (fun x => ∑ k ∈ Finset.range d, loc k x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1))] with x hx
    let j := min (Nat.floor (x * (d : ℝ))) (d - 1)
    have hj : j < d := by
      have h := min_le_right (Nat.floor (x * (d : ℝ))) (d - 1)
      change j ≤ d - 1 at h
      omega
    have hxj : x ∈ incidentBucket d j :=
      (incidentDraw_index_bucket d j hj x hx).mp rfl
    rw [Finset.sum_eq_single j]
    · simp [loc, hxj, j]
    · intro k hk hkj
      have hnot : x ∉ incidentBucket d k := by
        intro h
        exact hkj ((incidentDraw_index_bucket d k (Finset.mem_range.mp hk) x hx).mpr h).symm
      simp [loc, hnot]
    · exact fun hh => False.elim (hh (Finset.mem_range.mpr hj))
  have hMass (k : ℕ) (hk : k ∈ Finset.range d) : μ.real (incidentBucket d k) = (d : ℝ)⁻¹ := by
    have htop : (((k : ℝ) + 1) / d) ≤ 1 := by
      rw [div_le_one hd0]
      exact_mod_cast (show k + 1 ≤ d by have := Finset.mem_range.mp hk; omega)
    have hsub : incidentBucket d k ⊆ Set.Ico (0 : ℝ) 1 := by
      intro x hx
      exact ⟨(by positivity : 0 ≤ (k : ℝ) / d).trans hx.1, hx.2.trans_le htop⟩
    rw [measureReal_def, show μ = (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) from rfl,
      Measure.restrict_apply (hMeas k), Set.inter_eq_left.mpr hsub, incidentBucket, Real.volume_Ico]
    have he : ((k : ℝ) + 1) / d - (k : ℝ) / d = (d : ℝ)⁻¹ := by ring
    rw [he, ENNReal.toReal_ofReal (by positivity)]
  calc
    _ = ∫ x, ∑ k ∈ Finset.range d, loc k x ∂μ := integral_congr_ae hAE
    _ = ∑ k ∈ Finset.range d, ∫ x, loc k x ∂μ :=
      integral_finset_sum _ (fun k _ => hInt k)
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show loc k = (incidentBucket d k).indicator (fun _ => f k) from rfl,
        integral_indicator_const _ (hMeas k), hMass k hk, smul_eq_mul]
end AdaptiveRefresh.Main
end
/- IncidentDrawMarkedMoments -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
open scoped BigOperators
/-- The mean and second moment of the update associated with a set of k marked
slots in a list of d incident edges. -/
theorem incidentDraw_marked_moments (d : ℕ) (hd : 0 < d)
    (good : Finset ℕ) (hGood : good ⊆ Finset.range d) :
    let μ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
    let y := fun x : ℝ => (good.card : ℝ) -
      if min (Nat.floor (x * (d : ℝ))) (d - 1) ∈ good then (d : ℝ) else 0
    (∫ x, y x ∂μ) = 0 ∧
      (∫ x, (y x) ^ 2 ∂μ) = (good.card : ℝ) * (d - (good.card : ℝ)) := by
  classical
  let k := (good.card : ℝ)
  let f (j : ℕ) : ℝ := k - if j ∈ good then (d : ℝ) else 0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hFilter : (Finset.range d).filter (fun j => j ∈ good) = good := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hGood h, h⟩⟩
  have hBadCount : ((Finset.range d).filter (fun j => j ∉ good)).card = d - good.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range d) (p := fun j => j ∈ good)
    rw [hFilter, Finset.card_range] at h
    omega
  have hk : good.card ≤ d := by simpa using Finset.card_le_card hGood
  have hsum (g : ℝ → ℝ) :
      (∑ j ∈ Finset.range d, g (f j)) =
        k * g (k - d) + ((d : ℝ) - k) * g k := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range d) (p := fun j => j ∈ good)]
    have h₁ : (∑ j ∈ (Finset.range d).filter (fun j => j ∈ good), g (f j)) = k * g (k - d) := by
      calc
        _ = ∑ _j ∈ (Finset.range d).filter (fun j => j ∈ good), g (k - d) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [f, (Finset.mem_filter.mp hj).2]
        _ = _ := by simp [hFilter, k, nsmul_eq_mul]
    have h₂ : (∑ j ∈ (Finset.range d).filter (fun j => j ∉ good), g (f j)) =
        ((d : ℝ) - k) * g k := by
      calc
        _ = ∑ _j ∈ (Finset.range d).filter (fun j => j ∉ good), g k := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [f, (Finset.mem_filter.mp hj).2]
        _ = _ := by simp [hBadCount, Nat.cast_sub hk, k, nsmul_eq_mul]
    rw [h₁, h₂]
  constructor
  · rw [show (∫ x, f (min (Nat.floor (x * (d : ℝ))) (d - 1))
        ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))) = _ from
        incidentDraw_index_integral d hd f]
    rw [show (∑ j ∈ Finset.range d, f j) = _ from hsum id]
    dsimp
    field_simp [hd'.ne'] <;> ring
  · change (∫ x, (f (min (Nat.floor (x * (d : ℝ))) (d - 1))) ^ 2
        ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))) = _
    rw [incidentDraw_index_integral d hd (fun j => (f j) ^ 2)]
    rw [show (∑ j ∈ Finset.range d, f j ^ 2) = _ from hsum (fun z => z ^ 2)]
    field_simp [hd'.ne'] <;> ring
end AdaptiveRefresh.Main
end
/- CounterMarkedConditional -/
section
namespace AdaptiveRefresh.Main
open MeasureTheory
noncomputable def markedIncidentIncrement (d : ℕ) (good : Finset ℕ) (x : ℝ) : ℝ :=
  (good.card : ℝ) - if min (Nat.floor (x * (d : ℝ))) (d - 1) ∈ good then (d : ℝ) else 0
theorem markedIncidentIncrement_measurable (d : ℕ) (good : Finset ℕ) :
    Measurable (markedIncidentIncrement d good) := by
  let F (j : ℕ) : ℝ := (good.card : ℝ) - if min j (d - 1) ∈ good then (d : ℝ) else 0
  exact (measurable_of_countable F).comp
    ((measurable_id.mul_const (d : ℝ)).nat_floor)
/-- Condition on the past at a fixed set of incident choices. Both conditional
moments are those of the corresponding uniform incident-edge draw. -/
theorem markedIncident_conditional_moments (i d : ℕ) (hd : 0 < d)
    (good : Finset ℕ) (hGood : good ⊆ Finset.range d) :
    (continuousTapeLaw[fun ω => markedIncidentIncrement d good (ω i) | tapePast i] =ᵐ[continuousTapeLaw]
      fun _ => 0) ∧
    (continuousTapeLaw[fun ω => (markedIncidentIncrement d good (ω i)) ^ 2 | tapePast i]
      =ᵐ[continuousTapeLaw] fun _ => (good.card : ℝ) * (d - (good.card : ℝ))) := by
  have hMeas := markedIncidentIncrement_measurable d good
  have hmom := incidentDraw_marked_moments d hd good hGood
  constructor
  · have h := continuousTapeLaw_condExp_fresh i (markedIncidentIncrement d good) hMeas
    have he : (∫ x, markedIncidentIncrement d good x
        ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))) = 0 := hmom.1
    rwa [he] at h
  · have h := continuousTapeLaw_condExp_fresh i (fun x => (markedIncidentIncrement d good x) ^ 2)
      (hMeas.pow_const 2)
    have he : (∫ x, (markedIncidentIncrement d good x) ^ 2
        ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))) =
        (good.card : ℝ) * (d - (good.card : ℝ)) := hmom.2
    rwa [he] at h
end AdaptiveRefresh.Main
end
/- CounterAdaptiveMoments -/
section
namespace AdaptiveRefresh.Main
open Filter MeasureTheory
/-- Conditional first and second moments when the past selects an incident-edge
sampling problem from a finite collection of possible configurations. -/
theorem predictableIncident_conditional_moments {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (i : ℕ)
    (pick : (ℕ → ℝ) → ι) (hPick : Measurable[tapePast i] pick)
    (degree : ι → ℕ) (good : ι → Finset ℕ)
    (hDegree : ∀ j, 0 < degree j) (hGood : ∀ j, good j ⊆ Finset.range (degree j)) :
    let Z := fun ω : ℕ → ℝ => markedIncidentIncrement (degree (pick ω)) (good (pick ω)) (ω i)
    (continuousTapeLaw[Z | tapePast i] =ᵐ[continuousTapeLaw] fun _ => 0) ∧
    (continuousTapeLaw[fun ω => (Z ω) ^ 2 | tapePast i] =ᵐ[continuousTapeLaw]
      fun ω => ((good (pick ω)).card : ℝ) * (degree (pick ω) - ((good (pick ω)).card : ℝ))) := by
  dsimp only
  let pay (j : ι) (ω : ℕ → ℝ) := markedIncidentIncrement (degree j) (good j) (ω i)
  have hMeas (j : ι) : Measurable (pay j) :=
    (markedIncidentIncrement_measurable (degree j) (good j)).comp (measurable_pi_apply i)
  have hB (j : ι) (ω : ℕ → ℝ) : |pay j ω| ≤ (degree j : ℝ) := by
    have hc : (0 : ℝ) ≤ (good j).card := Nat.cast_nonneg _
    have hk : (good j).card ≤ degree j := by simpa using Finset.card_le_card (hGood j)
    have hd : (0 : ℝ) ≤ degree j := Nat.cast_nonneg _
    have hkc : ((good j).card : ℝ) ≤ degree j := by exact_mod_cast hk
    unfold pay markedIncidentIncrement
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  have hInt (j : ι) : Integrable (pay j) continuousTapeLaw :=
    Integrable.of_bound (hMeas j).aestronglyMeasurable (degree j)
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hB j ω)
  have hInt2 (j : ι) : Integrable (fun ω => (pay j ω) ^ 2) continuousTapeLaw := by
    refine Integrable.of_bound ((hMeas j).pow_const 2).aestronglyMeasurable
      ((degree j : ℝ) ^ 2) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (abs_nonneg (pay j ω)) (hB j ω) 2
    simpa only [sq_abs] using h
  have hm (j : ι) := markedIncident_conditional_moments i (degree j) (hDegree j) (good j) (hGood j)
  exact ⟨conditionalExpectation_finite_choice continuousTapeLaw (tapePast i)
      (tapePast.le i) pick hPick pay hInt (fun _ => 0) (fun j => (hm j).1),
    conditionalExpectation_finite_choice continuousTapeLaw (tapePast i)
      (tapePast.le i) pick hPick (fun j ω => (pay j ω) ^ 2) hInt2
      (fun j => ((good j).card : ℝ) * (degree j - ((good j).card : ℝ))) (fun j => (hm j).2)⟩
end AdaptiveRefresh.Main
end
/- RefreshTranscriptReplay -/
section
namespace AdaptiveRefresh.Main
/-- The operation at a contraction, recorded without its random draws. A deletion
carries its original edge index, so the alphabet is finite even for arbitrary identities. -/
abbrev RefreshTranscriptOp (n m : ℕ) := Fin m ⊕ (Fin n × Bool)
/-- All pending samples have been executed at a transcript boundary. Each live
edge is tagged with the tape position of its last sample. -/
structure RefreshReplay where
  live : Graph
  tags : List (Edge × ℕ)
  next : ℕ
def RefreshReplay.initial (G : Graph) : RefreshReplay :=
  ⟨G, G.zipIdx, G.length⟩
def RefreshReplay.vertex {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length) : ℕ :=
  match op with
  | .inl k => G[k].u
  | .inr (v, _) => v
def RefreshReplay.isDegree {n m : ℕ} : RefreshTranscriptOp n m → Bool
  | .inl _ => false
  | .inr (_, counter) => !counter
def RefreshReplay.afterDeletion {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : Graph :=
  match op with
  | .inl k => s.live.filter (fun e => e.id ≠ G[k].id)
  | .inr _ => s.live
def onVertex (u : ℕ) (e : Edge) : Bool := decide (e.u = u ∨ e.v = u)
/-- A contraction uses the next tape cell. Its sampling batch begins one cell later. -/
def RefreshReplay.step {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : RefreshReplay :=
  let u := vertex G op
  let live := afterDeletion G op s
  let batch := incident live u
  ⟨live, s.tags.filter (fun e => !onVertex u e.1) ++ batch.zipIdx (s.next + 1),
    s.next + 1 + batch.length⟩
def RefreshReplay.coordinates (s : RefreshReplay) : Finset ℕ :=
  (s.tags.map Prod.snd).toFinset
def RefreshReplay.degreeBlock {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : Finset ℕ :=
  (s.tags.filter (fun e => onVertex (vertex G op) e.1) |>.map Prod.snd).toFinset
def RefreshReplay.degreeBlocks {n : ℕ} (G : Graph) :
    List (RefreshTranscriptOp n G.length) → RefreshReplay → List (Finset ℕ)
  | [], _ => []
  | op :: ops, s =>
    let rest := degreeBlocks G ops (step G op s)
    if isDegree op then degreeBlock G op s :: rest else rest
end AdaptiveRefresh.Main
end
/- RefreshSampleBatch -/
section
namespace AdaptiveRefresh.Main
/-- Deterministic edge samples at successive analytical tape indices. -/
noncomputable def sampledBatch (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (edges : Graph) : Graph := by
  classical
  exact ((edges.zipIdx k).filter (fun e => ω e.2 < p)).map
    (fun e => {e.1 with weight := p⁻¹})
private theorem sampledBatch_cons (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (e : Edge) (es : Graph) :
    sampledBatch p ω k (e :: es) =
      (if ω k < p then [{e with weight := p⁻¹}] else []) ++ sampledBatch p ω (k + 1) es := by
  classical
  by_cases h : ω k < p <;> simp [sampledBatch, List.zipIdx_cons, h]
/-- Observables needed when matching actual sampling steps to a fixed transcript. -/
structure RefreshBoundary {n : ℕ} (initial final : RefreshState n) (sampled : Graph) : Prop where
  stopped : final.stopped = false
  pending : final.pending = []
  live : final.live = initial.live
  sparsifier : final.H = initial.H ++ sampled
  refreshes : final.refreshes = initial.refreshes
  counterRepairs : final.counterRepairs = initial.counterRepairs
  deletions : final.deletions = initial.deletions
/-- The machine consumes consecutive tape entries until its pending list is empty.
There is no call to the repair or deletion rules during this interval. -/
theorem refreshRun_flushPending (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (exact : Bool) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (edges : Graph) (hpending : (refreshRun n G η t exact S ω i).pending = edges)
    (hstop : (refreshRun n G η t exact S ω i).stopped = false) :
    RefreshBoundary
      (refreshRun n G η t exact S ω i)
      (refreshRun n G η t exact S ω (i + edges.length))
      (sampledBatch (samplingRate η (initialMaxDegree n G) G.length) ω i edges) := by
  classical
  induction edges generalizing i with
  | nil =>
    simpa [sampledBatch] using (show RefreshBoundary
      (refreshRun n G η t exact S ω i) (refreshRun n G η t exact S ω i) [] from
      ⟨hstop, hpending, rfl, by simp, rfl, rfl, rfl⟩)
  | cons e es ih =>
    let s := refreshRun n G η t exact S ω i
    let u := refreshRun n G η t exact S ω (i + 1)
    let p := samplingRate η (initialMaxDegree n G) G.length
    let head : Graph := if ω i < p then [{e with weight := p⁻¹}] else []
    have hUpdate : u.pending = es ∧ u.stopped = false ∧ u.live = s.live ∧
        u.H = s.H ++ head ∧ u.refreshes = s.refreshes ∧
        u.counterRepairs = s.counterRepairs ∧ u.deletions = s.deletions := by
      have hEq : u = refreshStep n G η t exact S ω i s := rfl
      rw [hEq]
      change s.pending = e :: es at hpending
      change s.stopped = false at hstop
      simp only [refreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpending]
      by_cases h : ω i < p <;> simp [p, head, h, hstop]
    rcases hUpdate with ⟨hpend, hst, hlive, hH, hr, hc, hd⟩
    have tail := ih (i + 1) hpend hst
    rw [List.length_cons, show i + (es.length + 1) = (i + 1) + es.length by omega]
    rw [sampledBatch_cons]
    exact ⟨tail.stopped, tail.pending, tail.live.trans hlive,
      by rw [tail.sparsifier, hH, List.append_assoc], tail.refreshes.trans hr,
      tail.counterRepairs.trans hc, tail.deletions.trans hd⟩
end AdaptiveRefresh.Main
end
/- RefreshReplayGraph -/
section
namespace AdaptiveRefresh.Main
open RefreshReplay
/-- Reconstruct the sparsifier from the last sample coordinate of each live edge. -/
noncomputable def RefreshReplay.sparsifier (p : ℝ) (ω : ℕ → ℝ) (s : RefreshReplay) : Graph := by
  classical
  exact (s.tags.filter (fun e => ω e.2 < p)).map (fun e => {e.1 with weight := p⁻¹})
theorem RefreshReplay.step_sparsifier {n : ℕ} (p : ℝ) (ω : ℕ → ℝ)
    (G : Graph) (op : RefreshTranscriptOp n G.length) (s : RefreshReplay) :
    sparsifier p ω (step G op s) =
      removeIncident (sparsifier p ω s) (vertex G op) ++
        sampledBatch p ω (s.next + 1) (incident (afterDeletion G op s) (vertex G op)) := by
  classical
  simp only [sparsifier, step, List.filter_append, List.map_append, sampledBatch]
  congr 1
  unfold removeIncident
  rw [List.filter_map]
  simp only [List.filter_filter]
  congr 2
  funext e
  rcases e with ⟨e, k⟩
  simp only [Function.comp_apply, onVertex]
  by_cases hx : ω k < p <;> by_cases hu : e.u = vertex G op <;>
    by_cases hv : e.v = vertex G op <;> simp [hx, hu, hv]
end AdaptiveRefresh.Main
end
/- RefreshRecordOperation -/
section
namespace AdaptiveRefresh.Main
open RefreshReplay
def refreshOpDeletes {n m : ℕ} : RefreshTranscriptOp n m → ℕ
  | .inl _ => 1
  | .inr _ => 0
def refreshOpCounters {n m : ℕ} : RefreshTranscriptOp n m → ℕ
  | .inl _ => 0
  | .inr (_, b) => if b then 1 else 0
structure RecordedRefresh {n : ℕ} (G : Graph) (η : ℝ) (s u : RefreshState n)
    (op : RefreshTranscriptOp n G.length) : Prop where
  live : u.live = afterDeletion G op ⟨s.live, [], 0⟩
  sparsifier : u.H = removeIncident s.H (vertex G op)
  pending : u.pending = incident u.live (vertex G op)
  stopped : u.stopped = false
  refreshes : u.refreshes = s.refreshes + 1
  deletions : u.deletions = s.deletions + refreshOpDeletes op
  counterRepairs : u.counterRepairs = s.counterRepairs + refreshOpCounters op
  degreeTest : ∀ v : Fin n, isDegree op = true → v.val = vertex G op →
    η * initialMaxDegree n G / 2 < |degree n s.H v - degree n s.live v|
private theorem degreeChoice_degreeTest {n : ℕ} (η Δ : ℝ) (s : RefreshState n)
    (v : Fin n) (h : degreeChoice η Δ s = some v) :
    η * Δ / 2 < |degree n s.H v - degree n s.live v| := by
  classical
  unfold degreeChoice at h
  have hm := List.mem_of_head? h
  exact of_decide_eq_true (List.mem_filter.mp hm).2
/-- When a pending batch has finished, the next step either stops or records exactly
one contraction. The recorded deletion index refers to the initial edge list. -/
theorem refreshStep_recorded {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hstop : s.stopped = false) (hpend : s.pending = [])
    (hsub : s.live.Sublist G) :
    let u := refreshStep n G η t false S ω i s
    (u = {s with stopped := true}) ∨
      ∃ op, RecordedRefresh G η s u op ∧ (refreshOpDeletes op = 1 → s.deletions < t) := by
  classical
  dsimp only
  simp only [refreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpend]
  cases hc : counterChoice (initialMaxDegree n G) false s with
  | some v =>
    refine Or.inr ⟨.inr (v, true), ?_, by simp [refreshOpDeletes]⟩
    constructor <;> simp [vertex, afterDeletion, isDegree,
      contract, hstop, refreshOpDeletes, refreshOpCounters]
  | none =>
    cases hv : degreeChoice η (initialMaxDegree n G) s with
    | some v =>
      refine Or.inr ⟨.inr (v, false), ?_, by simp [refreshOpDeletes]⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp [vertex, afterDeletion, isDegree, contract, hstop,
        refreshOpDeletes, refreshOpCounters]
      intro w hw
      have he : w = v := Fin.ext hw
      subst w
      exact degreeChoice_degreeTest η (initialMaxDegree n G) s v hv
    | none =>
      by_cases hd : t ≤ s.deletions
      · simp [hd, hpend]
      · simp only [hd, ↓reduceIte]
        generalize hresp : S (s.history.1 ++ [s.H.length] ++
          s.H.flatMap (fun e => [e.id, e.u, e.v]), s.history.2.1 ++ s.H.map Edge.weight,
          s.history.2.2) = response
        rcases response with ⟨cmd, reals⟩
        rcases cmd with _ | ⟨tag, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        swap
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨id, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        rcases reals with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        simp only [Nat.zero_add]
        cases hfind : s.live.find? (fun e => e.id = id) with
        | none => simp [hfind, hpend]
        | some e =>
          by_cases hu : e.u < n
          · simp only [hfind, hu, ↓reduceDIte]
            have hm : e ∈ G := hsub.subset (List.mem_of_find?_eq_some hfind)
            have heid : e.id = id := by simpa using List.find?_some hfind
            obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
            refine Or.inr ⟨.inl ⟨k, hk⟩, ?_, fun _ => Nat.lt_of_not_ge hd⟩
            constructor <;> simp [vertex, afterDeletion, he, heid, isDegree, contract,
              hstop, refreshOpDeletes, refreshOpCounters]
          · simp [hfind, hu, hpend]
end AdaptiveRefresh.Main
end
/- RefreshReplayAgreement -/
section
namespace AdaptiveRefresh.Main
open RefreshReplay
/-- Agreement between an analytical run at a batch boundary and a fixed transcript. -/
structure ReplayAgrees {n : ℕ} (p : ℝ) (ω : ℕ → ℝ) (q : RefreshReplay)
    (s : RefreshState n) : Prop where
  stopped : s.stopped = false
  pending : s.pending = []
  live : s.live = q.live
  sparsifier : s.H = RefreshReplay.sparsifier p ω q
/-- A recorded contraction and its pending samples preserve replay agreement.
The count fields advance by the recorded operation. -/
theorem replayAgrees_step (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (q : RefreshReplay)
    (op : RefreshTranscriptOp n G.length)
    (h : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next))
    (ho : RecordedRefresh G η (refreshRun n G η t false S ω q.next)
      (refreshRun n G η t false S ω (q.next + 1)) op) :
    let s := refreshRun n G η t false S ω q.next
    let u := refreshRun n G η t false S ω (step G op q).next
    ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω (step G op q) u ∧
      u.refreshes = s.refreshes + 1 ∧
      u.deletions = s.deletions + refreshOpDeletes op ∧
      u.counterRepairs = s.counterRepairs + refreshOpCounters op := by
  let p := samplingRate η (initialMaxDegree n G) G.length
  let s := refreshRun n G η t false S ω q.next
  let v := refreshRun n G η t false S ω (q.next + 1)
  let batch := incident (afterDeletion G op q) (vertex G op)
  have hvLive : v.live = afterDeletion G op q := by
    change v.live = _
    rw [ho.live, h.live]
    cases op <;> rfl
  have hvpend : v.pending = batch := ho.pending.trans (congrArg (fun g => incident g (vertex G op)) hvLive)
  have flush := refreshRun_flushPending n G η t false S ω (q.next + 1) batch hvpend ho.stopped
  refine ⟨⟨flush.stopped, flush.pending, flush.live.trans hvLive, ?_⟩,
    flush.refreshes.trans ho.refreshes, flush.deletions.trans ho.deletions,
    flush.counterRepairs.trans ho.counterRepairs⟩
  change (refreshRun n G η t false S ω (q.next + 1 + batch.length)).H =
    RefreshReplay.sparsifier p ω (step G op q)
  rw [flush.sparsifier, ho.sparsifier, h.sparsifier, step_sparsifier]
end AdaptiveRefresh.Main
end
/- CounterBarrier -/
section
namespace AdaptiveRefresh.Main
/-- The first index whose state fails at least one of the three continuation checks,
or the end of the finite analysis horizon. -/
noncomputable def counterBarrier {State : Type*} (run : ℕ → State) (N : ℕ)
    (before active withinBudget : State → Prop) : ℕ := by
  classical
  exact Nat.findGreatest (fun i =>
    ∀ j < i, withinBudget (run j) ∧ before (run j) ∧ active (run j)) N
/-- If a tight error bound prevents budget crossing, establishing it up to the first
barrier suffices throughout the relevant horizon. -/
theorem counterBarrier_lift {State : Type*} (run : ℕ → State) (N : ℕ)
    (before active withinBudget accurate : State → Prop)
    (hBefore : ∀ j i, j ≤ i → before (run i) → before (run j))
    (hAbsorb : ∀ j i, j ≤ i → ¬ active (run j) → run i = run j)
    (hBudget : ∀ i, accurate (run i) → withinBudget (run i))
    (hAccurate : ∀ i ≤ counterBarrier run N before active withinBudget, accurate (run i)) :
    ∀ i ≤ N, before (run i) → accurate (run i) := by
  classical
  let P : ℕ → Prop := fun i => ∀ j < i,
    withinBudget (run j) ∧ before (run j) ∧ active (run j)
  let k := counterBarrier run N before active withinBudget
  have hPrior : P k := by
    change P (Nat.findGreatest P N)
    exact Nat.findGreatest_spec (Nat.zero_le N) (show P 0 by simp [P])
  intro i hi hbefore
  by_cases hik : i ≤ k
  · exact hAccurate i hik
  · have hik' : k < i := Nat.lt_of_not_ge hik
    have hkAcc := hAccurate k le_rfl
    have hkInactive : ¬ active (run k) := by
      intro hkActive
      have hNext : P (k + 1) := by
        intro j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | rfl
        · exact hPrior j hjk
        · exact ⟨hBudget k hkAcc, hBefore k i (Nat.le_of_lt hik') hbefore, hkActive⟩
      have hMax : k + 1 ≤ k := by
        change k + 1 ≤ Nat.findGreatest P N
        exact Nat.le_findGreatest (by omega) hNext
      omega
    rwa [hAbsorb k i (Nat.le_of_lt hik') hkInactive]
/-- Before the barrier, continuation succeeds at every preceding index. -/
theorem counterBarrier_previous {State : Type*} (run : ℕ → State) (N : ℕ)
    (before active withinBudget : State → Prop) {i : ℕ}
    (hi : i < counterBarrier run N before active withinBudget) :
    withinBudget (run i) ∧ before (run i) ∧ active (run i) := by
  classical
  let P : ℕ → Prop := fun i => ∀ j < i,
    withinBudget (run j) ∧ before (run j) ∧ active (run j)
  have h : P (Nat.findGreatest P N) :=
    Nat.findGreatest_spec (Nat.zero_le N) (show P 0 by simp [P])
  exact h i hi
end AdaptiveRefresh.Main
end
/- CounterProofHorizon -/
section
namespace AdaptiveRefresh.Main
open RefreshReplay
private theorem refreshStep_bounds {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hsub : s.live.Sublist G) (hdel : s.deletions ≤ t) :
    let u := refreshStep n G η t false S ω i s
    u.live.Sublist G ∧ u.deletions ≤ t ∧ s.refreshes ≤ u.refreshes := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | nil =>
      rcases refreshStep_recorded G η t S ω i s hst hpend hsub with h | ⟨op, ho, hallowed⟩
      · simp [h, hsub, hdel]
      · refine ⟨?_, ?_, by rw [ho.refreshes]; omega⟩
        · rw [ho.live]
          cases op with
          | inl k => exact List.filter_sublist.trans hsub
          | inr _ => exact hsub
        · rw [ho.deletions]
          cases op with
          | inl k => have h := hallowed rfl; simp only [refreshOpDeletes]; omega
          | inr _ => simpa [refreshOpDeletes] using hdel
    | cons _ _ => simp [refreshStep, hst, hpend, hsub, hdel]
  · simp [refreshStep, hst, hsub, hdel]
theorem refreshRun_live_deletion_bounds (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t false S ω i
    s.live.Sublist G ∧ s.deletions ≤ t := by
  induction i with
  | zero => simp [refreshRun]
  | succ i ih =>
    exact ⟨(refreshStep_bounds G η t S ω i _ ih.1 ih.2).1,
      (refreshStep_bounds G η t S ω i _ ih.1 ih.2).2.1⟩
end AdaptiveRefresh.Main
end
/- CounterStopPrefix -/
section
namespace AdaptiveRefresh.Main
theorem counterBarrier_lt_iff {State : Type*} (run : ℕ → State) (N i : ℕ)
    (before active withinBudget : State → Prop) :
    i < counterBarrier run N before active withinBudget ↔
      i < N ∧ ∀ j ≤ i, withinBudget (run j) ∧ before (run j) ∧ active (run j) := by
  classical
  constructor
  · intro h
    have hMax : counterBarrier run N before active withinBudget ≤ N := by
      unfold counterBarrier
      exact Nat.findGreatest_le _
    exact ⟨h.trans_le hMax, fun j hj =>
      counterBarrier_previous run N before active withinBudget (hj.trans_lt h)⟩
  · rintro ⟨hi, h⟩
    unfold counterBarrier
    exact Nat.le_findGreatest hi (fun j hj => h j (Nat.le_of_lt_succ hj))
theorem counterStop_lt_iff {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    i < counterStop n G η t S ω ↔
      i < 8 * G.length ^ 2 ∧ ∀ j ≤ i,
        let s := refreshRun n G η t false S ω j
        (∀ v, s.trueCounter v ≤ 44 * initialMaxDegree n G * Real.log G.length) ∧
        BeforeRefreshHorizon G.length s ∧ s.stopped = false := by
  let run := refreshRun n G η t false S ω
  let before : RefreshState n → Prop := BeforeRefreshHorizon G.length
  let active (s : RefreshState n) : Prop := s.stopped = false
  let within (s : RefreshState n) : Prop :=
    ∀ v, s.trueCounter v ≤ 44 * initialMaxDegree n G * Real.log G.length
  have he : counterBarrier run (8 * G.length ^ 2) before active within = counterStop n G η t S ω := by
    unfold counterBarrier counterStop
    congr 1
  rw [← he]
  exact counterBarrier_lt_iff run _ i before active within
end AdaptiveRefresh.Main
end
/- RefreshDegreeIdentity -/
section
namespace AdaptiveRefresh.Main
theorem pairWeights_sum_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).map Edge.weight).sum := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then e.weight else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv⟩
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then e.weight else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then e.weight else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]
theorem degree_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    degree n L u = ((incident L u.val).map Edge.weight).sum := by
  exact pairWeights_sum_eq_incident_weight n L hL u
end AdaptiveRefresh.Main
end
/- RefreshTranscriptCounting -/
section
namespace AdaptiveRefresh.Main
open scoped BigOperators
private theorem incident_weight_of_unweighted (G : Graph) (hw : ∀ e ∈ G, e.weight = 1) :
    (G.map Edge.weight).sum = (G.length : ℝ) := by
  induction G with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hw e (by simp), ih (fun f hf => hw f (by simp [hf])), add_comm]
theorem degree_of_live_supported_le_initial (n : ℕ) (G H : Graph) (v : Fin n)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hsub : H.Sublist G) :
    degree n H v ≤ initialMaxDegree n G := by
  have hv (L : Graph) (hL : L.Sublist G) : degree n L v = ((incident L v.val).length : ℝ) := by
    rw [degree_eq_incident_weight n _ (fun e he =>
      let he' := hG.2 e (hL.subset he)
      ⟨he'.1, he'.2.1, he'.2.2.1⟩)]
    exact incident_weight_of_unweighted _ (fun e he => hw e (hL.subset (List.mem_filter.mp he).1))
  have hle : degree n H v ≤ degree n G v := by
    rw [hv H hsub, hv G (List.Sublist.refl G)]
    exact_mod_cast (hsub.filter _).length_le
  have hmem : degree n G v ∈ List.ofFn (degree n G) := List.mem_ofFn.mpr ⟨v, rfl⟩
  apply hle.trans
  unfold initialMaxDegree
  generalize (List.ofFn (degree n G)) = degrees at hmem ⊢
  have hfold (L : List ℝ) (a : ℝ) : a ≤ L.foldl max a := by
    induction L generalizing a with
    | nil => rfl
    | cons x xs ih => exact (le_max_left a x).trans (ih _)
  have ha (L : List ℝ) (a x : ℝ) (hx : x ∈ L) : x ≤ L.foldl max a := by
    induction L generalizing a with
    | nil => simp at hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | h
      · exact (le_max_right a x).trans (hfold ys _)
      · exact ih _ h
  exact ha degrees 0 _ hmem
end AdaptiveRefresh.Main
end
/- CounterStoppedCoefficientsCheck -/
section
namespace AdaptiveRefresh.Main
private def succSlot : ℕ ↪ ℕ := ⟨Nat.succ, fun {_ _} h => Nat.succ.inj h⟩
/-- Indices of the elements satisfying a test, preserving separate parallel edge identities. -/
def markedSlots {A : Type*} (test : A → Bool) : List A → Finset ℕ
  | [] => ∅
  | a :: as =>
    let rest := (markedSlots test as).map succSlot
    if test a then insert 0 rest else rest
theorem mem_markedSlots {A : Type*} (test : A → Bool) (xs : List A) (j : ℕ) :
    j ∈ markedSlots test xs ↔ ∃ x, xs[j]? = some x ∧ test x = true := by
  induction xs generalizing j with
  | nil => simp [markedSlots]
  | cons a as ih =>
    cases j with
    | zero => cases h : test a <;> simp [markedSlots, h, Finset.mem_map, succSlot]
    | succ j =>
      have hmap : j.succ ∈ (markedSlots test as).map succSlot ↔ j ∈ markedSlots test as := by
        rw [Finset.mem_map]
        exact ⟨fun ⟨k, hk, he⟩ => succSlot.injective he ▸ hk, fun hj => ⟨j, hj, rfl⟩⟩
      cases h : test a <;> simp [markedSlots, h, hmap, ih]
theorem markedSlots_card {A : Type*} (test : A → Bool) (xs : List A) :
    (markedSlots test xs).card = (xs.filter test).length := by
  induction xs with
  | nil => simp [markedSlots]
  | cons a as ih =>
    have hz : 0 ∉ (markedSlots test as).map succSlot := by simp [Finset.mem_map, succSlot, Function.Embedding.coeFn_mk]
    cases h : test a <;> simp [markedSlots, h, hz, Finset.card_insert_of_notMem, ih]
noncomputable def incidentNeighborSlots {n : ℕ}
    (s : RefreshState n) (u v : Fin n) : Finset ℕ :=
  markedSlots (fun e => decide (v.val = (if e.u = u.val then e.v else e.u)))
    (incident s.live u.val)
theorem incidentNeighborSlots_subset {n : ℕ} (s : RefreshState n) (u v : Fin n) :
    incidentNeighborSlots s u v ⊆ Finset.range (incident s.live u.val).length := by
  intro j hj
  obtain ⟨e, he, _⟩ := (mem_markedSlots _ _ _).mp hj
  exact Finset.mem_range.mpr ((List.getElem?_eq_some_iff.mp he).choose)
theorem incidentNeighborSlots_card {n : ℕ} (s : RefreshState n) (u v : Fin n) :
    (incidentNeighborSlots s u v).card = multiplicity s.live u.val v.val := by
  classical
  unfold incidentNeighborSlots multiplicity
  rw [markedSlots_card, incident, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  by_cases h : e.u = u.val <;> by_cases h' : e.v = u.val <;>
    simp [h, h', eq_comm]
theorem incidentNeighborSlots_self {n : ℕ} (s : RefreshState n) (u : Fin n)
    (hLoop : ∀ e ∈ s.live, e.u ≠ e.v) : incidentNeighborSlots s u u = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [incidentNeighborSlots_card]
  unfold multiplicity
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨hm, ht⟩ := List.mem_filter.mp he
  have h : e.u = u.val ∧ e.v = u.val := by simpa using ht
  exact hLoop e hm (h.1.trans h.2.symm)
theorem counterDrawIncrement_marked {n : ℕ} (s : RefreshState n) (u v : Fin n)
    (x : ℝ) (hd : 0 < (incident s.live u.val).length)
    (hLoop : ∀ e ∈ s.live, e.u ≠ e.v) :
    counterDrawIncrement s u v x =
      markedIncidentIncrement (incident s.live u.val).length (incidentNeighborSlots s u v) x := by
  classical
  let E := incident s.live u.val
  let j := min (Nat.floor (x * (E.length : ℝ))) (E.length - 1)
  have hj : j < E.length := by
    have h := min_le_right (Nat.floor (x * (E.length : ℝ))) (E.length - 1)
    change j ≤ E.length - 1 at h
    change 0 < E.length at hd
    omega
  let e := E[j]
  have he : incidentDraw E x = some e := by
    unfold incidentDraw
    change E[j]? = some e
    rw [List.getElem?_eq_getElem hj]
  have hslot : j ∈ incidentNeighborSlots s u v ↔
      v.val = (if e.u = u.val then e.v else e.u) := by
    unfold incidentNeighborSlots
    rw [mem_markedSlots]
    change (∃ y, E[j]? = some y ∧ _) ↔ _
    rw [List.getElem?_eq_getElem hj]
    change (∃ y, some e = some y ∧ _) ↔ _
    simp
  have hcard : (if v = u then 0 else (multiplicity s.live u.val v.val : ℝ)) =
      ((incidentNeighborSlots s u v).card : ℝ) := by
    by_cases huv : v = u
    · subst v
      simp [incidentNeighborSlots_self s u hLoop]
    · simp [huv, incidentNeighborSlots_card]
  unfold counterDrawIncrement markedIncidentIncrement counterDrawContribution
  rw [hcard]
  change _ - (match incidentDraw E x with
       | none => 0
       | some e => if v.val = (if e.u = u.val then e.v else e.u) then (E.length : ℝ) else 0) =
    _ - if j ∈ incidentNeighborSlots s u v then (E.length : ℝ) else 0
  rw [he]
  simp [hslot]
end AdaptiveRefresh.Main
end
/- CounterStoppedCoefficientsCheck -/
section
namespace AdaptiveRefresh.Main
open Filter MeasureTheory
noncomputable def counterRunControl {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := refreshRun n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))
theorem counterStop_predictable {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (hS : Measurable S) (i : ℕ) :
    MeasurableSet[tapePast i] {ω | i < counterStop n G η t S ω} := by
  classical
  let ok (s : RefreshState n) : Prop :=
    (∀ v, s.trueCounter v ≤ 44 * initialMaxDegree n G * Real.log G.length) ∧
      BeforeRefreshHorizon G.length s ∧ s.stopped = false
  let q (j : ℕ) (ω : ℕ → ℝ) : Bool := decide (ok (refreshRun n G η t false S ω j))
  have hq (j : ℕ) : Measurable[tapePast j] (q j) :=
    counterControl_observation_measurable G η t S hS j
      (fun s _ => decide (ok s)) (fun _ _ _ => rfl)
  letI : MeasurableSpace (ℕ → ℝ) := tapePast i
  have he : {ω | i < counterStop n G η t S ω} =
      {ω | i < 8 * G.length ^ 2} ∩ ⋂ j : Set.Iic i, q j ⁻¹' {true} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, q, decide_eq_true_eq]
    rw [counterStop_lt_iff]
    exact and_congr_right (fun _ => ⟨fun h j => h j j.property, fun h j hj => h ⟨j, hj⟩⟩)
  rw [he]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun j =>
      (tapePast.mono j.property) _ ((hq j) (measurableSet_singleton true)))
noncomputable def counterDrawProblemSpace (m : ℕ) : Finset (ℕ × Finset ℕ) :=
  (Finset.Icc 1 (m + 1) ×ˢ (Finset.range (m + 1)).powerset).filter
    (fun q => q.2 ⊆ Finset.range q.1)
abbrev CounterDrawProblem (m : ℕ) := ↥(counterDrawProblemSpace m)
instance (m : ℕ) : MeasurableSpace (CounterDrawProblem m) := ⊤
instance (m : ℕ) : DiscreteMeasurableSpace (CounterDrawProblem m) := by
  change @DiscreteMeasurableSpace (CounterDrawProblem m) ⊤
  infer_instance
noncomputable def counterNoDraw (m : ℕ) : CounterDrawProblem m :=
  ⟨(1, ∅), by simp [counterDrawProblemSpace]⟩
noncomputable instance (m : ℕ) : Fintype (CounterDrawProblem m) := FinsetCoe.fintype _
theorem counterDrawProblem_degree_pos {m : ℕ} (q : CounterDrawProblem m) : 0 < q.val.1 := by
  have h := (Finset.mem_Icc.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp q.property).1).1).1
  omega
noncomputable def counterRepairInput {n : ℕ} (s : RefreshState n) (id : Option ℕ) :
    RefreshState n :=
  match id with
  | none => s
  | some id => counterWithDeletion s id
theorem counterRepairInput_sublist {n : ℕ} (s : RefreshState n) (id : Option ℕ) :
    (counterRepairInput s id).live.Sublist s.live := by
  cases id
  · exact List.Sublist.refl _
  · exact List.filter_sublist
noncomputable def counterProblemOfControl {n : ℕ} (m : ℕ) (v : Fin n) (s : RefreshState n) :
    CounterControl n → CounterDrawProblem m
  | .refresh u _ id =>
    let a := counterRepairInput s id
    let d := (incident a.live u.val).length
    if hd : 0 < d ∧ d ≤ m then
      ⟨(d, incidentNeighborSlots a u v), by
        refine Finset.mem_filter.mpr ⟨?_, incidentNeighborSlots_subset a u v⟩
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨hd.1, hd.2.trans (Nat.le_succ m)⟩,
          Finset.mem_powerset.mpr ?_⟩
        exact (incidentNeighborSlots_subset a u v).trans (Finset.range_mono (hd.2.trans (Nat.le_succ m)))⟩
    else counterNoDraw m
  | _ => counterNoDraw m
theorem counterDrawProblem_slots {m : ℕ} (q : CounterDrawProblem m) :
    q.val.2 ⊆ Finset.range q.val.1 :=
  (Finset.mem_filter.mp q.property).2
noncomputable def counterDrawChoice {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (v : Fin n) (ω : ℕ → ℝ) : CounterDrawProblem G.length :=
  if i < counterStop n G η t S ω then
    counterProblemOfControl G.length v (refreshRun n G η t false S ω i)
      (counterRunControl G η t S i ω)
  else counterNoDraw G.length
theorem counterDrawChoice_predictable {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (hS : Measurable S) (i : ℕ) (v : Fin n) :
    Measurable[tapePast i] (counterDrawChoice G η t S i v) := by
  classical
  unfold counterDrawChoice
  refine Measurable.ite (counterStop_predictable G η t S hS i) ?_ measurable_const
  exact counterControl_observation_measurable G η t S hS i
    (counterProblemOfControl G.length v) (by
      intro c ω a
      cases a with
      | refresh u flag id => cases id <;> rfl
      | idle | stop | sample => rfl)
end AdaptiveRefresh.Main
end
/- CounterStoppedCoefficientsCheck -/
section
namespace AdaptiveRefresh.Main
open Filter MeasureTheory
open Filter MeasureTheory
noncomputable def counterVariancePayoff {n : ℕ} (s : RefreshState n) (u v : Fin n) (Δ : ℝ) : ℝ :=
  if v = u then 0 else Δ * (multiplicity s.live u.val v.val : ℝ)
noncomputable def counterWeightedTrue {n : ℕ} (Δ : ℝ) (s : RefreshState n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => Δ * s.trueCounter v)
end AdaptiveRefresh.Main
end
/- CounterStoppedCoefficientsCheck -/
section
namespace AdaptiveRefresh.Main
open Filter MeasureTheory
open Filter MeasureTheory
variable {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
local notation "Δ" => initialMaxDegree n G
local notation "run" => fun ω => refreshRun n G η t false S ω
local notation "stopAt" => counterStop n G η t S
noncomputable def stoppedCounterObservation {α : Type*} (base : α)
    (observe : RefreshState n → CounterControl n → α) (i : ℕ) (ω : ℕ → ℝ) : α :=
  if i < stopAt ω then
    observe (run ω i) (counterRunControl G η t S i ω)
  else base
theorem stoppedCounterObservation_predictable {α : Type*} [MeasurableSpace α]
    (hS : Measurable S) (base : α) (observe : RefreshState n → CounterControl n → α)
    (hObserve : ∀ c ω a, observe (CounterShell.render c ω) a = observe c.state a) (i : ℕ) :
    Measurable[tapePast i] (stoppedCounterObservation G η t S base observe i) := by
  unfold stoppedCounterObservation
  exact Measurable.ite (counterStop_predictable G η t S hS i)
    (counterControl_observation_measurable G η t S hS i observe hObserve) measurable_const
noncomputable def counterProjection (i : ℕ) (ω : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  stoppedCounterObservation G η t S 1 (fun _ a =>
    match a with
    | .refresh u _ _ => resetProjection u
    | _ => 1) i ω
noncomputable def counterVariance (i : ℕ) (ω : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v =>
    stoppedCounterObservation G η t S 0 (fun s a =>
      match a with
      | .refresh u _ id => counterVariancePayoff (counterRepairInput s id) u v Δ
      | _ => 0) i ω)
noncomputable def counterInnovationEntry (i : ℕ) (v : Fin n) (ω : ℕ → ℝ) : ℝ :=
  let q := counterDrawChoice G η t S i v ω
  markedIncidentIncrement q.val.1 q.val.2 (ω i)
noncomputable def counterInnovation (i : ℕ) (ω : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => counterInnovationEntry G η t S i v ω)
theorem counterRepairInput_incident_sublist (ω : ℕ → ℝ) (i : ℕ) (u : Fin n) (id : Option ℕ) :
    (incident (counterRepairInput (run ω i) id).live u.val).Sublist (incident G u.val) :=
  ((counterRepairInput_sublist (run ω i) id).trans
    (refreshRun_live_deletion_bounds n G η t S ω i).1).filter _
theorem counterRepairInput_loopless (hctx : SamplingContext n G η) (ω : ℕ → ℝ) (i : ℕ)
    (id : Option ℕ) : ∀ e ∈ (counterRepairInput (run ω i) id).live, e.u ≠ e.v :=
  fun e he => (hctx.1.2 e (((counterRepairInput_sublist (run ω i) id).trans
    (refreshRun_live_deletion_bounds n G η t S ω i).1).subset he)).2.2.1
theorem counterRepairInput_incident_length_le_degree (hctx : SamplingContext n G η) (i : ℕ)
    (ω : ℕ → ℝ) (u : Fin n) (id : Option ℕ) :
    ((incident (counterRepairInput (run ω i) id).live u.val).length : ℝ) ≤ Δ := by
  let L := (counterRepairInput (run ω i) id).live
  have hL : L.Sublist G := (counterRepairInput_sublist (run ω i) id).trans
    (refreshRun_live_deletion_bounds n G η t S ω i).1
  have he : (incident L u.val).map Edge.weight = List.replicate (incident L u.val).length 1 := by
    rw [← List.map_const']
    apply List.map_congr_left
    intro e he
    exact hctx.2.1 e (hL.subset (List.mem_filter.mp he).1)
  have hdeg := degree_eq_incident_weight n L (fun e he => by
    have hh := hctx.1.2 e (hL.subset he)
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩) u
  rw [he, List.sum_replicate, nsmul_eq_mul, mul_one] at hdeg
  change ((incident L u.val).length : ℝ) ≤ Δ
  rw [← hdeg]
  exact degree_of_live_supported_le_initial n G L u hctx.1 hctx.2.1 hL
theorem counterDrawIncrement_zero_degree {s : RefreshState n} {u v : Fin n} (x : ℝ)
    (hd : (incident s.live u.val).length = 0) : counterDrawIncrement s u v x = 0 := by
  have hm : multiplicity s.live u.val v.val = 0 :=
    Nat.eq_zero_of_le_zero (hd ▸ multiplicity_le_incident_length s.live u.val v.val)
  have he : incident s.live u.val = [] := List.length_eq_zero_iff.mp hd
  simp [counterDrawIncrement, counterDrawContribution, hm, he, incidentDraw, apply_ite]
theorem counterInnovationEntry_agrees (hctx : SamplingContext n G η) (i : ℕ) (ω : ℕ → ℝ) (v : Fin n) :
    counterInnovationEntry G η t S i v ω =
      stoppedCounterObservation G η t S 0 (fun s a =>
        match a with
        | .refresh u _ id => counterDrawIncrement (counterRepairInput s id) u v (ω i)
        | _ => 0) i ω := by
  classical
  unfold counterInnovationEntry counterDrawChoice stoppedCounterObservation
  dsimp only
  by_cases hi : i < stopAt ω
  · rw [if_pos hi, if_pos hi]
    cases h : counterRunControl G η t S i ω with
    | idle | stop | sample => simp [counterProblemOfControl, counterNoDraw, markedIncidentIncrement]
    | refresh u flag id =>
      have hb : (incident (counterRepairInput (run ω i) id).live u.val).length ≤ G.length :=
        (counterRepairInput_incident_sublist G η t S ω i u id).length_le.trans (List.length_filter_le _ _)
      simp only [counterProblemOfControl]
      split
      · rename_i hd
        exact (counterDrawIncrement_marked _ _ _ _ hd.1
          (counterRepairInput_loopless G η t S hctx ω i id)).symm
      · rename_i hd
        have hz : (incident (counterRepairInput (refreshRun n G η t false S ω i) id).live u.val).length = 0 := by
          dsimp only at hb
          omega
        rw [counterDrawIncrement_zero_degree _ hz]
        simp [counterNoDraw, markedIncidentIncrement]
  · simp [hi, counterNoDraw, markedIncidentIncrement]
theorem counterInnovationEntry_moments (hS : Measurable S) (i : ℕ) (v : Fin n) :
    let z := counterInnovationEntry G η t S i v
    let q := counterDrawChoice G η t S i v
    (continuousTapeLaw[z | tapePast i] =ᵐ[continuousTapeLaw] fun _ => 0) ∧
    (continuousTapeLaw[fun ω => (z ω) ^ 2 | tapePast i] =ᵐ[continuousTapeLaw]
      fun ω => ((q ω).val.2.card : ℝ) * ((q ω).val.1 - ((q ω).val.2.card : ℝ))) :=
  predictableIncident_conditional_moments i (counterDrawChoice G η t S i v)
    (counterDrawChoice_predictable G η t S hS i v) (fun q => q.val.1) (fun q => q.val.2)
    counterDrawProblem_degree_pos counterDrawProblem_slots
theorem counterInnovationEntry_measurable (hS : Measurable S) (i : ℕ) (v : Fin n) :
    Measurable[tapePast (i + 1)] (counterInnovationEntry G η t S i v) := by
  classical
  let q := counterDrawChoice G η t S i v
  letI : MeasurableSpace (ℕ → ℝ) := tapePast (i + 1)
  have hq : Measurable q :=
    (counterDrawChoice_predictable G η t S hS i v).mono (tapePast.mono (Nat.le_succ i)) le_rfl
  have hx : Measurable (fun ω : ℕ → ℝ => ω i) :=
    tapePast_measurable_coordinate (Nat.lt_succ_self i)
  let f (a : CounterDrawProblem G.length) (ω : ℕ → ℝ) :=
    markedIncidentIncrement a.val.1 a.val.2 (ω i)
  have hf (a : CounterDrawProblem G.length) : Measurable (f a) :=
    (markedIncidentIncrement_measurable a.val.1 a.val.2).comp hx
  intro s hs
  change MeasurableSet ((fun ω => f (q ω) ω) ⁻¹' s)
  have he : (fun ω => f (q ω) ω) ⁻¹' s =
      ⋃ a, (q ⁻¹' {a}) ∩ (f a ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨q ω, rfl, h⟩, fun ⟨a, ha, h⟩ => ha.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => (hq (measurableSet_singleton a)).inter (hf a hs)
end AdaptiveRefresh.Main
end
/- BudgetAnalysisDeterministic -/
section
namespace BudgetAnalysis
open scoped Matrix.Norms.L2Operator
open MeasureTheory AdaptiveRefresh.Main
set_option autoImplicit false
def decodeDeleteCommand (cmd : List ℕ) : Option ℕ :=
  match cmd with
  | [1, id] => some id
  | _ => none
def decodeDeleteResponse (out : EncodedUpdate) : Option ℕ :=
  if out.2.length = 0 then decodeDeleteCommand out.1 else none
/-- Deterministic work chosen before reading the next tape entry. -/
inductive CounterControl (n : ℕ) where
  | idle
  | stop
  | sample (edge : Edge) (rest : Graph)
  | refresh (vertex : Fin n) (isCounter : Bool) (deletion : Option ℕ)
noncomputable def counterControl {n : ℕ} (Δ η : ℝ) (t : ℕ)
    (s : RefreshState n) (command : Option ℕ) : CounterControl n :=
  if s.stopped then .idle else
    match s.pending with
    | e :: es => .sample e es
    | [] =>
      match counterChoice Δ false s with
      | some u => .refresh u true none
      | none =>
        match degreeChoice η Δ s with
        | some u => .refresh u false none
        | none =>
          if t ≤ s.deletions then .stop else
            match command with
            | none => .stop
            | some id =>
              match s.live.find? (fun e => e.id = id) with
              | none => .stop
              | some e => if hu : e.u < n then .refresh ⟨e.u, hu⟩ false (some id) else .stop
def counterStrategyInput {n : ℕ} (s : RefreshState n) : History :=
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)
def counterWithDeletion {n : ℕ} (s : RefreshState n) (id : ℕ) : RefreshState n :=
  let hist := counterStrategyInput s
  {s with
    live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1,
    history := (hist.1 ++ [1, id], hist.2.1, hist.2.2)}
noncomputable def applyCounterControl {n : ℕ} (p x : ℝ) (s : RefreshState n) :
    CounterControl n → RefreshState n
  | .idle => s
  | .stop => {s with stopped := true}
  | .sample e es =>
    let H := if x < p then s.H ++ [{e with weight := p⁻¹}] else s.H
    {s with
      transient := s.transient ++ [e], H := H, pending := es,
      variance := fun v => s.variance v + if v.val = e.u ∨ v.val = e.v then p⁻¹ else 0,
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}
  | .refresh u isCounter none => contract u isCounter false x s
  | .refresh u isCounter (some id) => contract u isCounter false x (counterWithDeletion s id)
theorem refreshStep_applyCounterControl (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n) :
    budgetRefreshStep K m n G η t false S ω i s =
      applyCounterControl (budgetSamplingRate K m η (initialMaxDegree n G)) (ω i) s
        (counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))) := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | cons e es => simp [budgetRefreshStep, counterControl, applyCounterControl, hst, hpend]
    | nil =>
      simp only [budgetRefreshStep, counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend,
        counterStrategyInput]
      cases hctr : counterChoice (initialMaxDegree n G) false s with
      | some u => simp [applyCounterControl, hpend]
      | none =>
        cases hdeg : degreeChoice η (initialMaxDegree n G) s with
        | some u => simp [applyCounterControl, hpend]
        | none =>
          by_cases ht : t ≤ s.deletions
          · simp [ht, applyCounterControl, hpend]
          · simp only [ht, ↓reduceIte]
            generalize S
              (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) = response
            rcases response with ⟨cmd, values⟩
            rcases values with _ | ⟨_, _⟩
            · rcases cmd with _ | ⟨tag, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨id, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨_, _⟩
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              simp only [Nat.zero_add, decodeDeleteResponse, List.length_nil, ↓reduceIte, decodeDeleteCommand]
              cases hfind : s.live.find? (fun e => e.id = id) with
              | none => simp [applyCounterControl, hpend]
              | some e =>
                by_cases hu : e.u < n <;>
                  simp [hu, applyCounterControl, counterWithDeletion, counterStrategyInput, hpend, hst]
            · cases cmd <;> simp [decodeDeleteResponse, applyCounterControl, hpend]
  · simp [budgetRefreshStep, counterControl, applyCounterControl, hst]
noncomputable def counterRunControl (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := budgetRefreshRun K m n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))
end BudgetAnalysis
end
/- RefreshRealizedPrefix -/
section
namespace AdaptiveRefresh.Main
open RefreshReplay
/-- A real execution follows each recorded operation of the fixed transcript. -/
inductive RealizedRefreshes (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    RefreshReplay → List (RefreshTranscriptOp n G.length) → RefreshReplay → Prop where
  | nil (q : RefreshReplay) : RealizedRefreshes n G η t S ω q [] q
  | cons {q last : RefreshReplay} {op : RefreshTranscriptOp n G.length} {ops}
      (recorded : RecordedRefresh G η (refreshRun n G η t false S ω q.next)
        (refreshRun n G η t false S ω (q.next + 1)) op)
      (tail : RealizedRefreshes n G η t S ω (step G op q) ops last) :
      RealizedRefreshes n G η t S ω q (op :: ops) last
/-- Replaying all realized operations accounts for every refresh, classified by kind. -/
theorem RealizedRefreshes.counts {n : ℕ} {G : Graph} {η : ℝ} {t : ℕ}
    {S : Strategy} {ω : ℕ → ℝ} {q last : RefreshReplay} {ops : List (RefreshTranscriptOp n G.length)}
    (h : RealizedRefreshes n G η t S ω q ops last)
    (ha : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next)) :
    let a := refreshRun n G η t false S ω q.next
    let b := refreshRun n G η t false S ω last.next
    b.refreshes = a.refreshes + ops.length ∧
    b.deletions + b.counterRepairs + (degreeBlocks G ops q).length =
      a.deletions + a.counterRepairs + ops.length := by
  induction h with
  | nil q => simp [degreeBlocks]
  | @cons q last op ops hRec tail ih =>
    obtain ⟨ha', hr, hd, hc⟩ := replayAgrees_step n G η t S ω q op ha hRec
    have hh := ih ha'
    dsimp only at hh ⊢
    rcases hh with ⟨hR, hKinds⟩
    constructor
    · simp only [List.length_cons]
      omega
    · rw [hd, hc] at hKinds
      simp only [List.length_cons, degreeBlocks]
      cases op with
      | inl k => simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢; omega
      | inr pair =>
        rcases pair with ⟨v, b⟩
        cases b <;> simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢ <;> omega
end AdaptiveRefresh.Main
end
/- BudgetReplay -/
section
namespace BudgetReplay
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RefreshReplay
private theorem sampledBatch_cons (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (e : Edge) (es : Graph) :
    sampledBatch p ω k (e :: es) =
      (if ω k < p then [{e with weight := p⁻¹}] else []) ++ sampledBatch p ω (k + 1) es := by
  classical
  by_cases h : ω k < p <;> simp [sampledBatch, List.zipIdx_cons, h]
theorem refreshRun_flushPending (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (exact : Bool) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (edges : Graph) (hpending : (budgetRefreshRun K m n G η t exact S ω i).pending = edges)
    (hstop : (budgetRefreshRun K m n G η t exact S ω i).stopped = false) :
    RefreshBoundary
      (budgetRefreshRun K m n G η t exact S ω i)
      (budgetRefreshRun K m n G η t exact S ω (i + edges.length))
      (sampledBatch (budgetSamplingRate K m η (initialMaxDegree n G)) ω i edges) := by
  classical
  induction edges generalizing i with
  | nil =>
    simpa [sampledBatch] using (show RefreshBoundary
      (budgetRefreshRun K m n G η t exact S ω i) (budgetRefreshRun K m n G η t exact S ω i) [] from
      ⟨hstop, hpending, rfl, by simp, rfl, rfl, rfl⟩)
  | cons e es ih =>
    let s := budgetRefreshRun K m n G η t exact S ω i
    let u := budgetRefreshRun K m n G η t exact S ω (i + 1)
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let head : Graph := if ω i < p then [{e with weight := p⁻¹}] else []
    have hUpdate : u.pending = es ∧ u.stopped = false ∧ u.live = s.live ∧
        u.H = s.H ++ head ∧ u.refreshes = s.refreshes ∧
        u.counterRepairs = s.counterRepairs ∧ u.deletions = s.deletions := by
      have hEq : u = budgetRefreshStep K m n G η t exact S ω i s := rfl
      rw [hEq]
      change s.pending = e :: es at hpending
      change s.stopped = false at hstop
      simp only [budgetRefreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpending]
      by_cases h : ω i < p <;> simp [p, head, h, hstop]
    rcases hUpdate with ⟨hpend, hst, hlive, hH, hr, hc, hd⟩
    have tail := ih (i + 1) hpend hst
    rw [List.length_cons, show i + (es.length + 1) = (i + 1) + es.length by omega]
    rw [sampledBatch_cons]
    exact ⟨tail.stopped, tail.pending, tail.live.trans hlive,
      by rw [tail.sparsifier, hH, List.append_assoc], tail.refreshes.trans hr,
      tail.counterRepairs.trans hc, tail.deletions.trans hd⟩
private theorem degreeChoice_degreeTest {n : ℕ} (η Δ : ℝ) (s : RefreshState n)
    (v : Fin n) (h : degreeChoice η Δ s = some v) :
    η * Δ / 2 < |degree n s.H v - degree n s.live v| := by
  classical
  unfold degreeChoice at h
  have hm := List.mem_of_head? h
  exact of_decide_eq_true (List.mem_filter.mp hm).2
/-- When a pending batch has finished, the next step either stops or records exactly
one contraction. The recorded deletion index refers to the initial edge list. -/
theorem refreshStep_recorded (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hstop : s.stopped = false) (hpend : s.pending = [])
    (hsub : s.live.Sublist G) :
    let u := budgetRefreshStep K m n G η t false S ω i s
    (u = {s with stopped := true}) ∨
      ∃ op, RecordedRefresh G η s u op ∧ (refreshOpDeletes op = 1 → s.deletions < t) := by
  classical
  dsimp only
  simp only [budgetRefreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpend]
  cases hc : counterChoice (initialMaxDegree n G) false s with
  | some v =>
    refine Or.inr ⟨.inr (v, true), ?_, by simp [refreshOpDeletes]⟩
    constructor <;> simp [vertex, afterDeletion, isDegree,
      contract, hstop, refreshOpDeletes, refreshOpCounters]
  | none =>
    cases hv : degreeChoice η (initialMaxDegree n G) s with
    | some v =>
      refine Or.inr ⟨.inr (v, false), ?_, by simp [refreshOpDeletes]⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp [vertex, afterDeletion, isDegree, contract, hstop,
        refreshOpDeletes, refreshOpCounters]
      intro w hw
      have he : w = v := Fin.ext hw
      subst w
      exact degreeChoice_degreeTest η (initialMaxDegree n G) s v hv
    | none =>
      by_cases hd : t ≤ s.deletions
      · simp [hd, hpend]
      · simp only [hd, ↓reduceIte]
        generalize hresp : S (s.history.1 ++ [s.H.length] ++
          s.H.flatMap (fun e => [e.id, e.u, e.v]), s.history.2.1 ++ s.H.map Edge.weight,
          s.history.2.2) = response
        rcases response with ⟨cmd, reals⟩
        rcases cmd with _ | ⟨tag, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        swap
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨id, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        rcases reals with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        simp only [Nat.zero_add]
        cases hfind : s.live.find? (fun e => e.id = id) with
        | none => simp [hfind, hpend]
        | some e =>
          by_cases hu : e.u < n
          · simp only [hfind, hu, ↓reduceDIte]
            have hm : e ∈ G := hsub.subset (List.mem_of_find?_eq_some hfind)
            have heid : e.id = id := by simpa using List.find?_some hfind
            obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
            refine Or.inr ⟨.inl ⟨k, hk⟩, ?_, fun _ => Nat.lt_of_not_ge hd⟩
            constructor <;> simp [vertex, afterDeletion, he, heid, isDegree, contract,
              hstop, refreshOpDeletes, refreshOpCounters]
          · simp [hfind, hu, hpend]
/-- A recorded contraction and its pending samples preserve replay agreement.
The count fields advance by the recorded operation. -/
theorem replayAgrees_step (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (q : RefreshReplay)
    (op : RefreshTranscriptOp n G.length)
    (h : ReplayAgrees (budgetSamplingRate K m η (initialMaxDegree n G)) ω q
      (budgetRefreshRun K m n G η t false S ω q.next))
    (ho : RecordedRefresh G η (budgetRefreshRun K m n G η t false S ω q.next)
      (budgetRefreshRun K m n G η t false S ω (q.next + 1)) op) :
    let s := budgetRefreshRun K m n G η t false S ω q.next
    let u := budgetRefreshRun K m n G η t false S ω (step G op q).next
    ReplayAgrees (budgetSamplingRate K m η (initialMaxDegree n G)) ω (step G op q) u ∧
      u.refreshes = s.refreshes + 1 ∧
      u.deletions = s.deletions + refreshOpDeletes op ∧
      u.counterRepairs = s.counterRepairs + refreshOpCounters op := by
  let p := budgetSamplingRate K m η (initialMaxDegree n G)
  let s := budgetRefreshRun K m n G η t false S ω q.next
  let v := budgetRefreshRun K m n G η t false S ω (q.next + 1)
  let batch := incident (afterDeletion G op q) (vertex G op)
  have hvLive : v.live = afterDeletion G op q := by
    change v.live = _
    rw [ho.live, h.live]
    cases op <;> rfl
  have hvpend : v.pending = batch := ho.pending.trans (congrArg (fun g => incident g (vertex G op)) hvLive)
  have flush := refreshRun_flushPending K m n G η t false S ω (q.next + 1) batch hvpend ho.stopped
  refine ⟨⟨flush.stopped, flush.pending, flush.live.trans hvLive, ?_⟩,
    flush.refreshes.trans ho.refreshes, flush.deletions.trans ho.deletions,
    flush.counterRepairs.trans ho.counterRepairs⟩
  change (budgetRefreshRun K m n G η t false S ω (q.next + 1 + batch.length)).H =
    RefreshReplay.sparsifier p ω (step G op q)
  rw [flush.sparsifier, ho.sparsifier, h.sparsifier, step_sparsifier]
private theorem refreshStep_bounds (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hsub : s.live.Sublist G) (hdel : s.deletions ≤ t) :
    let u := budgetRefreshStep K m n G η t false S ω i s
    u.live.Sublist G ∧ u.deletions ≤ t ∧ s.refreshes ≤ u.refreshes ∧ s.deletions ≤ u.deletions := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | nil =>
      rcases refreshStep_recorded K m G η t S ω i s hst hpend hsub with h | ⟨op, ho, hallowed⟩
      · simp [h, hsub, hdel]
      · refine ⟨?_, ?_, by rw [ho.refreshes]; omega, by rw [ho.deletions]; omega⟩
        · rw [ho.live]
          cases op with
          | inl k => exact List.filter_sublist.trans hsub
          | inr _ => exact hsub
        · rw [ho.deletions]
          cases op with
          | inl k => have h := hallowed rfl; simp only [refreshOpDeletes]; omega
          | inr _ => simpa [refreshOpDeletes] using hdel
    | cons _ _ => simp [budgetRefreshStep, hst, hpend, hsub, hdel]
  · simp [budgetRefreshStep, hst, hsub, hdel]
theorem refreshRun_live_deletion_bounds (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := budgetRefreshRun K m n G η t false S ω i
    s.live.Sublist G ∧ s.deletions ≤ t := by
  induction i with
  | zero => simp [budgetRefreshRun]
  | succ i ih =>
    exact ⟨(refreshStep_bounds K m G η t S ω i _ ih.1 ih.2).1,
      (refreshStep_bounds K m G η t S ω i _ ih.1 ih.2).2.1⟩
/-- A real execution follows each recorded operation of the fixed transcript. -/
inductive RealizedRefreshes (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    RefreshReplay → List (RefreshTranscriptOp n G.length) → RefreshReplay → Prop where
  | nil (q : RefreshReplay) : RealizedRefreshes K m n G η t S ω q [] q
  | cons {q last : RefreshReplay} {op : RefreshTranscriptOp n G.length} {ops}
      (recorded : RecordedRefresh G η (budgetRefreshRun K m n G η t false S ω q.next)
        (budgetRefreshRun K m n G η t false S ω (q.next + 1)) op)
      (tail : RealizedRefreshes K m n G η t S ω (step G op q) ops last) :
      RealizedRefreshes K m n G η t S ω q (op :: ops) last
/-- Replaying all realized operations accounts for every refresh, classified by kind. -/
theorem RealizedRefreshes.counts {K m n : ℕ} {G : Graph} {η : ℝ} {t : ℕ}
    {S : Strategy} {ω : ℕ → ℝ} {q last : RefreshReplay} {ops : List (RefreshTranscriptOp n G.length)}
    (h : RealizedRefreshes K m n G η t S ω q ops last)
    (ha : ReplayAgrees (budgetSamplingRate K m η (initialMaxDegree n G)) ω q
      (budgetRefreshRun K m n G η t false S ω q.next)) :
    let a := budgetRefreshRun K m n G η t false S ω q.next
    let b := budgetRefreshRun K m n G η t false S ω last.next
    b.refreshes = a.refreshes + ops.length ∧
    b.deletions + b.counterRepairs + (degreeBlocks G ops q).length =
      a.deletions + a.counterRepairs + ops.length := by
  induction h with
  | nil q => simp [degreeBlocks]
  | @cons q last op ops hRec tail ih =>
    obtain ⟨ha', hr, hd, hc⟩ := replayAgrees_step K m n G η t S ω q op ha hRec
    have hh := ih ha'
    dsimp only at hh ⊢
    rcases hh with ⟨hR, hKinds⟩
    constructor
    · simp only [List.length_cons]
      omega
    · rw [hd, hc] at hKinds
      simp only [List.length_cons, degreeBlocks]
      cases op with
      | inl k => simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢; omega
      | inr pair =>
        rcases pair with ⟨v, b⟩
        cases b <;> simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢ <;> omega
end BudgetReplay
end
/- BudgetAdjacencyRecurrence -/
section
namespace BudgetAdjacency
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
open BudgetReplay (refreshRun_live_deletion_bounds)
theorem refreshStep_applyCounterControl (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n) :
    budgetRefreshStep K m n G η t false S ω i s =
      applyCounterControl (budgetSamplingRate K m η (initialMaxDegree n G)) (ω i) s
        (counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))) := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | cons e es => simp [budgetRefreshStep, counterControl, applyCounterControl, hst, hpend]
    | nil =>
      simp only [budgetRefreshStep, counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend,
        counterStrategyInput]
      cases hctr : counterChoice (initialMaxDegree n G) false s with
      | some u => simp [applyCounterControl, hpend]
      | none =>
        cases hdeg : degreeChoice η (initialMaxDegree n G) s with
        | some u => simp [applyCounterControl, hpend]
        | none =>
          by_cases ht : t ≤ s.deletions
          · simp [ht, applyCounterControl, hpend]
          · simp only [ht, ↓reduceIte]
            generalize S
              (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) = response
            rcases response with ⟨cmd, values⟩
            rcases values with _ | ⟨_, _⟩
            · rcases cmd with _ | ⟨tag, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨id, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨_, _⟩
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              simp only [Nat.zero_add, decodeDeleteResponse, List.length_nil, ↓reduceIte, decodeDeleteCommand]
              cases hfind : s.live.find? (fun e => e.id = id) with
              | none => simp [applyCounterControl, hpend]
              | some e =>
                by_cases hu : e.u < n <;>
                  simp [hu, applyCounterControl, counterWithDeletion, counterStrategyInput, hpend, hst]
            · cases cmd <;> simp [decodeDeleteResponse, applyCounterControl, hpend]
  · simp [budgetRefreshStep, counterControl, applyCounterControl, hst]
end BudgetAdjacency
end
/- BudgetAdjacencyRecurrence -/
section
namespace BudgetAdjacency
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
open BudgetReplay (refreshRun_live_deletion_bounds)
open MeasureTheory
noncomputable def counterRunControl (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := budgetRefreshRun K m n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))
theorem counterShellCover_refreshRun (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (i : ℕ) :
    CounterShellCover i (fun ω => budgetRefreshRun K m n G η t false S ω i) := by
  classical
  induction i with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => ⟨{live := G, pending := G, stopped := G.isEmpty}, []⟩,
      fun _ => MeasurableSet.univ, ?_, ?_, fun _ => ⟨(), Set.mem_univ _⟩⟩
    · simp
    · intro j ω hω
      rfl
  | succ i ih =>
    obtain ⟨ι, hCount, cell, shell, hMeas, hRead, hRender, hCover⟩ := ih
    let Δ := initialMaxDegree n G
    let p := budgetSamplingRate K m η Δ
    let cmd (j : ι) (ω : ℕ → ℝ) : Option ℕ := decodeDeleteResponse (S ((shell j).strategyInput ω))
    let ctl (j : ι) (k : Option ℕ) : CounterControl n := counterControl Δ η t (shell j).state k
    let key (j : ι) (k : Option ℕ) (ω : ℕ → ℝ) : Bool × ℕ :=
      (shell j).drawClass p (ctl j k) (ω i)
    let ι' := ι × Option ℕ × (Bool × ℕ)
    let cell' (a : ι') : Set (ℕ → ℝ) :=
      cell a.1 ∩ (cmd a.1 ⁻¹' {a.2.1}) ∩ (key a.1 a.2.1 ⁻¹' {a.2.2})
    let shell' (a : ι') := (shell a.1).applyClass p (ctl a.1 a.2.1) a.2.2 i
    letI : Countable ι := hCount
    have hle : tapePast i ≤ tapePast (i + 1) := tapePast.mono (Nat.le_succ i)
    have hcmd (j : ι) : Measurable[tapePast i] (cmd j) :=
      (shell j).strategyDeletion_measurable i (hRead j) S hS
    have hkey (j : ι) (k : Option ℕ) : Measurable[tapePast (i + 1)] (key j k) :=
      ((shell j).drawClass_measurable p (ctl j k)).comp
        (tapePast_measurable_coordinate (Nat.lt_succ_self i))
    refine ⟨ι', inferInstance, cell', shell', ?_, ?_, ?_, ?_⟩
    · intro a
      exact ((hle _ (hMeas a.1)).inter (hle _ (hcmd a.1 (measurableSet_singleton a.2.1)))).inter
        (hkey a.1 a.2.1 (measurableSet_singleton a.2.2))
    · intro a
      exact (shell a.1).read_applyClass p (ctl a.1 a.2.1) a.2.2 i (hRead a.1)
    · rintro ⟨j, k, b⟩ ω ⟨⟨hj, hk⟩, hb⟩
      change cmd j ω = k at hk
      change key j k ω = b at hb
      have hOld : budgetRefreshRun K m n G η t false S ω i = (shell j).render ω := hRender j ω hj
      change budgetRefreshStep K m n G η t false S ω i (budgetRefreshRun K m n G η t false S ω i) = _
      have hstep : budgetRefreshStep K m n G η t false S ω i ((shell j).render ω) = applyCounterControl p (ω i) ((shell j).render ω) (counterControl Δ η t ((shell j).render ω) (decodeDeleteResponse (S (counterStrategyInput ((shell j).render ω))))) := refreshStep_applyCounterControl K m n G η t S ω i _
      rw [hOld, hstep,
        counterStrategyInput_render, counterControl_render]
      change applyCounterControl p (ω i) ((shell j).render ω) (ctl j (cmd j ω)) =
        ((shell j).applyClass p (ctl j k) b i).render ω
      rw [hk, ← hb]
      exact ((shell j).render_applyClass p (ctl j k) i ω).symm
    · intro ω
      obtain ⟨j, hj⟩ := hCover ω
      exact ⟨(j, cmd j ω, key j (cmd j ω) ω), ⟨⟨hj, rfl⟩, rfl⟩⟩
/-- A history-independent observation of the selected control and current state
is measurable before the next tape draw. -/
theorem counterControl_observation_measurable (K m : ℕ) {n : ℕ} {α : Type*} [MeasurableSpace α]
    (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) (hS : Measurable S) (i : ℕ)
    (observe : RefreshState n → CounterControl n → α)
    (hObserve : ∀ c ω a, observe (CounterShell.render c ω) a = observe c.state a) :
    Measurable[tapePast i] (fun ω =>
      let s := budgetRefreshRun K m n G η t false S ω i
      observe s (counterControl (initialMaxDegree n G) η t s
        (decodeDeleteResponse (S (counterStrategyInput s))))) := by
  classical
  obtain ⟨ι, hCount, cell, shell, hMeas, hRead, hRender, hCover⟩ := counterShellCover_refreshRun K m n G η t S hS i
  letI : Countable ι := hCount
  let cmd (j : ι) (ω : ℕ → ℝ) := decodeDeleteResponse (S ((shell j).strategyInput ω))
  let ctl (j : ι) (k : Option ℕ) := counterControl (initialMaxDegree n G) η t (shell j).state k
  intro s _
  have heq : {ω : ℕ → ℝ | (let a := budgetRefreshRun K m n G η t false S ω i
      observe a (counterControl (initialMaxDegree n G) η t a
        (decodeDeleteResponse (S (counterStrategyInput a))))) ∈ s} =
      ⋃ (j : ι), ⋃ (k : Option ℕ), ⋃ (_ : observe (shell j).state (ctl j k) ∈ s),
        cell j ∩ (cmd j ⁻¹' {k}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := hCover ω
      refine ⟨j, cmd j ω, ?_, hj, rfl⟩
      simpa only [hRender j ω hj, counterStrategyInput_render, counterControl_render, hObserve, ctl, cmd] using h
    · rintro ⟨j, k, hs, hj, hk⟩
      have hOld : budgetRefreshRun K m n G η t false S ω i = (shell j).render ω := hRender j ω hj
      rw [hOld, counterStrategyInput_render, counterControl_render, hObserve]
      change observe (shell j).state (ctl j (cmd j ω)) ∈ s
      rwa [hk]
  change MeasurableSet[tapePast i] {ω : ℕ → ℝ | (let a := budgetRefreshRun K m n G η t false S ω i
      observe a (counterControl (initialMaxDegree n G) η t a
        (decodeDeleteResponse (S (counterStrategyInput a))))) ∈ s}
  rw [heq]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    (hMeas j).inter ((shell j).strategyDeletion_measurable i (hRead j) S hS (measurableSet_singleton k))
end BudgetAdjacency
end
/- BudgetMatrixCompression -/
section
namespace BudgetMatrix
open scoped Matrix.Norms.L2Operator Matrix
open AdaptiveRefresh.Main
def selector {k n : ℕ} (f : Fin k ↪ Fin n) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of (fun i j => if i = f j then 1 else 0)
theorem gram_eq_one {k n : ℕ} (f : Fin k ↪ Fin n) :
    (selector f)ᴴ * selector f = 1 := by
  classical
  ext i j
  simp [Matrix.mul_apply,selector,Matrix.conjTranspose_apply,Matrix.one_apply,
    ite_mul,Finset.sum_ite_eq', f.injective.eq_iff, eq_comm]
theorem selector_norm_le {k n : ℕ} (f : Fin k ↪ Fin n) : ‖selector f‖ ≤ 1 := by
  have hp := Matrix.l2_opNorm_conjTranspose_mul_self (selector f)
  rw [gram_eq_one] at hp
  have hu : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    simp
  nlinarith [norm_nonneg (selector f)]
theorem compressed {k n : ℕ} (f : Fin k ↪ Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (selector f)ᴴ * A * selector f = A.submatrix f f := by
  classical
  ext i j
  simp [Matrix.mul_apply,selector,Matrix.conjTranspose_apply,ite_mul,mul_ite]
theorem norm_compression_le {k n : ℕ} (f : Fin k ↪ Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    opNorm (A.submatrix f f) ≤ opNorm A := by
  change ‖A.submatrix f f‖ ≤ ‖A‖
  rw [← compressed f A]
  have h := selector_norm_le f
  have ht : ‖(selector f)ᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose _).le.trans h
  calc
    _ ≤ (‖(selector f)ᴴ‖ * ‖A‖) * ‖selector f‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1 * ‖A‖) * 1 := by gcongr
    _ = _ := by ring
theorem norm_eq_compression {k n : ℕ} (f : Fin k ↪ Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j, i ∉ Set.range f ∨ j ∉ Set.range f → A i j = 0) :
    opNorm A = opNorm (A.submatrix f f) := by
  apply le_antisymm _ (norm_compression_le f A)
  let B := A.submatrix f f
  have he : selector f * B * (selector f)ᴴ = A := by
    ext i j
    by_cases hi : i ∈ Set.range f
    · obtain ⟨u,rfl⟩ := hi
      by_cases hj : j ∈ Set.range f
      · obtain ⟨v,rfl⟩ := hj
        simp [Matrix.mul_apply,selector,Matrix.conjTranspose_apply,ite_mul,mul_ite,B,f.injective.eq_iff]
      · have hh (v : Fin k) : j ≠ f v := fun he => hj ⟨v,he.symm⟩
        simp [Matrix.mul_apply,selector,Matrix.conjTranspose_apply,hh,hs _ _ (Or.inr hj)]
    · have hh (v : Fin k) : i ≠ f v := fun he => hi ⟨v,he.symm⟩
      simp [Matrix.mul_apply,selector,Matrix.conjTranspose_apply,hh,hs _ _ (Or.inl hi)]
  change ‖A‖ ≤ ‖B‖
  calc
    _ = ‖selector f * B * (selector f)ᴴ‖ := congrArg norm he.symm
    _ ≤ (‖selector f‖ * ‖B‖) * ‖(selector f)ᴴ‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1 * ‖B‖) * 1 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr <;> apply selector_norm_le
    _ = _ := by ring
end BudgetMatrix
end
/- BudgetSupportedFreedman -/
section
namespace BudgetMatrix
open AdaptiveRefresh.Main MeasureTheory ProbabilityTheory Filter
def supported {k n : ℕ} (f : Fin k ↪ Fin n) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i ∉ Set.range f ∨ j ∉ Set.range f → A i j = 0
private theorem sum_restrict {k n : ℕ} (f : Fin k ↪ Fin n) (g : Fin n → ℝ)
    (hg : ∀ i, i ∉ Set.range f → g i = 0) : ∑ i, g i = ∑ j, g (f j) := by
  classical
  rw [← Finset.sum_map Finset.univ f g]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  exact hg i (fun ⟨j,hj⟩ => hi (hj ▸ Finset.mem_map_of_mem f (Finset.mem_univ j)))
theorem submatrix_square {k n : ℕ} (f : Fin k ↪ Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hs : supported f A) : (A*A).submatrix f f = A.submatrix f f * A.submatrix f f := by
  ext i j
  exact sum_restrict f (fun v => A (f i) v * A v (f j)) (fun v hv => by rw [hs _ _ (Or.inr hv),zero_mul])
theorem principal_loewner {k n : ℕ} (f : Fin k ↪ Fin n) {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : Loewner A B) : Loewner (A.submatrix f f) (B.submatrix f f) := by
  classical
  intro x
  let y (v : Fin n) := if hv : v ∈ Set.range f then x hv.choose else 0
  have hy (j : Fin k) : y (f j) = x j := by
    have hj : f j ∈ Set.range f := ⟨j,rfl⟩
    exact (dif_pos hj).trans (congrArg x (f.injective hj.choose_spec))
  have hz (v : Fin n) (hv : v ∉ Set.range f) : y v = 0 := dif_neg hv
  have he (C : Matrix (Fin n) (Fin n) ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, y i * C i j * y j) =
      ∑ i : Fin k, ∑ j : Fin k, x i * C (f i) (f j) * x j := by
    rw [sum_restrict f _ (fun v hv => by simp [hz v hv])]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_restrict f _ (fun v hv => by simp [hz v hv])]
    simp only [hy]
  simpa only [Loewner, Matrix.submatrix_apply] using (he A).symm ▸ (he B).symm ▸ (h y)
theorem process_submatrix {Ω : Type*} {k n : ℕ} (f : Fin k ↪ Fin n)
    (D : ℕ → Ω → Fin n → ℝ) (Z : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (i : ℕ) (ω : Ω) :
    (matrixProcess (fun j ξ => Matrix.diagonal (D j ξ)) Z i ω).submatrix f f =
      matrixProcess (fun j ξ => (Matrix.diagonal (D j ξ)).submatrix f f)
        (fun j ξ => (Z j ξ).submatrix f f) i ω := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [matrixProcess, Matrix.submatrix_diagonal_embedding,
      Matrix.diagonal_transpose]
    ext u v
    have h := congrArg (fun A : Matrix (Fin k) (Fin k) ℝ => A u v) ih
    simpa only [Matrix.submatrix_diagonal_embedding, Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Function.comp_apply] using congrArg (fun x => D (i+1) ω (f u) * x * D (i+1) ω (f v) + Z (i+1) ω (f u) (f v)) h
theorem process_supported {Ω : Type*} {k n : ℕ} (f : Fin k ↪ Fin n)
    (D : ℕ → Ω → Fin n → ℝ) (Z : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (hZ : ∀ j ω, supported f (Z j ω)) (i : ℕ) (ω : Ω) :
    supported f (matrixProcess (fun j ξ => Matrix.diagonal (D j ξ)) Z i ω) := by
  induction i with
  | zero => intro i j _; rfl
  | succ i ih =>
    intro u v huv
    simp [matrixProcess,Matrix.diagonal_transpose,Matrix.diagonal_mul,Matrix.mul_diagonal,
      ih u v huv,hZ _ _ _ _ huv]
/-- The prefactor in Freedman counts only the coordinates supporting the innovations. -/
theorem contractive_freedman_supported {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k n : ℕ} (f : Fin k ↪ Fin n)
    (hk : 0 < k) (N : ℕ) (F : Filtration ℕ mΩ)
    (D : ℕ → Ω → Fin n → ℝ) (W Z : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R V τ : ℝ) (hR : 0 ≤ R) (hV : 0 ≤ V) (hτ : 0 ≤ τ)
    (hP : ∀ i, 1 ≤ i → i ≤ N → ∀ u, Measurable[F (i-1)] (fun ω => D i ω u))
    (hW : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F (i-1)] (fun ω => W i ω u v))
    (hZ : ∀ i, 1 ≤ i → i ≤ N → ∀ u v, Measurable[F i] (fun ω => Z i ω u v))
    (hWs : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (W i ω).IsSymm)
    (hZs : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hPc : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ,
      Loewner (Matrix.diagonal (D i ω) * (Matrix.diagonal (D i ω)).transpose) 1)
    (hmean : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, conditionalMatrix μ (F (i-1)) (Z i) ω = 0)
    (hvar : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ,
      Loewner (conditionalMatrix μ (F (i-1)) (fun ξ => Z i ξ * Z i ξ) ω) (W i ω))
    (hinc : ∀ i, 1 ≤ i → i ≤ N → ∀ᵐ ω ∂μ, opNorm (Z i ω) ≤ R)
    (hsupp : ∀ i ω, supported f (Z i ω)) :
    let P := fun i ω => Matrix.diagonal (D i ω)
    μ {ω | ∃ i ≤ N, τ ≤ opNorm (matrixProcess P Z i ω) ∧
      opNorm (matrixProcess P W i ω) ≤ V} ≤
      ENNReal.ofReal (2*k*(N+1)*freedmanFactor R V τ) := by
  let P := fun i ω => Matrix.diagonal (D i ω)
  let P' := fun i ω => (P i ω).submatrix f f
  let W' := fun i ω => (W i ω).submatrix f f
  let Z' := fun i ω => (Z i ω).submatrix f f
  have ht := contractive_freedman μ k N hk F P' W' Z' R V τ hR hV hτ
  refine (measure_mono ?_).trans (ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · intro ω hω
    obtain ⟨i,hi,hz,hw⟩ := hω
    refine ⟨i,hi,?_,?_⟩
    · change τ ≤ opNorm (matrixProcess P' Z' i ω)
      rw [← process_submatrix f D Z, ← norm_eq_compression f _ (process_supported f D Z hsupp i ω)]
      exact hz
    · change opNorm (matrixProcess P' W' i ω) ≤ V
      rw [← process_submatrix f D W]
      exact (norm_compression_le f _).trans hw
  · intro i hi hN u v
    change Measurable[F (i-1)] (fun ω => Matrix.diagonal (D i ω) (f u) (f v))
    by_cases h : f u = f v <;> simp [Matrix.diagonal_apply,h,hP i hi hN]
  · exact fun i hi hN u v => hW i hi hN (f u) (f v)
  · exact fun i hi hN u v => hZ i hi hN (f u) (f v)
  · intro i hi hN
    filter_upwards [hWs i hi hN] with ω hω
    ext u v
    exact congrFun (congrFun hω (f u)) (f v)
  · intro i hi hN
    filter_upwards [hZs i hi hN] with ω hω
    ext u v
    exact congrFun (congrFun hω (f u)) (f v)
  · intro i hi hN
    filter_upwards [hPc i hi hN] with ω hω
    have h := principal_loewner f hω
    change Loewner (((Matrix.diagonal (D i ω)).submatrix f f) * ((Matrix.diagonal (D i ω)).submatrix f f).transpose) 1
    simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.submatrix_diagonal_embedding, Matrix.submatrix_one_embedding] at h ⊢
    exact h
  · intro i hi hN
    filter_upwards [hmean i hi hN] with ω hω
    ext u v
    exact congrFun (congrFun hω (f u)) (f v)
  · intro i hi hN
    filter_upwards [hvar i hi hN] with ω hω
    have h := principal_loewner f hω
    have he : (fun ξ => Z' i ξ * Z' i ξ) = fun ξ => (Z i ξ * Z i ξ).submatrix f f :=
      funext fun ξ => (submatrix_square f _ (hsupp i ξ)).symm
    rw [he]
    exact h
  · intro i hi hN
    filter_upwards [hinc i hi hN] with ω hω
    exact (norm_compression_le f _).trans hω
end BudgetMatrix
end
/- BudgetVarianceCounter -/
section
namespace BudgetVariance
open AdaptiveRefresh.Main
private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact le_trans (le_max_left a b) (ih (max a b))
private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max bs (max a x))
    · exact ih hx
private lemma degree_le_initialMaxDegree (n : ℕ) (G : Graph) (u : Fin n) :
    degree n G u ≤ initialMaxDegree n G := by
  apply mem_le_foldl_max
  exact List.mem_ofFn.mpr ⟨u, rfl⟩
private lemma pairWeights_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]
private lemma incident_length_le_initialMaxDegree (n : ℕ) (G : Graph)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (u : Fin n) :
    ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G := by
  have h1 : ((incident G u.val).length : ℝ) = degree n G u := by
    symm
    exact pairWeights_sum_eq_incident_length n G
      (fun e he =>
        let ⟨hu, hv, huv, _⟩ := hG.2 e he
        ⟨hu, hv, huv, hw e he⟩) u
  rw [h1]
  exact degree_le_initialMaxDegree n G u
end BudgetVariance
end
/- BudgetAdjacencyReduction -/
section
namespace BudgetAdjacency
open MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
theorem active_endpoints (n m : ℕ) (G : Graph) (hg : ValidGraph n G)
    (hm : G.length ≤ m) (hne : G ≠ []) :
    ∃ k, 0 < k ∧ k ≤ 2*m ∧ ∃ f : Fin k ↪ Fin n,
      ∀ e ∈ G, ∀ u : Fin n, (u.val = e.u ∨ u.val = e.v) → u ∈ Set.range f := by
  classical
  let ends := G.flatMap (fun e => [e.u,e.v])
  let E : Finset (Fin n) := Finset.univ.filter (fun u => u.val ∈ ends)
  have hlen : ends.length = 2*G.length := by
    dsimp [ends]
    induction G with
    | nil => rfl
    | cons e es ih => simp at ih ⊢; omega
  have hsub : E.image Fin.val ⊆ ends.toFinset := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
  have hmem (e : Edge) (he : e ∈ G) (u : Fin n) (hu : u.val = e.u ∨ u.val = e.v) :
      u ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_flatMap.mpr ⟨e,he,by simpa using hu⟩⟩
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil G hne
  have hneE : E.Nonempty := ⟨_,hmem e he ⟨e.u,(hg.2 e he).1⟩ (Or.inl rfl)⟩
  let eqv := (Fintype.equivFin (↥E)).symm
  let f : Fin E.card ↪ Fin n :=
    (Fin.castOrderIso (Fintype.card_coe E).symm).toEquiv.toEmbedding.trans
      (eqv.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
  refine ⟨E.card,Finset.card_pos.mpr hneE,
    hcard.trans ((List.toFinset_card_le _).trans (hlen.le.trans (Nat.mul_le_mul_left 2 hm))), f, ?_⟩
  intro e he u hu
  let v : ↥E := ⟨u,hmem e he u hu⟩
  obtain ⟨i,hi⟩ := ((Fin.castOrderIso (Fintype.card_coe E).symm).toEquiv.trans eqv).surjective v
  exact ⟨i, congrArg Subtype.val hi⟩
/-- The capacity-based version of the true-counter tail used in the paper's adjacency argument. -/
def TrueCounterTail (c : ℝ) : Prop :=
  ∃ B : ℝ, 2 ≤ B ∧
    ∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      1 ≤ K → 0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m →
      (∀ e ∈ G, e.weight = 1) → Measurable S → G ≠ [] →
      budgetSamplingRate K m η (initialMaxDegree n G) < 1 →
      continuousTapeLaw {ω | ∃ i ≤ 8*(G.length+1)^2, ∃ v,
        (budgetRefreshRun K m n G η T false S ω i).trueCounter v >
          (B-2)*initialMaxDegree n G*Real.log ((max 2 m : ℕ) : ℝ)} ≤
            ENNReal.ofReal (budgetFailureHalf m c / 4)
theorem delta_pos (n : ℕ) (G : Graph) (hg : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (hne : G ≠ []) :
    0 < initialMaxDegree n G := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil G hne
  let u : Fin n := ⟨e.u,(hg.2 e he).1⟩
  have hx : e ∈ incident G u := List.mem_filter.mpr ⟨he,by simp [u]⟩
  have hsum (L : Graph) (hL : ∀ f ∈ L, f.weight = 1) :
      (L.map Edge.weight).sum = (L.length : ℝ) := by
    induction L with
    | nil => simp
    | cons f L ih => simp [hL f (by simp), ih (fun v hv => hL v (by simp [hv])),add_comm]
  have hpos : 0 < degree n G u := by
    rw [degree_eq_incident_weight n G (fun f hf => ⟨(hg.2 f hf).1,(hg.2 f hf).2.1,(hg.2 f hf).2.2.1⟩),
      hsum (incident G u.val) (fun f hf => hw f (List.mem_filter.mp hf).1)]
    exact Nat.cast_pos.mpr (List.length_pos_of_mem hx)
  have hf (a : ℝ) (xs : List ℝ) (v : ℝ) (hv : v ∈ xs) : v ≤ xs.foldl max a := by
    induction xs generalizing a with
    | nil => simp at hv
    | cons x xs ih =>
      rcases List.mem_cons.mp hv with rfl | hv
      · have hh (a : ℝ) (xs : List ℝ) : a ≤ xs.foldl max a := by
          induction xs generalizing a with
          | nil => rfl
          | cons y ys ih => exact (le_max_left _ _).trans (ih _)
        exact (le_max_right _ _).trans (hh _ _)
      · exact ih _ hv
  exact hpos.trans_le (hf 0 _ _ (List.mem_ofFn.mpr ⟨u,rfl⟩))
end BudgetAdjacency
end
/- BudgetCounterProcess -/
section
namespace BudgetCounterProcess
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
open BudgetAdjacency (counterRunControl counterControl_observation_measurable refreshStep_applyCounterControl)
open BudgetReplay (refreshRun_live_deletion_bounds)
def CounterContext (n : ℕ) (G : Graph) : Prop :=
  ValidGraph n G ∧ (∀ e ∈ G, e.weight = 1) ∧ 0 < initialMaxDegree n G
noncomputable def counterStop (K m N : ℕ) (B : ℝ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) : ℕ :=
  counterBarrier (budgetRefreshRun K m n G η t false S ω) N (fun _ => True) (fun _ => True)
    (fun s => ∀ v, s.trueCounter v ≤ B)
theorem stop_lt_iff (K m N : ℕ) (B : ℝ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    i < counterStop K m N B (n := n) G η t S ω ↔
      i < N ∧ ∀ j ≤ i, ∀ v, (budgetRefreshRun K m n G η t false S ω j).trueCounter v ≤ B := by
  unfold counterStop
  simp only [counterBarrier_lt_iff, and_true]
end BudgetCounterProcess
end
/- BudgetCounterProcess -/
section
namespace BudgetCounterProcess
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
theorem counterStop_predictable (K m N : ℕ) (B : ℝ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (hS : Measurable S) (i : ℕ) :
    MeasurableSet[tapePast i] {ω | i < counterStop K m N B (n := n) G η t S ω} := by
  classical
  let ok (s : RefreshState n) : Prop :=
    (∀ v, s.trueCounter v ≤ B)
  let q (j : ℕ) (ω : ℕ → ℝ) : Bool := decide (ok (budgetRefreshRun K m n G η t false S ω j))
  have hq (j : ℕ) : Measurable[tapePast j] (q j) :=
    BudgetAdjacency.counterControl_observation_measurable K m G η t S hS j
      (fun s _ => decide (ok s)) (fun _ _ _ => rfl)
  letI : MeasurableSpace (ℕ → ℝ) := tapePast i
  have he : {ω | i < counterStop K m N B (n := n) G η t S ω} =
      {ω | i < N} ∩ ⋂ j : Set.Iic i, q j ⁻¹' {true} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, q, decide_eq_true_eq]
    rw [stop_lt_iff]
    exact and_congr_right (fun _ => ⟨fun h j => h j j.property, fun h j hj => h ⟨j, hj⟩⟩)
  rw [he]
  exact (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun j =>
      (tapePast.mono j.property) _ ((hq j) (measurableSet_singleton true)))
noncomputable def counterDrawProblemSpace (m : ℕ) : Finset (ℕ × Finset ℕ) :=
  (Finset.Icc 1 (m + 1) ×ˢ (Finset.range (m + 1)).powerset).filter
    (fun q => q.2 ⊆ Finset.range q.1)
abbrev CounterDrawProblem (m : ℕ) := ↥(counterDrawProblemSpace m)
instance (m : ℕ) : MeasurableSpace (CounterDrawProblem m) := ⊤
instance (m : ℕ) : DiscreteMeasurableSpace (CounterDrawProblem m) := by
  change @DiscreteMeasurableSpace (CounterDrawProblem m) ⊤
  infer_instance
noncomputable def counterNoDraw (m : ℕ) : CounterDrawProblem m :=
  ⟨(1, ∅), by simp [counterDrawProblemSpace]⟩
noncomputable instance (m : ℕ) : Fintype (CounterDrawProblem m) := FinsetCoe.fintype _
theorem counterDrawProblem_degree_pos {m : ℕ} (q : CounterDrawProblem m) : 0 < q.val.1 := by
  have h := (Finset.mem_Icc.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp q.property).1).1).1
  omega
noncomputable def counterRepairInput {n : ℕ} (s : RefreshState n) (id : Option ℕ) :
    RefreshState n :=
  match id with
  | none => s
  | some id => counterWithDeletion s id
theorem counterRepairInput_sublist {n : ℕ} (s : RefreshState n) (id : Option ℕ) :
    (counterRepairInput s id).live.Sublist s.live := by
  cases id
  · exact List.Sublist.refl _
  · exact List.filter_sublist
noncomputable def counterProblemOfControl {n : ℕ} (m : ℕ) (v : Fin n) (s : RefreshState n) :
    CounterControl n → CounterDrawProblem m
  | .refresh u _ id =>
    let a := counterRepairInput s id
    let d := (incident a.live u.val).length
    if hd : 0 < d ∧ d ≤ m then
      ⟨(d, incidentNeighborSlots a u v), by
        refine Finset.mem_filter.mpr ⟨?_, incidentNeighborSlots_subset a u v⟩
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨hd.1, hd.2.trans (Nat.le_succ m)⟩,
          Finset.mem_powerset.mpr ?_⟩
        exact (incidentNeighborSlots_subset a u v).trans (Finset.range_mono (hd.2.trans (Nat.le_succ m)))⟩
    else counterNoDraw m
  | _ => counterNoDraw m
theorem counterDrawProblem_slots {m : ℕ} (q : CounterDrawProblem m) :
    q.val.2 ⊆ Finset.range q.val.1 :=
  (Finset.mem_filter.mp q.property).2
noncomputable def counterDrawChoice (K m N : ℕ) (B : ℝ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (v : Fin n) (ω : ℕ → ℝ) : CounterDrawProblem G.length :=
  if i < counterStop K m N B (n := n) G η t S ω then
    counterProblemOfControl G.length v (budgetRefreshRun K m n G η t false S ω i)
      (BudgetAdjacency.counterRunControl K m G η t S i ω)
  else counterNoDraw G.length
theorem counterDrawChoice_predictable (K m N : ℕ) (B : ℝ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (hS : Measurable S) (i : ℕ) (v : Fin n) :
    Measurable[tapePast i] (counterDrawChoice K m N B G η t S i v) := by
  classical
  unfold counterDrawChoice
  refine Measurable.ite (counterStop_predictable K m N B (n := n) G η t S hS i) ?_ measurable_const
  exact BudgetAdjacency.counterControl_observation_measurable K m G η t S hS i
    (counterProblemOfControl G.length v) (by
      intro c ω a
      cases a with
      | refresh u flag id => cases id <;> rfl
      | idle | stop | sample => rfl)
noncomputable def counterVariancePayoff {n : ℕ} (s : RefreshState n) (u v : Fin n) (Δ : ℝ) : ℝ :=
  if v = u then 0 else Δ * (multiplicity s.live u.val v.val : ℝ)
noncomputable def counterWeightedTrue {n : ℕ} (Δ : ℝ) (s : RefreshState n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => Δ * s.trueCounter v)
end BudgetCounterProcess
end
/- BudgetCounterProcess -/
section
namespace BudgetCounterProcess
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
variable (K m N : ℕ) (B : ℝ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
local notation "Δ" => initialMaxDegree n G
local notation "run" => fun ω => budgetRefreshRun K m n G η t false S ω
local notation "stopAt" => counterStop K m N B (n := n) G η t S
noncomputable def stoppedCounterObservation {α : Type*} (base : α)
    (observe : RefreshState n → CounterControl n → α) (i : ℕ) (ω : ℕ → ℝ) : α :=
  if i < stopAt ω then
    observe (run ω i) (BudgetAdjacency.counterRunControl K m G η t S i ω)
  else base
theorem stoppedCounterObservation_predictable {α : Type*} [MeasurableSpace α]
    (hS : Measurable S) (base : α) (observe : RefreshState n → CounterControl n → α)
    (hObserve : ∀ c ω a, observe (CounterShell.render c ω) a = observe c.state a) (i : ℕ) :
    Measurable[tapePast i] (stoppedCounterObservation K m N B G η t S base observe i) := by
  unfold stoppedCounterObservation
  exact Measurable.ite (counterStop_predictable K m N B (n := n) G η t S hS i)
    (BudgetAdjacency.counterControl_observation_measurable K m G η t S hS i observe hObserve) measurable_const
noncomputable def counterProjection (i : ℕ) (ω : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  stoppedCounterObservation K m N B G η t S 1 (fun _ a =>
    match a with
    | .refresh u _ _ => resetProjection u
    | _ => 1) i ω
noncomputable def counterVariance (i : ℕ) (ω : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v =>
    stoppedCounterObservation K m N B G η t S 0 (fun s a =>
      match a with
      | .refresh u _ id => counterVariancePayoff (counterRepairInput s id) u v Δ
      | _ => 0) i ω)
noncomputable def counterInnovationEntry (i : ℕ) (v : Fin n) (ω : ℕ → ℝ) : ℝ :=
  let q := counterDrawChoice K m N B G η t S i v ω
  markedIncidentIncrement q.val.1 q.val.2 (ω i)
noncomputable def counterInnovation (i : ℕ) (ω : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => counterInnovationEntry K m N B G η t S i v ω)
theorem counterRepairInput_incident_sublist (ω : ℕ → ℝ) (i : ℕ) (u : Fin n) (id : Option ℕ) :
    (incident (counterRepairInput (run ω i) id).live u.val).Sublist (incident G u.val) :=
  ((counterRepairInput_sublist (run ω i) id).trans
    (BudgetReplay.refreshRun_live_deletion_bounds K m n G η t S ω i).1).filter _
theorem counterRepairInput_loopless (hctx : CounterContext n G) (ω : ℕ → ℝ) (i : ℕ)
    (id : Option ℕ) : ∀ e ∈ (counterRepairInput (run ω i) id).live, e.u ≠ e.v :=
  fun e he => (hctx.1.2 e (((counterRepairInput_sublist (run ω i) id).trans
    (BudgetReplay.refreshRun_live_deletion_bounds K m n G η t S ω i).1).subset he)).2.2.1
theorem counterRepairInput_incident_length_le_degree (hctx : CounterContext n G) (i : ℕ)
    (ω : ℕ → ℝ) (u : Fin n) (id : Option ℕ) :
    ((incident (counterRepairInput (run ω i) id).live u.val).length : ℝ) ≤ Δ := by
  let L := (counterRepairInput (run ω i) id).live
  have hL : L.Sublist G := (counterRepairInput_sublist (run ω i) id).trans
    (BudgetReplay.refreshRun_live_deletion_bounds K m n G η t S ω i).1
  have he : (incident L u.val).map Edge.weight = List.replicate (incident L u.val).length 1 := by
    rw [← List.map_const']
    apply List.map_congr_left
    intro e he
    exact hctx.2.1 e (hL.subset (List.mem_filter.mp he).1)
  have hdeg := degree_eq_incident_weight n L (fun e he => by
    have hh := hctx.1.2 e (hL.subset he)
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩) u
  rw [he, List.sum_replicate, nsmul_eq_mul, mul_one] at hdeg
  change ((incident L u.val).length : ℝ) ≤ Δ
  rw [← hdeg]
  exact degree_of_live_supported_le_initial n G L u hctx.1 hctx.2.1 hL
theorem counterDrawIncrement_zero_degree {s : RefreshState n} {u v : Fin n} (x : ℝ)
    (hd : (incident s.live u.val).length = 0) : counterDrawIncrement s u v x = 0 := by
  have hm : multiplicity s.live u.val v.val = 0 :=
    Nat.eq_zero_of_le_zero (hd ▸ multiplicity_le_incident_length s.live u.val v.val)
  have he : incident s.live u.val = [] := List.length_eq_zero_iff.mp hd
  simp [counterDrawIncrement, counterDrawContribution, hm, he, incidentDraw, apply_ite]
theorem counterInnovationEntry_agrees (hctx : CounterContext n G) (i : ℕ) (ω : ℕ → ℝ) (v : Fin n) :
    counterInnovationEntry K m N B G η t S i v ω =
      stoppedCounterObservation K m N B G η t S 0 (fun s a =>
        match a with
        | .refresh u _ id => counterDrawIncrement (counterRepairInput s id) u v (ω i)
        | _ => 0) i ω := by
  classical
  unfold counterInnovationEntry counterDrawChoice stoppedCounterObservation
  dsimp only
  by_cases hi : i < stopAt ω
  · rw [if_pos hi, if_pos hi]
    cases h : BudgetAdjacency.counterRunControl K m G η t S i ω with
    | idle | stop | sample => simp [counterProblemOfControl, counterNoDraw, markedIncidentIncrement]
    | refresh u flag id =>
      have hb : (incident (counterRepairInput (run ω i) id).live u.val).length ≤ G.length :=
        (counterRepairInput_incident_sublist K m G η t S ω i u id).length_le.trans (List.length_filter_le _ _)
      simp only [counterProblemOfControl]
      split
      · rename_i hd
        exact (counterDrawIncrement_marked _ _ _ _ hd.1
          (counterRepairInput_loopless K m G η t S hctx ω i id)).symm
      · rename_i hd
        have hz : (incident (counterRepairInput (budgetRefreshRun K m n G η t false S ω i) id).live u.val).length = 0 := by
          dsimp only at hb
          omega
        rw [counterDrawIncrement_zero_degree _ hz]
        simp [counterNoDraw, markedIncidentIncrement]
  · simp [hi, counterNoDraw, markedIncidentIncrement]
theorem counterInnovationEntry_moments (hS : Measurable S) (i : ℕ) (v : Fin n) :
    let z := counterInnovationEntry K m N B G η t S i v
    let q := counterDrawChoice K m N B G η t S i v
    (continuousTapeLaw[z | tapePast i] =ᵐ[continuousTapeLaw] fun _ => 0) ∧
    (continuousTapeLaw[fun ω => (z ω) ^ 2 | tapePast i] =ᵐ[continuousTapeLaw]
      fun ω => ((q ω).val.2.card : ℝ) * ((q ω).val.1 - ((q ω).val.2.card : ℝ))) :=
  predictableIncident_conditional_moments i (counterDrawChoice K m N B G η t S i v)
    (counterDrawChoice_predictable K m N B G η t S hS i v) (fun q => q.val.1) (fun q => q.val.2)
    counterDrawProblem_degree_pos counterDrawProblem_slots
theorem counterInnovationEntry_measurable (hS : Measurable S) (i : ℕ) (v : Fin n) :
    Measurable[tapePast (i + 1)] (counterInnovationEntry K m N B G η t S i v) := by
  classical
  let q := counterDrawChoice K m N B G η t S i v
  letI : MeasurableSpace (ℕ → ℝ) := tapePast (i + 1)
  have hq : Measurable q :=
    (counterDrawChoice_predictable K m N B G η t S hS i v).mono (tapePast.mono (Nat.le_succ i)) le_rfl
  have hx : Measurable (fun ω : ℕ → ℝ => ω i) :=
    tapePast_measurable_coordinate (Nat.lt_succ_self i)
  let f (a : CounterDrawProblem G.length) (ω : ℕ → ℝ) :=
    markedIncidentIncrement a.val.1 a.val.2 (ω i)
  have hf (a : CounterDrawProblem G.length) : Measurable (f a) :=
    (markedIncidentIncrement_measurable a.val.1 a.val.2).comp hx
  intro s hs
  change MeasurableSet ((fun ω => f (q ω) ω) ⁻¹' s)
  have he : (fun ω => f (q ω) ω) ⁻¹' s =
      ⋃ a, (q ⁻¹' {a}) ∩ (f a ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨q ω, rfl, h⟩, fun ⟨a, ha, h⟩ => ha.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => (hq (measurableSet_singleton a)).inter (hf a hs)
end BudgetCounterProcess
end
/- BudgetCounterProcess -/
section
namespace BudgetCounterProcess
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
variable (K m N : ℕ) (B : ℝ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
local notation "Δ" => initialMaxDegree n G
local notation "run" => fun ω => budgetRefreshRun K m n G η t false S ω
local notation "stopAt" => counterStop K m N B (n := n) G η t S
local notation "P" => counterProjection K m N B (n := n) G η t S
local notation "W" => counterVariance K m N B (n := n) G η t S
local notation "Z" => counterInnovation K m N B (n := n) G η t S
theorem counterStep_recurrences (hctx : CounterContext n G) (ω : ℕ → ℝ) (i : ℕ)
    (hi : i < stopAt ω) :
    counterError (run ω (i + 1)) =
      P i ω * counterError (run ω i) * (P i ω).transpose + Z i ω ∧
    counterWeightedTrue Δ (run ω (i + 1)) =
      P i ω * counterWeightedTrue Δ (run ω i) * (P i ω).transpose + W i ω := by
  classical
  let p := budgetSamplingRate K m η Δ
  let s := run ω i
  let a := BudgetAdjacency.counterRunControl K m (n := n) G η t S i ω
  have hstep : run ω (i + 1) = applyCounterControl p (ω i) s a := by
    exact BudgetAdjacency.refreshStep_applyCounterControl K m n G η t S ω i s
  have hP : P i ω = (match (generalizing := false) a with
      | .refresh u _ _ => resetProjection u
      | _ => 1) := by
    simp [counterProjection, stoppedCounterObservation, hi, a]
  have hW : W i ω = Matrix.diagonal (fun v =>
      match (generalizing := false) a with
      | .refresh u _ id => counterVariancePayoff (counterRepairInput s id) u v Δ
      | _ => 0) := by
    simp [counterVariance, stoppedCounterObservation, hi, s, a]
  have hZ : Z i ω = Matrix.diagonal (fun v =>
      match (generalizing := false) a with
      | .refresh u _ id => counterDrawIncrement (counterRepairInput s id) u v (ω i)
      | _ => 0) := by
    unfold counterInnovation
    congr 1
    funext v
    rw [counterInnovationEntry_agrees K m N B G η t S hctx]
    simp [stoppedCounterObservation, hi, s, a]
  rw [hstep, hP, hW, hZ]
  clear hstep hP hW hZ
  cases a with
  | idle | stop | sample =>
    simp [applyCounterControl, counterError, counterWeightedTrue, s]
  | refresh u flag id =>
    have he : counterError (counterRepairInput s id) = counterError s := by
      cases id <;> rfl
    have hw : counterWeightedTrue Δ (counterRepairInput s id) = counterWeightedTrue Δ s := by
      cases id <;> rfl
    have ha : applyCounterControl p (ω i) s (.refresh u flag id) =
        contract u flag false (ω i) (counterRepairInput s id) := by
      cases id <;> rfl
    rw [ha]
    exact ⟨(counterError_contract_matrix _ _ _ _).trans (by rw [he]),
      (trueCounter_contract_variance_matrix _ _ _ _ _).trans (by
        unfold counterWeightedTrue at hw
        rw [hw]
        rfl)⟩
noncomputable def counterShiftMatrix {Ω : Type*}
    (A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Ω → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 0
  | i + 1 => A i
theorem counterStopped_recurrences (hctx : CounterContext n G) (ω : ℕ → ℝ) (i : ℕ) :
    matrixProcess (counterShiftMatrix P) (counterShiftMatrix Z) i ω =
      counterError (run ω (min i (stopAt ω))) ∧
    matrixProcess (counterShiftMatrix P) (counterShiftMatrix W) i ω =
      counterWeightedTrue Δ (run ω (min i (stopAt ω))) := by
  induction i with
  | zero => simp [matrixProcess, budgetRefreshRun, counterError, counterWeightedTrue]
  | succ i ih =>
    simp only [matrixProcess, counterShiftMatrix, ih.1, ih.2]
    by_cases hi : i < stopAt ω
    · rw [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
      exact ⟨(counterStep_recurrences K m N B G η t S hctx ω i hi).1.symm,
        (counterStep_recurrences K m N B G η t S hctx ω i hi).2.symm⟩
    · rw [min_eq_right (Nat.le_of_not_gt hi),
          min_eq_right ((Nat.le_of_not_gt hi).trans (Nat.le_succ i))]
      have hZ : Z i ω = 0 := by
        simp [counterInnovation, counterInnovationEntry, counterDrawChoice, hi,
          counterNoDraw, markedIncidentIncrement]
      simp [counterProjection, counterVariance, stoppedCounterObservation, hi, hZ]
theorem counterRun_trueCounter_nonneg (ω : ℕ → ℝ) (i : ℕ) (v : Fin n) :
    0 ≤ (run ω i).trueCounter v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let p := budgetSamplingRate K m η Δ
    let s := run ω i
    let a := BudgetAdjacency.counterRunControl K m (n := n) G η t S i ω
    have h : run ω (i + 1) = applyCounterControl p (ω i) s a :=
      BudgetAdjacency.refreshStep_applyCounterControl K m n G η t S ω i s
    rw [h]
    cases a with
    | idle | stop | sample => exact ih
    | refresh u flag id =>
      change 0 ≤ s.trueCounter v at ih
      have htc : (counterRepairInput s id).trueCounter v = s.trueCounter v := by
        cases id <;> rfl
      have ha : applyCounterControl p (ω i) s (.refresh u flag id) =
          contract u flag false (ω i) (counterRepairInput s id) := by
        cases id <;> rfl
      rw [ha]
      by_cases huv : v = u
      · simp [contract, huv]
      · simp only [contract, huv, ↓reduceIte, htc]
        exact add_nonneg ih (Nat.cast_nonneg _)
theorem counterRun_trueCounter_succ_bound (hctx : CounterContext n G) (ω : ℕ → ℝ)
    (i : ℕ) (v : Fin n) :
    (run ω (i + 1)).trueCounter v ≤ (run ω i).trueCounter v + Δ := by
  let p := budgetSamplingRate K m η Δ
  let s := run ω i
  let a := BudgetAdjacency.counterRunControl K m (n := n) G η t S i ω
  have h : run ω (i + 1) = applyCounterControl p (ω i) s a :=
    BudgetAdjacency.refreshStep_applyCounterControl K m n G η t S ω i s
  rw [h]
  cases a with
  | idle | stop | sample => exact le_add_of_nonneg_right hctx.2.2.le
  | refresh u flag id =>
    have htc : (counterRepairInput s id).trueCounter v = s.trueCounter v := by
      cases id <;> rfl
    have ha : applyCounterControl p (ω i) s (.refresh u flag id) =
        contract u flag false (ω i) (counterRepairInput s id) := by
      cases id <;> rfl
    rw [ha, ← htc]
    exact contract_trueCounter_le_previous_add_degree (counterRepairInput s id) u v flag false (ω i) Δ
      (by rw [htc]; exact counterRun_trueCounter_nonneg K m G η t S ω i v)
      (counterRepairInput_incident_length_le_degree K m G η t S hctx i ω u id)
end BudgetCounterProcess
end
/- BudgetCounterProcess -/
section
namespace BudgetCounterProcess
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
open Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
theorem opNorm_diagonal_le {n : ℕ} (a : Fin n → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (ha : ∀ v, |a v| ≤ R) : opNorm (Matrix.diagonal a) ≤ R := by
  change ‖(Matrix.diagonal a : Matrix (Fin n) (Fin n) ℝ)‖ ≤ R
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hR).mpr (fun v => by simpa [Real.norm_eq_abs] using ha v)
theorem loewner_diagonal_of_le {n : ℕ} (a b : Fin n → ℝ) (h : ∀ v, a v ≤ b v) :
    Loewner (Matrix.diagonal a) (Matrix.diagonal b) := by
  intro x
  apply Finset.sum_le_sum
  intro u _
  simp [Matrix.diagonal_apply, mul_ite, ite_mul]
  calc
    x u * a u * x u = a u * (x u) ^ 2 := by ring
    _ ≤ b u * (x u) ^ 2 := mul_le_mul_of_nonneg_right (h u) (sq_nonneg _)
    _ = _ := by ring
theorem resetProjection_contractive {n : ℕ} (u : Fin n) :
    Loewner (resetProjection u * (resetProjection u).transpose) 1 := by
  have h := resetProjection_diagonal u (fun _ => 1)
  rw [Matrix.diagonal_one, mul_one] at h
  rw [h, ← Matrix.diagonal_one]
  exact loewner_diagonal_of_le _ _ (fun v => by split <;> norm_num)
end BudgetCounterProcess
end
/- BudgetCounterProcess -/
section
namespace BudgetCounterProcess
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
open Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
variable (K m N : ℕ) (B : ℝ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
local notation "Δ" => initialMaxDegree n G
local notation "run" => fun ω => budgetRefreshRun K m n G η t false S ω
local notation "stopAt" => counterStop K m N B (n := n) G η t S
local notation "P" => counterProjection K m N B (n := n) G η t S
local notation "W" => counterVariance K m N B (n := n) G η t S
local notation "Z" => counterInnovation K m N B (n := n) G η t S
local notation "q" => counterDrawChoice K m N B G η t S
theorem counterProjection_entry_measurable (hS : Measurable S) (i : ℕ) (u v : Fin n) :
    Measurable[tapePast i] (fun ω => P i ω u v) := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  let observe : RefreshState n → CounterControl n → ℝ := fun _ a =>
    match a with
    | .refresh w _ _ => resetProjection w u v
    | _ => I u v
  have h := stoppedCounterObservation_predictable K m N B G η t S hS (I u v) observe (fun _ _ _ => rfl) i
  have he : (fun ω => P i ω u v) = stoppedCounterObservation K m N B G η t S (I u v) observe i := by
    funext ω
    by_cases hi : i < stopAt ω
    · simp only [counterProjection, stoppedCounterObservation, if_pos hi]
      cases BudgetAdjacency.counterRunControl K m (n := n) G η t S i ω <;> rfl
    · simp [counterProjection, stoppedCounterObservation, hi, I]
  rwa [he]
theorem counterVariance_entry_measurable (hS : Measurable S) (i : ℕ) (u v : Fin n) :
    Measurable[tapePast i] (fun ω => W i ω u v) := by
  by_cases huv : u = v
  · subst v
    simpa only [counterVariance, Matrix.diagonal_apply_eq] using
      stoppedCounterObservation_predictable K m N B G η t S hS 0
        (fun s a => match a with
          | .refresh w _ id => counterVariancePayoff (counterRepairInput s id) w u Δ
          | _ => 0)
        (by intro c ω a; cases a with
            | refresh w f id => cases id <;> rfl
            | idle | stop | sample => rfl) i
  · simp [counterVariance, Matrix.diagonal_apply_ne _ huv, measurable_const]
theorem counterInnovation_entry_measurable (hS : Measurable S) (i : ℕ) (u v : Fin n) :
    Measurable[tapePast (i + 1)] (fun ω => Z i ω u v) := by
  by_cases huv : u = v
  · subst v
    simpa [counterInnovation] using counterInnovationEntry_measurable K m N B G η t S hS i u
  · simp [counterInnovation, Matrix.diagonal_apply_ne _ huv, measurable_const]
theorem counterProjection_contractive (i : ℕ) (ω : ℕ → ℝ) :
    Loewner (P i ω * (P i ω).transpose) 1 := by
  unfold counterProjection stoppedCounterObservation
  split
  · cases BudgetAdjacency.counterRunControl K m (n := n) G η t S i ω with
    | refresh u f id => exact resetProjection_contractive u
    | idle | stop | sample => intro x; simp
  · intro x
    simp
theorem counterInnovation_mean (hS : Measurable S) (i : ℕ) :
    ∀ᵐ ω ∂continuousTapeLaw, conditionalMatrix continuousTapeLaw (tapePast i) (Z i) ω = 0 := by
  have h : ∀ᵐ ω ∂continuousTapeLaw, ∀ v : Fin n,
      continuousTapeLaw[counterInnovationEntry K m N B G η t S i v | tapePast i] ω = 0 :=
    ae_all_iff.mpr (fun v => (counterInnovationEntry_moments K m N B G η t S hS i v).1)
  filter_upwards [h] with ω hω
  ext u v
  by_cases huv : u = v
  · subst v
    simpa [conditionalMatrix, counterInnovation] using hω u
  · simp [conditionalMatrix, counterInnovation, Matrix.diagonal_apply_ne _ huv,
      condExp_const (tapePast.le i)]
noncomputable def counterConditionalVariance (i : ℕ) (v : Fin n) (ω : ℕ → ℝ) : ℝ :=
  let a := (q i v ω).val
  (a.2.card : ℝ) * (a.1 - (a.2.card : ℝ))
theorem counterInnovation_secondMoment (hS : Measurable S) (i : ℕ) :
    ∀ᵐ ω ∂continuousTapeLaw,
      conditionalMatrix continuousTapeLaw (tapePast i) (fun ω => Z i ω * Z i ω) ω =
        Matrix.diagonal (fun v => counterConditionalVariance K m N B G η t S i v ω) := by
  have h : ∀ᵐ ω ∂continuousTapeLaw, ∀ v : Fin n,
      continuousTapeLaw[fun ξ => (counterInnovationEntry K m N B G η t S i v ξ) ^ 2 | tapePast i] ω =
        counterConditionalVariance K m N B G η t S i v ω :=
    ae_all_iff.mpr (fun v => (counterInnovationEntry_moments K m N B G η t S hS i v).2)
  filter_upwards [h] with ω hω
  ext u v
  by_cases huv : u = v
  · subst v
    simpa [conditionalMatrix, counterInnovation, counterConditionalVariance,
      Matrix.diagonal_mul_diagonal, pow_two] using hω u
  · simp [conditionalMatrix, counterInnovation, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_ne _ huv, condExp_const (tapePast.le i)]
theorem counterVariance_dominates (hctx : CounterContext n G) (i : ℕ) (ω : ℕ → ℝ) :
    Loewner (Matrix.diagonal (fun v => counterConditionalVariance K m N B G η t S i v ω)) (W i ω) := by
  classical
  unfold counterVariance
  apply loewner_diagonal_of_le
  intro v
  unfold counterConditionalVariance counterDrawChoice stoppedCounterObservation
  dsimp only
  by_cases hi : i < stopAt ω
  · rw [if_pos hi, if_pos hi]
    cases h : BudgetAdjacency.counterRunControl K m (n := n) G η t S i ω with
    | idle | stop | sample => simp [counterProblemOfControl, counterNoDraw]
    | refresh u f id =>
      simp only [counterProblemOfControl]
      let s := counterRepairInput (run ω i) id
      have hΔ := counterRepairInput_incident_length_le_degree K m G η t S hctx i ω u id
      have hcard : ((incidentNeighborSlots s u v).card : ℝ) =
          if v = u then 0 else (multiplicity s.live u.val v.val : ℝ) := by
        by_cases huv : v = u
        · subst v
          simp [incidentNeighborSlots_self s u (counterRepairInput_loopless K m G η t S hctx ω i id)]
        · simp [huv, incidentNeighborSlots_card]
      split
      · change ((incidentNeighborSlots s u v).card : ℝ) *
            ((incident s.live u.val).length - ((incidentNeighborSlots s u v).card : ℝ)) ≤
          counterVariancePayoff s u v Δ
        rw [hcard]
        by_cases huv : v = u
        · simp [counterVariancePayoff, huv]
        · simp only [counterVariancePayoff, if_neg huv]
          have hm : (0 : ℝ) ≤ multiplicity s.live u.val v.val := Nat.cast_nonneg _
          rw [mul_comm Δ]
          apply mul_le_mul_of_nonneg_left _ hm
          change ((incident s.live u.val).length : ℝ) ≤ Δ at hΔ
          linarith
      · have hΔpos : 0 ≤ Δ := hctx.2.2.le
        simp only [counterNoDraw, Finset.card_empty, Nat.cast_zero, zero_mul]
        unfold counterVariancePayoff
        split <;> positivity
  · simp [hi, counterNoDraw]
theorem counterInnovation_norm_bound (hctx : CounterContext n G) (i : ℕ) (ω : ℕ → ℝ) :
    opNorm (Z i ω) ≤ Δ := by
  have hΔ : 0 ≤ Δ := hctx.2.2.le
  apply opNorm_diagonal_le _ _ hΔ
  intro v
  rw [counterInnovationEntry_agrees K m N B G η t S hctx]
  unfold stoppedCounterObservation
  split
  · cases BudgetAdjacency.counterRunControl K m (n := n) G η t S i ω with
    | refresh u f id =>
      exact counterDrawIncrement_abs_le _ _ _ _ _
        (counterRepairInput_incident_length_le_degree K m G η t S hctx i ω u id)
    | idle | stop | sample => simpa using hΔ
  · simpa using hΔ
end BudgetCounterProcess
end
/- BudgetCounterTailConstants -/
section
namespace BudgetAdjacency
open AdaptiveRefresh.Main
theorem counter_tail_constants (m g k : ℕ) (Δ c : ℝ)
    (hg : g ≤ m) (hk : k ≤ 2*m) (hd : 0 < Δ) (hc : 0 < c) :
    let M : ℝ := ((max 2 m : ℕ) : ℝ)
    let a := 4*(c+13)+32
    let τ := a*Δ*Real.log M
    2 * k * ((8*(g+1)^2 : ℕ) + 1 : ℝ) *
      freedmanFactor Δ (Δ*(τ+10*Δ)) τ ≤ budgetFailureHalf m c / 4 := by
  dsimp only
  let M : ℝ := ((max 2 m : ℕ) : ℝ)
  let L := Real.log M
  let a := 4*(c+13)+32
  let τ := a*Δ*L
  let V := Δ*(τ+10*Δ)
  let den := 2*V + (2/3:ℝ)*Δ*τ
  have hM2 : (2:ℝ) ≤ M := by dsimp [M]; exact_mod_cast le_max_left 2 m
  have hM : 0 < M := by linarith
  have hL : (1/2:ℝ) ≤ L := (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
    (Real.log_le_log (by norm_num) hM2)
  have hL0 : 0 < L := by linarith
  have ha : 80 ≤ a := by dsimp [a]; linarith
  have ha0 : 0 < a := by linarith
  have hden : 0 < den := by dsimp [den,V,τ]; positivity
  have haL : 15 ≤ a*L := by
    have h := mul_le_mul_of_nonneg_left hL ha0.le
    linarith
  have hD : den ≤ 4*a*Δ^2*L := by
    dsimp [den,V,τ]
    have h := mul_le_mul_of_nonneg_right haL (sq_nonneg Δ)
    nlinarith [h]
  have he : (c+13)*L ≤ τ^2/den := by
    apply (le_div_iff₀ hden).mpr
    have ha' : (c+13)*L ≤ (a/4)*L :=
      mul_le_mul_of_nonneg_right (by dsimp [a]; linarith) hL0.le
    calc
      _ ≤ ((a/4)*L)*(4*a*Δ^2*L) := by gcongr
      _ = τ^2 := by dsimp [τ]; ring
  have hG : (g:ℝ) ≤ M := by dsimp [M]; exact_mod_cast hg.trans (le_max_right 2 m)
  have hdim : (k:ℝ) ≤ 2*M := by dsimp [M]; exact_mod_cast hk.trans (Nat.mul_le_mul_left 2 (le_max_right 2 m))
  have hN : ((8*(g+1)^2 : ℕ) + 1 : ℝ) ≤ 19*M^2 := by
    push_cast
    have hquad : ((g:ℝ)+1)^2 ≤ (M+1)^2 := by gcongr
    nlinarith [mul_nonneg (sub_nonneg.mpr hM2) (show 0 ≤ 3*M+2 by positivity)]
  have h76 : (76:ℝ) ≤ M^7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hM2 7
    norm_num at h
    linarith
  have hsize : 2 * (k:ℝ) * ((8*(g+1)^2 : ℕ) + 1 : ℝ) ≤ M^10 := by
    calc
      _ ≤ 2*(2*M)*(19*M^2) := by gcongr
      _ = 76*M^3 := by ring
      _ ≤ M^7*M^3 := by gcongr
      _ = _ := by ring
  have ht : freedmanFactor Δ V τ ≤ Real.exp (-(c+13)*L) := by
    unfold freedmanFactor
    rw [if_neg hden.ne', neg_div]
    exact Real.exp_le_exp.mpr (by linarith)
  change 2*k*((8*(g+1)^2 : ℕ) + 1 : ℝ) * freedmanFactor Δ V τ ≤ _
  calc
    _ ≤ M^10 * Real.exp (-(c+13)*L) := by
      apply mul_le_mul hsize ht _ (by positivity)
      unfold freedmanFactor
      split <;> positivity
    _ = Real.rpow M (-c) * M⁻¹^3 := by
      dsimp [L]
      rw [show M^10 = Real.exp (10 * Real.log M) by
        simpa [Real.exp_log hM] using (Real.exp_nat_mul (Real.log M) 10).symm,
        ← Real.exp_add, show M ^ (-c : ℝ) = Real.exp (Real.log M * -c) from Real.rpow_def_of_pos hM (-c),
        inv_pow, show M^3 = Real.exp (3 * Real.log M) by
          simpa [Real.exp_log hM] using (Real.exp_nat_mul (Real.log M) 3).symm,
        ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    _ ≤ budgetFailureHalf m c / 4 := by
      have hi : M⁻¹^3 ≤ 1/8 := by
        have hh : (2:ℝ)^3 ≤ M^3 := by gcongr
        rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)]
        norm_num at hh
        linarith
      unfold budgetFailureHalf
      change Real.rpow M (-c) * M⁻¹^3 ≤ Real.rpow M (-c) / 2 / 4
      calc
        _ ≤ Real.rpow M (-c) * (1/8) := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hM.le _)
        _ = _ := by ring
end BudgetAdjacency
end
/- BudgetEstimatedCounter -/
section
namespace BudgetCounters
open AdaptiveRefresh.Main
private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact le_trans (le_max_left a b) (ih (max a b))
private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max bs (max a x))
    · exact ih hx
private lemma degree_le_initialMaxDegree (n : ℕ) (G : Graph) (u : Fin n) :
    degree n G u ≤ initialMaxDegree n G := by
  apply mem_le_foldl_max
  exact List.mem_ofFn.mpr ⟨u, rfl⟩
private lemma pairWeights_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]
private lemma incident_length_le_initialMaxDegree (n : ℕ) (G : Graph)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (u : Fin n) :
    ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G := by
  have h1 : ((incident G u.val).length : ℝ) = degree n G u := by
    symm
    exact pairWeights_sum_eq_incident_length n G
      (fun e he =>
        let ⟨hu, hv, huv, _⟩ := hG.2 e he
        ⟨hu, hv, huv, hw e he⟩) u
  rw [h1]
  exact degree_le_initialMaxDegree n G u
private lemma lt_8_of_counterChoice_none {n : ℕ} (Δ : ℝ) (s : RefreshState n)
    (hnone : counterChoice Δ false s = none) (w : Fin n) :
    s.estimated w < 8 * Δ := by
  by_contra hge
  push Not at hge
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨w, Finset.mem_univ w⟩
  obtain ⟨umax, _, humax⟩ := Finset.exists_max_image Finset.univ s.estimated hne
  have h8 : 8 * Δ ≤ s.estimated umax := le_trans hge (humax w (Finset.mem_univ w))
  have hmem : umax ∈ (List.finRange n).filter
      (fun u => decide (8 * Δ ≤ s.estimated u ∧ ∀ v, s.estimated v ≤ s.estimated u)) := by
    rw [List.mem_filter]
    refine ⟨List.mem_finRange umax, ?_⟩
    simp [h8, fun v => humax v (Finset.mem_univ v)]
  have hhead : ((List.finRange n).filter
      (fun u => decide (8 * Δ ≤ s.estimated u ∧ ∀ v, s.estimated v ≤ s.estimated u))).head? = none := by
    simpa [counterChoice] using hnone
  cases hlist : (List.finRange n).filter
      (fun u => decide (8 * Δ ≤ s.estimated u ∧ ∀ v, s.estimated v ≤ s.estimated u)) with
  | nil =>
    rw [hlist] at hmem
    cases hmem
  | cons a as =>
    rw [hlist] at hhead
    simp at hhead
private lemma contract_estimated_invariant {n : ℕ} (G : Graph) (Δ : ℝ) (hΔ : 0 < Δ)
    (hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ Δ)
    (u : Fin n) (isCounter : Bool) (x : ℝ) (s : RefreshState n)
    (hs_live : s.live.Sublist G)
    (hs_others : ∀ w : Fin n, w ≠ u → s.estimated w < 8 * Δ) :
    let s' := contract u isCounter false x s
    s'.live.Sublist G ∧
      (∀ w₁ w₂ : Fin n, 8 * Δ ≤ s'.estimated w₁ → 8 * Δ ≤ s'.estimated w₂ → w₁ = w₂) ∧
      (∀ w : Fin n, s'.estimated w < 9 * Δ) := by
  dsimp only [contract]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hE : ((incident s.live u.val).length : ℝ) ≤ Δ := by
    have hsub : (incident s.live u.val).Sublist (incident G u.val) := hs_live.filter _
    exact le_trans (Nat.cast_le.mpr hsub.length_le) (hinc u)
  have hac_lt : ∀ w : Fin n, Function.update s.estimated u 0 w < 8 * Δ := by
    intro w
    by_cases hw : w = u
    · subst hw; simp [hΔ]
    · simp [Function.update_of_ne hw, hs_others w hw]
  refine ⟨hs_live, ?_, ?_⟩
  · intro w₁ w₂ hw₁ hw₂
    cases hdraw : incidentDraw (incident s.live u.val) x with
    | none =>
      rw [hdraw] at hw₁
      exact absurd hw₁ (not_le_of_gt (hac_lt w₁))
    | some e =>
      rw [hdraw] at hw₁ hw₂
      dsimp only at hw₁ hw₂
      have hv₁ : w₁.val = if e.u = u.val then e.v else e.u := by
        by_contra hne
        simp only [hne, ↓reduceIte, add_zero] at hw₁
        exact absurd hw₁ (not_le_of_gt (hac_lt w₁))
      have hv₂ : w₂.val = if e.u = u.val then e.v else e.u := by
        by_contra hne
        simp only [hne, ↓reduceIte, add_zero] at hw₂
        exact absurd hw₂ (not_le_of_gt (hac_lt w₂))
      exact Fin.ext (hv₁.trans hv₂.symm)
  · intro w
    cases hdraw : incidentDraw (incident s.live u.val) x with
    | none =>
      dsimp only
      linarith [hac_lt w, hΔ]
    | some e =>
      dsimp only
      have h1 := hac_lt w
      by_cases hw : w.val = if e.u = u.val then e.v else e.u
      · simp only [hw, ↓reduceIte]
        linarith
      · simp only [hw, ↓reduceIte, add_zero]
        linarith
private lemma refreshRun_estimated_invariant (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hΔ : 0 < initialMaxDegree n G) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := budgetRefreshRun K m n G η t false S ω i
    let Δ := initialMaxDegree n G
    s.live.Sublist G ∧
      (∀ w₁ w₂ : Fin n, 8 * Δ ≤ s.estimated w₁ → 8 * Δ ≤ s.estimated w₂ → w₁ = w₂) ∧
      (∀ w : Fin n, s.estimated w < 9 * Δ) := by
  have hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G :=
    incident_length_le_initialMaxDegree n G hG hw
  induction i with
  | zero =>
    refine ⟨List.Sublist.refl G, ?_, ?_⟩
    · intro w₁ w₂ hw₁
      simp [budgetRefreshRun] at hw₁
      linarith
    · intro w
      simp [budgetRefreshRun]
      linarith
  | succ i ih =>
    rcases ih with ⟨ih_live, ih_uniq, ih_lt⟩
    dsimp only [budgetRefreshRun]
    set s := budgetRefreshRun K m n G η t false S ω i
    dsimp only [budgetRefreshStep]
    by_cases hstop : s.stopped = true
    · simp only [hstop, ↓reduceIte]
      exact ⟨ih_live, ih_uniq, ih_lt⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        exact ⟨ih_live, ih_uniq, ih_lt⟩
      | nil =>
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) false s with
        | some u =>
          dsimp only
          refine contract_estimated_invariant G (initialMaxDegree n G) hΔ hinc u true (ω i) s
            ih_live ?_
          have hmem : u ∈ (List.finRange n).filter
              (fun u => decide (8 * initialMaxDegree n G ≤ s.estimated u ∧
                ∀ v, s.estimated v ≤ s.estimated u)) := by
            have := List.mem_of_mem_head? hcc
            simpa [counterChoice] using this
          have hu8 : 8 * initialMaxDegree n G ≤ s.estimated u := by
            have hf := (List.mem_filter.mp hmem).2
            simp only [decide_eq_true_eq] at hf
            exact hf.1
          intro w hwu
          by_contra hge
          push Not at hge
          exact hwu (ih_uniq w u hge hu8)
        | none =>
          dsimp only
          have hall : ∀ w : Fin n, s.estimated w < 8 * initialMaxDegree n G :=
            lt_8_of_counterChoice_none (initialMaxDegree n G) s hcc
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only
            exact contract_estimated_invariant G (initialMaxDegree n G) hΔ hinc u false (ω i) s
              ih_live (fun w _ => hall w)
          | none =>
            dsimp only
            split_ifs with hdel
            · exact ⟨ih_live, ih_uniq, ih_lt⟩
            · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                  s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
              | mk fst snd =>
                cases fst with
                | nil => exact ⟨ih_live, ih_uniq, ih_lt⟩
                | cons a as =>
                  cases a with
                  | zero => exact ⟨ih_live, ih_uniq, ih_lt⟩
                  | succ k =>
                    cases k with
                    | succ _ => exact ⟨ih_live, ih_uniq, ih_lt⟩
                    | zero =>
                      cases as with
                      | nil => exact ⟨ih_live, ih_uniq, ih_lt⟩
                      | cons id bs =>
                        cases bs with
                        | cons _ _ => exact ⟨ih_live, ih_uniq, ih_lt⟩
                        | nil =>
                          cases snd with
                          | cons _ _ => exact ⟨ih_live, ih_uniq, ih_lt⟩
                          | nil =>
                            simp only [Nat.zero_add]
                            cases hfind : s.live.find? (fun e => e.id = id) with
                            | none => exact ⟨ih_live, ih_uniq, ih_lt⟩
                            | some e =>
                              dsimp only
                              split_ifs with hu
                              · have hs'_live : (s.live.filter (fun e => e.id ≠ id)).Sublist G :=
                                  (List.filter_sublist).trans ih_live
                                let s' : RefreshState n := { s with live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1, history := (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]) ++ [1, id], s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) }
                                exact contract_estimated_invariant G (initialMaxDegree n G) hΔ hinc
                                  ⟨e.u, hu⟩ false (ω i) s' hs'_live (fun w _ => hall w)
                              · exact ⟨ih_live, ih_uniq, ih_lt⟩
theorem estimated_counter (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hΔ : 0 < initialMaxDegree n G) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (v : Fin n) :
    (budgetRefreshRun K m n G η t false S ω i).estimated v < 9 * initialMaxDegree n G :=
  (refreshRun_estimated_invariant K m n G η t hG hw hΔ S ω i).2.2 v
end BudgetCounters
end
/- BudgetCounterBarrier -/
section
namespace BudgetAdjacency
open AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
/-- The same stopping argument as Lemma 4.8, for a finite horizon and an arbitrary
confidence-dependent error threshold. -/
theorem true_counter_from_stopped_error (K m n T N : ℕ) (η : ℝ) (G : Graph)
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hd : 0 < initialMaxDegree n G) (S : Strategy) (ω : ℕ → ℝ) (τ : ℝ)
    (herror : let run := budgetRefreshRun K m n G η T false S ω
      let B := τ + 9*initialMaxDegree n G
      ∀ i ≤ counterBarrier run N (fun _ => True) (fun _ => True)
        (fun s => ∀ v, s.trueCounter v ≤ B),
        opNorm (counterError (run i)) ≤ τ) :
    ∀ i ≤ N, ∀ v,
      (budgetRefreshRun K m n G η T false S ω i).trueCounter v ≤ τ+9*initialMaxDegree n G := by
  let run := budgetRefreshRun K m n G η T false S ω
  let B := τ+9*initialMaxDegree n G
  have imply (i : ℕ) (ha : opNorm (counterError (run i)) ≤ τ) (v : Fin n) :
      (run i).trueCounter v ≤ B := by
    have he := BudgetCounters.estimated_counter K m n G η T hg hw hd S ω i v
    change ‖Matrix.diagonal (fun u => (run i).trueCounter u - (run i).estimated u)‖ ≤ τ at ha
    rw [Matrix.l2_opNorm_diagonal] at ha
    have hτ : 0 ≤ τ := (norm_nonneg _).trans ha
    have hv := (pi_norm_le_iff_of_nonneg hτ).mp ha v
    rw [Real.norm_eq_abs] at hv
    have hv' := (le_abs_self _).trans hv
    change (run i).estimated v < 9*initialMaxDegree n G at he
    dsimp [B]
    linarith
  have hAll := counterBarrier_lift run N (fun _ => True) (fun _ => True)
    (fun s => ∀ v, s.trueCounter v ≤ B) (fun s => opNorm (counterError s) ≤ τ)
    (fun _ _ _ _ => trivial) (fun _ _ _ h => (h trivial).elim) (fun i h => imply i h) herror
  exact fun i hi => imply i (hAll i hi trivial)
end BudgetAdjacency
end
/- BudgetStoppedCounterReduction -/
section
namespace BudgetAdjacency
open MeasureTheory AdaptiveRefresh.Main
/-- An amplified form of the stopped counter-error estimate from Lemma 4.8. -/
def StoppedCounterErrorTail (c : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧
    ∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      1 ≤ K → 0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m →
      (∀ e ∈ G, e.weight = 1) → Measurable S → G ≠ [] →
      budgetSamplingRate K m η (initialMaxDegree n G) < 1 →
      let Δ := initialMaxDegree n G
      let τ := A*Δ*Real.log ((max 2 m : ℕ) : ℝ)
      let N := 8*(G.length+1)^2
      let run := budgetRefreshRun K m n G η T false S
      let stop ω := counterBarrier (run ω) N (fun _ => True) (fun _ => True)
        (fun s => ∀ v, s.trueCounter v ≤ τ+9*Δ)
      continuousTapeLaw {ω | ∃ i ≤ stop ω, τ < opNorm (counterError (run ω i))} ≤
        ENNReal.ofReal (budgetFailureHalf m c / 4)
theorem trueCounterTail_of_stopped (c : ℝ) (h : StoppedCounterErrorTail c) : TrueCounterTail c := by
  obtain ⟨A,hA,hbound⟩ := h
  refine ⟨A+20,by linarith,?_⟩
  intro K n m T η G S hK he hu hg hm hw hS hne hs
  let Δ := initialMaxDegree n G
  let L := Real.log ((max 2 m : ℕ) : ℝ)
  let τ := A*Δ*L
  let N := 8*(G.length+1)^2
  let run := budgetRefreshRun K m n G η T false S
  let stop ω := counterBarrier (run ω) N (fun _ => True) (fun _ => True)
    (fun s => ∀ v, s.trueCounter v ≤ τ+9*Δ)
  have hΔ := delta_pos n G hg hw hne
  have hL : (1/2 : ℝ) ≤ L := (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_left 2 m))
  refine (measure_mono ?_).trans (hbound K n m T η G S hK he hu hg hm hw hS hne hs)
  intro ω hω
  obtain ⟨i,hi,v,hvi⟩ := hω
  by_contra hb
  have hlocal (j : ℕ) (hj : j ≤ stop ω) : opNorm (counterError (run ω j)) ≤ τ :=
    le_of_not_gt (fun hgt => hb ⟨j,hj,hgt⟩)
  have hvc := true_counter_from_stopped_error K m n T N η G hg hw hΔ S ω τ hlocal i hi v
  have hscale := mul_le_mul_of_nonneg_right hL hΔ.le
  change (A+20-2)*Δ*L < (run ω i).trueCounter v at hvi
  change (run ω i).trueCounter v ≤ τ+9*Δ at hvc
  dsimp [τ] at hvc
  nlinarith
end BudgetAdjacency
end
/- BudgetCounterTailProof -/
section
namespace BudgetAdjacency
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
open BudgetCounterProcess
private theorem increment_zero_off_endpoints {n : ℕ} (G : Graph)
    (s : RefreshState n) (hsub : s.live.Sublist G) (u v : Fin n) (x : ℝ)
    (h : ∀ e ∈ G, v.val ≠ e.u ∧ v.val ≠ e.v) :
    counterDrawIncrement s u v x = 0 := by
  have hz : AdaptiveRefresh.Main.multiplicity s.live u.val v.val = 0 := by
    unfold AdaptiveRefresh.Main.multiplicity
    have he : s.live.filter (fun e => (e.u = u.val ∧ e.v = v.val) ∨
        (e.u = v.val ∧ e.v = u.val)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨hm,hp⟩ := List.mem_filter.mp he
      obtain ⟨ha,hb⟩ := h e (hsub.subset hm)
      simp [ne_comm.mp ha,ne_comm.mp hb] at hp
    rw [he]
    rfl
  unfold counterDrawIncrement counterDrawContribution
  rw [hz, Nat.cast_zero, ite_self, zero_sub, neg_eq_zero]
  dsimp only
  split
  · rfl
  next e he =>
    have hmem : e ∈ incident s.live u.val := List.mem_iff_getElem?.mpr ⟨_,he⟩
    obtain ⟨ha,hb⟩ := h e (hsub.subset (List.mem_filter.mp hmem).1)
    split <;> simp [ha,hb]
set_option maxHeartbeats 1200000 in
theorem stopped_counter_tail (c : ℝ) (hc : 0 < c) : StoppedCounterErrorTail c := by
  let A := 4*(c+13)+32
  have hA : 0 < A := by dsimp [A]; linarith
  refine ⟨A,hA.le,?_⟩
  intro K n m T η G S _ _ _ hg hm hw hS hne _
  dsimp only
  let Δ := initialMaxDegree n G
  let N := 8*(G.length+1)^2
  let τ := A*Δ*Real.log ((max 2 m : ℕ) : ℝ)
  let B := τ+9*Δ
  let V := Δ*(B+Δ)
  let run := budgetRefreshRun K m n G η T false S
  let stop := BudgetCounterProcess.counterStop K m N B (n := n) G η T S
  let P := counterShiftMatrix (BudgetCounterProcess.counterProjection K m N B (n := n) G η T S)
  let W := counterShiftMatrix (BudgetCounterProcess.counterVariance K m N B (n := n) G η T S)
  let Z := counterShiftMatrix (BudgetCounterProcess.counterInnovation K m N B (n := n) G η T S)
  let D (i : ℕ) (ω : ℕ → ℝ) (v : Fin n) := P i ω v v
  have hd := delta_pos n G hg hw hne
  have hctx : CounterContext n G := ⟨hg,hw,hd⟩
  have hM : (1:ℝ) ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
  have hlog := Real.log_nonneg hM
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨k,hk,hkm,f,hf⟩ := active_endpoints n m G hg hm hne
  have hD (i : ℕ) (ω : ℕ → ℝ) : Matrix.diagonal (D i ω) = P i ω := by
    cases i with
    | zero => simp [D,P,counterShiftMatrix]
    | succ i =>
      by_cases hi : i < stop ω
      · cases h : BudgetAdjacency.counterRunControl K m (n := n) G η T S i ω <;>
          simp [D,P,counterShiftMatrix,BudgetCounterProcess.counterProjection,
            BudgetCounterProcess.stoppedCounterObservation,hi,stop,h,resetProjection]
      · simp [D,P,counterShiftMatrix,BudgetCounterProcess.counterProjection,
          BudgetCounterProcess.stoppedCounterObservation,hi,stop]
  let bad := {ω | ∃ i ≤ N, τ ≤ opNorm (matrixProcess P Z i ω) ∧
      opNorm (matrixProcess P W i ω) ≤ V}
  have htail : continuousTapeLaw bad ≤ ENNReal.ofReal (2*k*(N+1)*freedmanFactor Δ V τ) := by
    dsimp only [bad]
    have hp' : (fun i ω => Matrix.diagonal (D i ω)) = P := funext fun i => funext (hD i)
    rw [← hp']
    apply BudgetMatrix.contractive_freedman_supported continuousTapeLaw f hk N tapePast D W Z Δ V τ
      hd.le (by dsimp [V]; positivity) hτ
    · rintro (_|i) hi _ v
      · omega
      exact BudgetCounterProcess.counterProjection_entry_measurable K m N B G η T S hS i v v
    · rintro (_|i) hi _ u v
      · omega
      exact BudgetCounterProcess.counterVariance_entry_measurable K m N B G η T S hS i u v
    · rintro (_|i) hi _ u v
      · omega
      exact BudgetCounterProcess.counterInnovation_entry_measurable K m N B G η T S hS i u v
    · rintro (_|i) hi _
      · omega
      exact Eventually.of_forall fun ω => Matrix.isSymm_diagonal _
    · rintro (_|i) hi _
      · omega
      exact Eventually.of_forall fun ω => Matrix.isSymm_diagonal _
    · rintro (_|i) hi _
      · omega
      exact Eventually.of_forall fun ω => by
        rw [hD]
        exact BudgetCounterProcess.counterProjection_contractive K m N B G η T S i ω
    · rintro (_|i) hi _
      · omega
      exact BudgetCounterProcess.counterInnovation_mean K m N B G η T S hS i
    · rintro (_|i) hi _
      · omega
      filter_upwards [BudgetCounterProcess.counterInnovation_secondMoment K m N B G η T S hS i] with ω he
      change Loewner (conditionalMatrix continuousTapeLaw (tapePast i)
        (fun ξ => BudgetCounterProcess.counterInnovation K m N B (n := n) G η T S i ξ *
          BudgetCounterProcess.counterInnovation K m N B (n := n) G η T S i ξ) ω) _
      rw [he]
      exact BudgetCounterProcess.counterVariance_dominates K m N B G η T S hctx i ω
    · rintro (_|i) hi _
      · omega
      exact Eventually.of_forall (BudgetCounterProcess.counterInnovation_norm_bound K m N B G η T S hctx i)
    · rintro (_|i) ω u v huv
      · rfl
      change Matrix.diagonal _ u v = 0
      by_cases he : u = v
      · subst v
        rw [Matrix.diagonal_apply_eq]
        have huf : u ∉ Set.range f := huv.elim id id
        rw [BudgetCounterProcess.counterInnovationEntry_agrees K m N B G η T S hctx]
        unfold BudgetCounterProcess.stoppedCounterObservation
        split
        · cases h : BudgetAdjacency.counterRunControl K m (n := n) G η T S i ω with
          | idle | stop | sample => rfl
          | refresh v flag id =>
            have hs := ((BudgetCounterProcess.counterRepairInput_sublist (run ω i) id).trans
              (BudgetReplay.refreshRun_live_deletion_bounds K m n G η T S ω i).1)
            exact increment_zero_off_endpoints G _ hs v u (ω i) (fun e he =>
              ⟨fun h' => huf (hf e he u (Or.inl h')), fun h' => huf (hf e he u (Or.inr h'))⟩)
        · rfl
      · exact Matrix.diagonal_apply_ne _ he
  refine (measure_mono ?_).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    obtain ⟨i,hi,herr⟩ := hω
    change i ≤ stop ω at hi
    have hsN : stop ω ≤ N := by
      by_contra! h
      exact (Nat.lt_irrefl N) ((BudgetCounterProcess.stop_lt_iff K m N B (n := n) G η T S ω N).mp h).1
    have hN : i ≤ N := hi.trans hsN
    have hrec := BudgetCounterProcess.counterStopped_recurrences K m N B G η T S hctx ω i
    change matrixProcess P Z i ω = counterError (run ω (min i (stop ω))) ∧
      matrixProcess P W i ω = BudgetCounterProcess.counterWeightedTrue Δ (run ω (min i (stop ω))) at hrec
    rw [min_eq_left hi] at hrec
    refine ⟨i,hN,hrec.1 ▸ herr.le,?_⟩
    rw [hrec.2]
    apply BudgetCounterProcess.opNorm_diagonal_le _ _ (by dsimp [V]; positivity)
    intro v
    rw [abs_of_nonneg (mul_nonneg hd.le
      (BudgetCounterProcess.counterRun_trueCounter_nonneg K m G η T S ω i v))]
    apply mul_le_mul_of_nonneg_left _ hd.le
    cases i with
    | zero => change 0 ≤ B+Δ; positivity
    | succ j =>
      have hj : j < stop ω := Nat.lt_of_succ_le hi
      have hprior := ((BudgetCounterProcess.stop_lt_iff K m N B (n := n) G η T S ω j).mp hj).2 j le_rfl v
      exact (BudgetCounterProcess.counterRun_trueCounter_succ_bound K m G η T S hctx ω j v).trans
        (add_le_add hprior le_rfl)
  · have he : V = Δ*(τ+10*Δ) := by dsimp [V,B]; ring
    rw [he]
    exact counter_tail_constants m G.length k Δ c hm hkm hd hc
end BudgetAdjacency
end

open AdaptiveRefresh.Main MeasureTheory in
theorem solution (c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 2 ≤ B ∧
    ∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      1 ≤ K → 0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m →
      (∀ e ∈ G, e.weight = 1) → Measurable S → G ≠ [] →
      budgetSamplingRate K m η (initialMaxDegree n G) < 1 →
      continuousTapeLaw {ω | ∃ i ≤ 8*(G.length+1)^2, ∃ v,
        (budgetRefreshRun K m n G η T false S ω i).trueCounter v >
          (B-2)*initialMaxDegree n G*Real.log ((max 2 m : ℕ) : ℝ)} ≤
            ENNReal.ofReal (budgetFailureHalf m c / 4) :=
  BudgetAdjacency.trueCounterTail_of_stopped c (BudgetAdjacency.stopped_counter_tail c hc)
