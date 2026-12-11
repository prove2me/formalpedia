-- Prove2me | solution 1 for AdaptiveRefresh.Main.budget_adjacency_tail
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-10T19:52:38.102153+00:00
-- url     : https://prove2.me/submissions/6eff6190-97bb-4e83-be06-7f24072996dd

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
import Mathlib
import Theorems.hex_49.hex_aa.Thm_AdaptiveRefresh_Main_contractive_freedman
import Theorems.hex_d8.hex_41.Thm_AdaptiveRefresh_Main_budget_true_counter_tail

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
/- AdjacencyCoin -/
section
namespace AdaptiveRefresh.Main
open Filter MeasureTheory
private noncomputable def adjacencyUniform : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)
private instance : IsProbabilityMeasure adjacencyUniform where
  measure_univ := by
    rw [adjacencyUniform, Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
noncomputable def adjacencyCoin (p x : ℝ) : ℝ :=
  (if x < p then p⁻¹ else 0) - 1
theorem adjacencyCoin_measurable (p : ℝ) : Measurable (adjacencyCoin p) := by
  exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).sub_const 1
theorem adjacencyCoin_abs_bound (p x : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    |adjacencyCoin p x| ≤ p⁻¹ := by
  have hInv : 1 ≤ p⁻¹ := by
    simpa using inv_anti₀ hp hp1
  unfold adjacencyCoin
  split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
private theorem adjacencyUniform_Iio (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    adjacencyUniform.real (Set.Iio p) = p := by
  change (adjacencyUniform (Set.Iio p)).toReal = p
  rw [adjacencyUniform, Measure.restrict_apply measurableSet_Iio]
  have he : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hp1⟩⟩
  rw [he, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp]
private theorem adjacencyUniform_two_point (p a b : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x, (if x < p then a else b) ∂adjacencyUniform) = p * a + (1 - p) * b := by
  let s := Set.Iio p
  change (∫ x, s.piecewise (fun _ => a) (fun _ => b) x ∂adjacencyUniform) = _
  have hs : MeasurableSet s := measurableSet_Iio
  have h := adjacencyUniform_Iio p hp hp1
  have hc : adjacencyUniform.real sᶜ = 1 - p := by
    rw [measureReal_compl hs, h]
    simp
  rw [integral_piecewise hs (integrable_const a).integrableOn (integrable_const b).integrableOn,
    setIntegral_const, setIntegral_const, show adjacencyUniform.real s = p from h, hc,
    smul_eq_mul, smul_eq_mul]
theorem adjacencyCoin_moments (i : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    (continuousTapeLaw[fun ω => adjacencyCoin p (ω i) | tapePast i] =ᵐ[continuousTapeLaw] fun _ => 0) ∧
    (continuousTapeLaw[fun ω => adjacencyCoin p (ω i) ^ 2 | tapePast i] =ᵐ[continuousTapeLaw]
      fun _ => p⁻¹ - 1) := by
  have hm := adjacencyCoin_measurable p
  have hfirst : (∫ x, adjacencyCoin p x ∂adjacencyUniform) = 0 := by
    have h : (fun x => adjacencyCoin p x) = fun x => if x < p then p⁻¹ - 1 else -1 := by
      funext x
      by_cases hx : x < p <;> simp [adjacencyCoin, hx]
    rw [h, adjacencyUniform_two_point p _ _ hp.le hp1]
    field_simp
    ring
  have hsecond : (∫ x, adjacencyCoin p x ^ 2 ∂adjacencyUniform) = p⁻¹ - 1 := by
    have h : (fun x => adjacencyCoin p x ^ 2) = fun x => if x < p then (p⁻¹ - 1) ^ 2 else 1 := by
      funext x
      by_cases hx : x < p <;> simp [adjacencyCoin, hx]
    rw [h, adjacencyUniform_two_point p _ _ hp.le hp1]
    field_simp
    ring
  constructor
  · have h := continuousTapeLaw_condExp_fresh i (adjacencyCoin p) hm
    change continuousTapeLaw[fun ω => adjacencyCoin p (ω i) | tapePast i] =ᵐ[continuousTapeLaw]
      (fun _ => ∫ x, adjacencyCoin p x ∂adjacencyUniform) at h
    rwa [hfirst] at h
  · have h := continuousTapeLaw_condExp_fresh i (fun x => adjacencyCoin p x ^ 2) (hm.pow_const 2)
    change continuousTapeLaw[fun ω => adjacencyCoin p (ω i) ^ 2 | tapePast i] =ᵐ[continuousTapeLaw]
      (fun _ => ∫ x, adjacencyCoin p x ^ 2 ∂adjacencyUniform) at h
    rwa [hsecond] at h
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
/- CounterStoppedCoefficientsCheck -/
section
namespace AdaptiveRefresh.Main
open Filter MeasureTheory
noncomputable def counterRunControl {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := refreshRun n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))
noncomputable def counterRepairInput {n : ℕ} (s : RefreshState n) (id : Option ℕ) :
    RefreshState n :=
  match id with
  | none => s
  | some id => counterWithDeletion s id
end AdaptiveRefresh.Main
end
/- AdjacencyProcessRecurrenceCheck -/
section
namespace AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
def adjacencyEdge (n : ℕ) (e : Edge) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if (e.u = a.val ∧ e.v = b.val) ∨ (e.v = a.val ∧ e.u = b.val) then 1 else 0
def adjacencyEdgeDiagonal (n : ℕ) (e : Edge) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun a => if a.val = e.u ∨ a.val = e.v then 1 else 0)
theorem adjacencyEdge_symm (n : ℕ) (e : Edge) : (adjacencyEdge n e).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, adjacencyEdge]
  congr 1
  exact propext (by tauto)
theorem adjacency_nil (n : ℕ) : adjacency n [] = 0 := by
  ext a b
  simp [adjacency, pairWeights, SpectralSparsify.Sampling.adjMat]
theorem adjacency_append (n : ℕ) (G H : Graph) :
    adjacency n (G ++ H) = adjacency n G + adjacency n H := by
  ext a b
  simp [adjacency, pairWeights, SpectralSparsify.Sampling.adjMat]
theorem adjacency_single_edge (n : ℕ) (e : Edge) :
    adjacency n [e] = e.weight • adjacencyEdge n e := by
  ext a b
  simp only [adjacency, SpectralSparsify.Sampling.adjMat, Matrix.of_apply, pairWeights,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    adjacencyEdge, Matrix.smul_apply, smul_eq_mul]
  split <;> simp
theorem adjacency_perm (n : ℕ) {G H : Graph} (h : G.Perm H) :
    adjacency n G = adjacency n H := by
  ext a b
  change (G.map _).sum = (H.map _).sum
  exact (h.map _).sum_eq
theorem adjacency_resetProjection {n : ℕ} (u : Fin n) (G : Graph) :
    adjacency n (removeIncident G u.val) =
      resetProjection u * adjacency n G * (resetProjection u).transpose := by
  rw [resetProjection_transpose]
  ext a b
  simp only [resetProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (List.map _ (removeIncident G u.val)).sum =
    (if a = u then 0 else 1) * (List.map _ G).sum * (if b = u then 0 else 1)
  by_cases ha : a = u
  · subst a
    rw [if_pos rfl, zero_mul, zero_mul]
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    have h := (List.mem_filter.mp he).2
    have hu : e.u ≠ u.val ∧ e.v ≠ u.val := of_decide_eq_true h
    simp [hu.1, hu.2]
  · by_cases hb : b = u
    · subst b
      rw [if_pos rfl, mul_zero]
      apply List.sum_eq_zero
      intro w hw
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
      have h := (List.mem_filter.mp he).2
      have hu : e.u ≠ u.val ∧ e.v ≠ u.val := of_decide_eq_true h
      simp [hu.1, hu.2]
    · have ha' : a.val ≠ u.val := fun h => ha (Fin.ext h)
      have hb' : b.val ≠ u.val := fun h => hb (Fin.ext h)
      rw [if_neg ha, if_neg hb, one_mul, mul_one]
      induction G with
      | nil => rfl
      | cons e G ih =>
        simp only [removeIncident, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
        by_cases h : e.u ≠ u.val ∧ e.v ≠ u.val
        · simp [h]
          simpa using ih
        · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, if_false]
          rw [ih]
          have h0 : ¬((e.u = a.val ∧ e.v = b.val) ∨ (e.v = a.val ∧ e.u = b.val)) := by
            rintro (⟨hu,hv⟩ | ⟨hv,hu⟩)
            all_goals exact h ⟨by rwa [hu], by rwa [hv]⟩
          simp [h0]
theorem adjacencyEdge_as_single {n : ℕ} (e : Edge)
    (hu : e.u < n) (hv : e.v < n) (hne : e.u ≠ e.v) :
    let a : Fin n := ⟨e.u, hu⟩
    let b : Fin n := ⟨e.v, hv⟩
    adjacencyEdge n e = Matrix.single a b 1 + Matrix.single b a 1 := by
  dsimp only
  ext i j
  simp only [adjacencyEdge, Matrix.add_apply, Matrix.single, Matrix.of_apply, Fin.ext_iff]
  by_cases hi : e.u = i.val <;> by_cases hj : e.v = j.val <;>
    by_cases hk : e.v = i.val <;> by_cases hl : e.u = j.val <;>
    simp_all [eq_comm]
theorem adjacencyEdge_square {n : ℕ} (e : Edge)
    (hu : e.u < n) (hv : e.v < n) (hne : e.u ≠ e.v) :
    adjacencyEdge n e * adjacencyEdge n e = adjacencyEdgeDiagonal n e := by
  classical
  let a : Fin n := ⟨e.u, hu⟩
  let b : Fin n := ⟨e.v, hv⟩
  have hab : a ≠ b := fun h => hne (Fin.ext_iff.mp h)
  have hba : b ≠ a := Ne.symm hab
  have h := adjacencyEdge_as_single e hu hv hne
  change adjacencyEdge n e = Matrix.single a b 1 + Matrix.single b a 1 at h
  rw [h, add_mul, mul_add, mul_add]
  simp only [Matrix.single_mul_single_of_ne (1 : ℝ) a b a hba (1 : ℝ),
    Matrix.single_mul_single_of_ne (1 : ℝ) b a b hab (1 : ℝ),
    Matrix.single_mul_single_same, mul_one, zero_add, add_zero,
    ← Matrix.diagonal_single, Matrix.diagonal_add]
  unfold adjacencyEdgeDiagonal
  congr 1
  funext v
  have ha : (v.val = e.u) ↔ v = a := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hb : (v.val = e.v) ↔ v = b := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  by_cases hva : v = a <;> by_cases hvb : v = b
  · exact (hab (hva.symm.trans hvb)).elim
  all_goals simp [Pi.single_apply, ha, hb, hva, hvb, hab, hba, a, b, hne, Ne.symm hne]
theorem adjacencyEdge_opNorm_le_one {n : ℕ} (e : Edge)
    (hu : e.u < n) (hv : e.v < n) (hne : e.u ≠ e.v) :
    opNorm (adjacencyEdge n e) ≤ 1 := by
  change ‖adjacencyEdge n e‖ ≤ 1
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (adjacencyEdge n e)
  have hs : (adjacencyEdge n e).conjTranspose = adjacencyEdge n e := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact adjacencyEdge_symm n e
  rw [hs, adjacencyEdge_square e hu hv hne, adjacencyEdgeDiagonal, Matrix.l2_opNorm_diagonal] at h
  have hb : ‖(fun a : Fin n => if a.val = e.u ∨ a.val = e.v then (1 : ℝ) else 0)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)).mpr
      (fun a => by split <;> simp)
  nlinarith [norm_nonneg (adjacencyEdge n e)]
theorem counterControl_pending {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
    (cmd : Option ℕ) :
    match counterControl Δ η t s cmd with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True := by
  by_cases hst : s.stopped = true
  · simp [counterControl, hst]
  · cases hpend : s.pending with
    | cons e es => simp [counterControl, hst, hpend]
    | nil =>
      simp only [counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend]
      cases counterChoice Δ false s with
      | some u => trivial
      | none =>
        dsimp only
        cases degreeChoice η Δ s with
        | some u => trivial
        | none =>
          dsimp only
          by_cases ht : t ≤ s.deletions
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            cases cmd with
            | none => trivial
            | some d =>
              dsimp only
              cases s.live.find? (fun e => e.id = d) with
              | none => trivial
              | some e => by_cases hu : e.u < n <;> simp [hu]
theorem counterControl_deletedEndpoint {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
    (cmd : Option ℕ) (u : Fin n) (flag : Bool) (id : ℕ)
    (hc : counterControl Δ η t s cmd = .refresh u flag (some id)) :
    ∃ e ∈ s.live, e.id = id ∧ e.u = u.val := by
  unfold counterControl at hc
  split at hc
  · contradiction
  · split at hc
    · contradiction
    · split at hc
      · simp at hc
      · split at hc
        · simp at hc
        · split at hc
          · contradiction
          · split at hc
            · contradiction
            · split at hc
              · contradiction
              · rename_i d _ e he
                split at hc
                · simp only [CounterControl.refresh.injEq, Option.some.injEq] at hc
                  obtain ⟨rfl, _, rfl⟩ := hc
                  exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, rfl⟩
                · contradiction
private theorem filter_partition_perm {α : Type*} (p : α → Bool) (l : List α) :
    ((l.filter (fun e => !p e)) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    cases h : p e
    · simpa [h] using ih.cons e
    · simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        using (List.perm_middle : (l.filter (fun e => !p e) ++ e :: l.filter p).Perm
          (e :: (l.filter (fun e => !p e) ++ l.filter p))).trans (ih.cons e)
theorem incident_partition_perm (L : Graph) (u : ℕ) :
    (removeIncident L u ++ incident L u).Perm L := by
  have he : (fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)) =
      (fun e => !decide (e.u = u ∨ e.v = u)) := by
    funext e
    by_cases hu : e.u = u <;> by_cases hv : e.v = u <;> simp [hu, hv]
  unfold incident removeIncident
  rw [he]
  exact filter_partition_perm _ _
theorem refreshRun_partition_perm {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t false S ω i
    (s.transient ++ s.pending).Perm s.live := by
  induction i with
  | zero => simp [refreshRun]
  | succ i ih =>
    dsimp only at ih ⊢
    let s := refreshRun n G η t false S ω i
    let p := samplingRate η (initialMaxDegree n G) G.length
    let a := counterRunControl (n := n) G η t S i ω
    have hc : refreshRun n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
      refreshStep_applyCounterControl n G η t S ω i s
    have hp := counterControl_pending (initialMaxDegree n G) η t s
      (decodeDeleteResponse (S (counterStrategyInput s)))
    change (match (generalizing := false) a with
      | .sample e es => s.pending = e :: es
      | .refresh _ _ _ => s.pending = []
      | _ => True) at hp
    rw [hc]
    cases ha : a with
    | idle | stop => exact ih
    | sample e es =>
      change (s.transient ++ s.pending).Perm s.live at ih
      rw [ha] at hp
      have he : s.pending = e :: es := hp
      rw [he] at ih
      simpa [applyCounterControl, List.append_assoc] using ih
    | refresh u flag id =>
      cases id <;> exact incident_partition_perm _ _
theorem removeIncident_counterDeletion_eq {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (u : Fin n)
    (b : Bool) (id : Option ℕ)
    (h : counterRunControl (n := n) G η t S i ω = .refresh u b id) :
    let s := refreshRun n G η t false S ω i
    removeIncident (counterRepairInput s id).live u.val = removeIncident s.live u.val := by
  dsimp only
  cases id with
  | none => rfl
  | some id =>
    let s := refreshRun n G η t false S ω i
    have hs := (refreshRun_live_deletion_bounds n G η t S ω i).1
    obtain ⟨e, he, hid, hu⟩ :=
      counterControl_deletedEndpoint (initialMaxDegree n G) η t s
        (decodeDeleteResponse (S (counterStrategyInput s))) u b id h
    change removeIncident (s.live.filter fun e => e.id ≠ id) u.val = removeIncident s.live u.val
    unfold removeIncident
    rw [List.filter_filter]
    apply List.filter_congr
    intro f hf
    by_cases hfid : f.id = id
    · have hfe : f = e :=
        List.inj_on_of_nodup_map hG.1 (hs.subset hf) (hs.subset he) (hfid.trans hid.symm)
      simp [hfid, hfe, hu]
    · simp [hfid]
theorem counterRunControl_sample_mem {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (ω : ℕ → ℝ) (i : ℕ) (e : Edge) (es : Graph)
    (h : counterRunControl (n := n) G η t S i ω = .sample e es) : e ∈ G := by
  let s := refreshRun n G η t false S ω i
  have hp := counterControl_pending (initialMaxDegree n G) η t s
    (decodeDeleteResponse (S (counterStrategyInput s)))
  change (match counterRunControl (n := n) G η t S i ω with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True) at hp
  rw [h] at hp
  have hmem : e ∈ s.transient ++ s.pending := by simp [hp]
  have hLive : e ∈ s.live := (refreshRun_partition_perm G η t S ω i).mem_iff.mp hmem
  exact (refreshRun_live_deletion_bounds n G η t S ω i).1.subset hLive
noncomputable def adjacencyControlP {n : ℕ} : CounterControl n → Matrix (Fin n) (Fin n) ℝ
  | .refresh u _ _ => resetProjection u
  | _ => 1
noncomputable def adjacencyControlW {n : ℕ} (p : ℝ) : CounterControl n → Matrix (Fin n) (Fin n) ℝ
  | .sample e _ => p⁻¹ • adjacencyEdgeDiagonal n e
  | _ => 0
noncomputable def adjacencyControlZ {n : ℕ} (p x : ℝ) : CounterControl n → Matrix (Fin n) (Fin n) ℝ
  | .sample e _ => adjacencyCoin p x • adjacencyEdge n e
  | _ => 0
noncomputable def adjacencyStateVariance {n : ℕ} (s : RefreshState n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal s.variance
private theorem adjacencyState_sample {n : ℕ} (s : RefreshState n) (e : Edge) (es : Graph)
    (p x : ℝ) (hw : e.weight = 1) :
    adjacencyError (applyCounterControl p x s (.sample e es)) =
      adjacencyError s + adjacencyCoin p x • adjacencyEdge n e := by
  by_cases h : x < p
  · simp only [applyCounterControl, adjacencyError, if_pos h, adjacency_append,
      adjacency_single_edge, adjacencyCoin, hw]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [adjacencyEdge]
    ring
  · simp only [applyCounterControl, adjacencyError, if_neg h, adjacency_append,
      adjacency_single_edge, adjacencyCoin, hw]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
private theorem adjacencyVariance_sample {n : ℕ} (s : RefreshState n) (e : Edge) (es : Graph)
    (p x : ℝ) :
    adjacencyStateVariance (applyCounterControl p x s (.sample e es)) =
      adjacencyStateVariance s + p⁻¹ • adjacencyEdgeDiagonal n e := by
  simp only [adjacencyStateVariance, adjacencyEdgeDiagonal, applyCounterControl]
  rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext v
  by_cases h : v.val = e.u ∨ v.val = e.v <;> simp [h]
private theorem adjacencyContract_variance {n : ℕ} (s : RefreshState n) (u : Fin n)
    (flag : Bool) (x : ℝ) :
    adjacencyStateVariance (contract u flag false x s) =
      resetProjection u * adjacencyStateVariance s * (resetProjection u).transpose := by
  unfold adjacencyStateVariance
  rw [resetProjection_diagonal]
  congr 1
  funext v
  simp [contract, Function.update_apply]
theorem adjacencyStep_recurrences {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let p := samplingRate η (initialMaxDegree n G) G.length
    let s := refreshRun n G η t false S ω i
    let s' := refreshRun n G η t false S ω (i + 1)
    let a := counterRunControl (n := n) G η t S i ω
    let P := adjacencyControlP a
    adjacencyError s' = P * adjacencyError s * P.transpose + adjacencyControlZ p (ω i) a ∧
    adjacencyStateVariance s' =
      P * adjacencyStateVariance s * P.transpose + adjacencyControlW p a := by
  dsimp only
  let p := samplingRate η (initialMaxDegree n G) G.length
  let s := refreshRun n G η t false S ω i
  let a := counterRunControl (n := n) G η t S i ω
  have he : refreshRun n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
    refreshStep_applyCounterControl n G η t S ω i s
  change adjacencyError (refreshRun n G η t false S ω (i + 1)) =
      adjacencyControlP a * adjacencyError s * (adjacencyControlP a).transpose +
        adjacencyControlZ p (ω i) a ∧
    adjacencyStateVariance (refreshRun n G η t false S ω (i + 1)) =
      adjacencyControlP a * adjacencyStateVariance s * (adjacencyControlP a).transpose +
        adjacencyControlW p a
  rw [he]
  clear he
  cases ha : a with
  | idle | stop =>
    simp [adjacencyControlP, adjacencyControlZ, adjacencyControlW, applyCounterControl,
      adjacencyError, adjacencyStateVariance]
  | sample e es =>
    have hm : e ∈ G := counterRunControl_sample_mem G η t S ω i e es ha
    simpa [adjacencyControlP, adjacencyControlZ, adjacencyControlW] using
      And.intro (adjacencyState_sample s e es p (ω i) (hctx.2.1 e hm))
        (adjacencyVariance_sample s e es p (ω i))
  | refresh u flag id =>
    let q := counterRepairInput s id
    have hApplied : applyCounterControl p (ω i) s (.refresh u flag id) =
        contract u flag false (ω i) q := by
      cases id <;> rfl
    have hAdjH : q.H = s.H := by cases id <;> rfl
    have hVar : adjacencyStateVariance q = adjacencyStateVariance s := by cases id <;> rfl
    have hL := removeIncident_counterDeletion_eq G η t hctx.1 S ω i u flag id ha
    have hp := counterControl_pending (initialMaxDegree n G) η t s
      (decodeDeleteResponse (S (counterStrategyInput s)))
    change (match (generalizing := false) a with
      | .sample e es => s.pending = e :: es
      | .refresh _ _ _ => s.pending = []
      | _ => True) at hp
    rw [ha] at hp
    have hperm := refreshRun_partition_perm (n := n) G η t S ω i
    change (s.transient ++ s.pending).Perm s.live at hperm
    have hap : adjacency n s.transient = adjacency n s.live := by
      rw [show s.pending = [] from hp, List.append_nil] at hperm
      exact adjacency_perm n hperm
    simp only [hApplied, adjacencyControlP, adjacencyControlZ, adjacencyControlW, add_zero]
    refine ⟨?_, (adjacencyContract_variance q u flag (ω i)).trans (by rw [hVar])⟩
    change adjacency n (removeIncident q.H u.val) - adjacency n (removeIncident q.live u.val) =
      resetProjection u * adjacencyError s * (resetProjection u).transpose
    change removeIncident q.live u.val = removeIncident s.live u.val at hL
    rw [hAdjH, hL, adjacency_resetProjection, adjacency_resetProjection, ← hap]
    unfold adjacencyError
    rw [Matrix.mul_sub, Matrix.sub_mul]
noncomputable def adjacencyMatrixInput {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (A : CounterControl n → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → (ℕ → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 0
  | i + 1 => fun ω => A (counterRunControl G η t S i ω)
noncomputable def adjacencyInnovation {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) :
    ℕ → (ℕ → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 0
  | i + 1 => fun ω =>
    adjacencyControlZ (samplingRate η (initialMaxDegree n G) G.length) (ω i)
      (counterRunControl G η t S i ω)
theorem adjacencyProcess_recursions {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let P := adjacencyMatrixInput (n := n) G η t S adjacencyControlP
    let W := adjacencyMatrixInput G η t S
      (adjacencyControlW (samplingRate η (initialMaxDegree n G) G.length))
    let Z := adjacencyInnovation (n := n) G η t S
    let s := refreshRun n G η t false S ω i
    matrixProcess P Z i ω = adjacencyError s ∧ matrixProcess P W i ω = adjacencyStateVariance s := by
  induction i with
  | zero =>
    simp [matrixProcess, refreshRun, adjacencyStateVariance, adjacencyError, adjacency_nil]
  | succ i ih =>
    dsimp only at ih ⊢
    simp only [matrixProcess, adjacencyMatrixInput, adjacencyInnovation, ih.1, ih.2]
    exact ⟨(adjacencyStep_recurrences G η t hctx S ω i).1.symm,
      (adjacencyStep_recurrences G η t hctx S ω i).2.symm⟩
end AdaptiveRefresh.Main
end
/- AdjacencyFreedmanReductionCheck -/
section
namespace AdaptiveRefresh.Main
open Filter MeasureTheory
def adjacencyEdgeOfControl {n : ℕ} : CounterControl n → Matrix (Fin n) (Fin n) ℝ
  | .sample e _ => adjacencyEdge n e
  | _ => 0
def adjacencyDiagonalOfControl {n : ℕ} (a : CounterControl n) (v : Fin n) : ℝ :=
  match a with
  | .sample e _ => if v.val = e.u ∨ v.val = e.v then 1 else 0
  | _ => 0
theorem adjacencyControlZ_as_smul {n : ℕ} (p x : ℝ) (a : CounterControl n) :
    adjacencyControlZ p x a = adjacencyCoin p x • adjacencyEdgeOfControl a := by
  cases a <;> simp [adjacencyControlZ, adjacencyEdgeOfControl]
theorem adjacencyControlW_as_diagonal {n : ℕ} (p : ℝ) (a : CounterControl n) :
    adjacencyControlW p a = Matrix.diagonal (fun v => p⁻¹ * adjacencyDiagonalOfControl a v) := by
  cases a <;> simp [adjacencyControlW, adjacencyDiagonalOfControl, adjacencyEdgeDiagonal,
    ← Matrix.diagonal_smul, Pi.smul_apply, smul_eq_mul]
theorem adjacencyControl_square {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (p : ℝ) (ω : ℕ → ℝ) (i : ℕ) :
    let a := counterRunControl (n := n) G η t S i ω
    adjacencyControlZ p (ω i) a * adjacencyControlZ p (ω i) a =
      Matrix.diagonal (fun v => adjacencyCoin p (ω i) ^ 2 * adjacencyDiagonalOfControl a v) := by
  dsimp only
  cases ha : counterRunControl (n := n) G η t S i ω with
  | idle | stop | refresh => simp [adjacencyControlZ, adjacencyDiagonalOfControl]
  | sample e es =>
    have he := hG.2 e (counterRunControl_sample_mem G η t S ω i e es ha)
    rw [adjacencyControlZ, smul_mul_assoc, mul_smul_comm,
      adjacencyEdge_square e he.1 he.2.1 he.2.2.1, smul_smul, ← pow_two]
    simp only [adjacencyDiagonalOfControl, adjacencyEdgeDiagonal, ← Matrix.diagonal_smul,
      Pi.smul_apply, smul_eq_mul]
    rfl
private theorem condExp_predictable_mul_const {i : ℕ} {f g : (ℕ → ℝ) → ℝ}
    (hf : Measurable[tapePast i] f) (hg : Measurable g)
    (hfNorm : ∀ ω, |f ω| ≤ 1) (B C : ℝ) (hB : 0 ≤ B) (hBnd : ∀ ω, |g ω| ≤ B)
    (hmean : continuousTapeLaw[g | tapePast i] =ᵐ[continuousTapeLaw] fun _ => C) :
    continuousTapeLaw[f * g | tapePast i] =ᵐ[continuousTapeLaw] fun ω => f ω * C := by
  have hfg : Measurable (f * g) := (hf.mono (tapePast.le i) le_rfl).mul hg
  have hgI : Integrable g continuousTapeLaw :=
    Integrable.of_bound hg.aestronglyMeasurable B
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hBnd ω)
  have hfgI : Integrable (f * g) continuousTapeLaw := by
    refine Integrable.of_bound hfg.aestronglyMeasurable B (Eventually.of_forall fun ω => ?_)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hfNorm ω) (hBnd ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hfgI hgI).trans ?_
  filter_upwards [hmean] with ω hω
  change f ω * continuousTapeLaw[g | tapePast i] ω = f ω * C
  rw [hω]
theorem adjacency_conditional_firstMoment {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    let Z ω := adjacencyControlZ p (ω i) (counterRunControl (n := n) G η t S i ω)
    ∀ᵐ ω ∂continuousTapeLaw, conditionalMatrix continuousTapeLaw (tapePast i) Z ω = 0 := by
  dsimp only
  have he (u v : Fin n) :
      continuousTapeLaw[fun ω => adjacencyControlZ p (ω i)
        (counterRunControl G η t S i ω) u v | tapePast i] =ᵐ[continuousTapeLaw] fun _ => 0 := by
    let f (ω : ℕ → ℝ) := adjacencyEdgeOfControl (counterRunControl G η t S i ω) u v
    let g (ω : ℕ → ℝ) := adjacencyCoin p (ω i)
    have hf : Measurable[tapePast i] f :=
      counterControl_observation_measurable G η t S hS i (fun _ a => adjacencyEdgeOfControl a u v)
        (fun _ _ _ => rfl)
    have hfg : (fun ω => adjacencyControlZ p (ω i) (counterRunControl G η t S i ω) u v) = f * g := by
      funext ω
      simp [adjacencyControlZ_as_smul, f, g, mul_comm]
    have hfn (ω : ℕ → ℝ) : |f ω| ≤ 1 := by
      unfold f
      cases counterRunControl (n := n) G η t S i ω <;> simp [adjacencyEdgeOfControl, adjacencyEdge]
      split <;> norm_num
    rw [hfg]
    have h := condExp_predictable_mul_const hf ((adjacencyCoin_measurable p).comp (measurable_pi_apply i))
      hfn p⁻¹ 0 (by positivity) (fun ω => adjacencyCoin_abs_bound p (ω i) hp hp1)
      (adjacencyCoin_moments i p hp hp1).1
    change continuousTapeLaw[f * g | tapePast i] =ᵐ[continuousTapeLaw]
      (fun ω => f ω * 0) at h
    simpa only [mul_zero] using h
  have h : ∀ᵐ ω ∂continuousTapeLaw, ∀ u v : Fin n,
      continuousTapeLaw[fun ξ => adjacencyControlZ p (ξ i)
        (counterRunControl G η t S i ξ) u v | tapePast i] ω = 0 :=
    ae_all_iff.mpr (fun u => ae_all_iff.mpr (he u))
  filter_upwards [h] with ω hω
  ext u v
  exact hω u v
theorem adjacency_conditional_secondMoment {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (hS : Measurable S)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    let Z ω := adjacencyControlZ p (ω i) (counterRunControl (n := n) G η t S i ω)
    ∀ᵐ ω ∂continuousTapeLaw,
      conditionalMatrix continuousTapeLaw (tapePast i) (fun ξ => Z ξ * Z ξ) ω =
        Matrix.diagonal (fun v =>
          (p⁻¹ - 1) * adjacencyDiagonalOfControl (counterRunControl G η t S i ω) v) := by
  dsimp only
  let q (ω : ℕ → ℝ) := counterRunControl (n := n) G η t S i ω
  let g (ω : ℕ → ℝ) := adjacencyCoin p (ω i) ^ 2
  have he (v : Fin n) :
      continuousTapeLaw[(fun ω => adjacencyDiagonalOfControl (q ω) v) * g | tapePast i]
        =ᵐ[continuousTapeLaw]
        fun ω => adjacencyDiagonalOfControl (q ω) v * (p⁻¹ - 1) := by
    apply condExp_predictable_mul_const _
      (((adjacencyCoin_measurable p).pow_const 2).comp (measurable_pi_apply i))
      _ (p⁻¹ ^ 2) _ (sq_nonneg _) _ (adjacencyCoin_moments i p hp hp1).2
    · exact counterControl_observation_measurable G η t S hS i
        (fun _ a => adjacencyDiagonalOfControl a v) (fun _ _ _ => rfl)
    · intro ω
      unfold q
      cases counterRunControl (n := n) G η t S i ω <;> simp [adjacencyDiagonalOfControl]
      split <;> norm_num
    · intro ω
      change |adjacencyCoin p (ω i) ^ 2| ≤ p⁻¹ ^ 2
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (adjacencyCoin_abs_bound p (ω i) hp hp1) 2
  have hv : ∀ᵐ ω ∂continuousTapeLaw, ∀ v : Fin n,
      continuousTapeLaw[(fun ξ => adjacencyDiagonalOfControl (q ξ) v) * g | tapePast i] ω =
        adjacencyDiagonalOfControl (q ω) v * (p⁻¹ - 1) :=
    ae_all_iff.mpr he
  have hsquare : (fun ω =>
      adjacencyControlZ p (ω i) (q ω) * adjacencyControlZ p (ω i) (q ω)) =
      (fun ω => Matrix.diagonal (fun v => g ω * adjacencyDiagonalOfControl (q ω) v)) := by
    funext ω
    exact adjacencyControl_square G η t S hG p ω i
  change ∀ᵐ ω ∂continuousTapeLaw,
    conditionalMatrix continuousTapeLaw (tapePast i)
      (fun ξ => adjacencyControlZ p (ξ i) (q ξ) * adjacencyControlZ p (ξ i) (q ξ)) ω =
      Matrix.diagonal (fun v => (p⁻¹ - 1) * adjacencyDiagonalOfControl (q ω) v)
  rw [hsquare]
  filter_upwards [hv] with ω hω
  ext u v
  by_cases huv : u = v
  · subst v
    have hmul : (fun ξ => g ξ * adjacencyDiagonalOfControl (q ξ) u) =
        (fun ξ => adjacencyDiagonalOfControl (q ξ) u) * g := by
      funext ξ
      exact mul_comm _ _
    simpa [conditionalMatrix, hmul, mul_comm (adjacencyDiagonalOfControl (q ω) u)] using hω u
  · simp [conditionalMatrix, Matrix.diagonal_apply_ne _ huv, condExp_const (tapePast.le i)]
theorem adjacency_conditional_variance_bound {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (hS : Measurable S)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    let Z ω := adjacencyControlZ p (ω i) (counterRunControl (n := n) G η t S i ω)
    ∀ᵐ ω ∂continuousTapeLaw,
      Loewner (conditionalMatrix continuousTapeLaw (tapePast i) (fun ξ => Z ξ * Z ξ) ω)
        (adjacencyControlW p (counterRunControl G η t S i ω)) := by
  dsimp only
  filter_upwards [adjacency_conditional_secondMoment G η t S hG hS p hp hp1 i] with ω hω
  rw [hω, adjacencyControlW_as_diagonal]
  intro x
  apply Finset.sum_le_sum
  intro u _
  simp [Matrix.diagonal_apply, mul_ite, ite_mul]
  have hpv : 0 ≤ adjacencyDiagonalOfControl (counterRunControl (n := n) G η t S i ω) u := by
    cases counterRunControl (n := n) G η t S i ω <;> simp [adjacencyDiagonalOfControl]
    split <;> norm_num
  calc
    _ = ((p⁻¹ - 1) * adjacencyDiagonalOfControl (counterRunControl G η t S i ω) u) * x u ^ 2 := by ring
    _ ≤ (p⁻¹ * adjacencyDiagonalOfControl (counterRunControl G η t S i ω) u) * x u ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpv) (sq_nonneg _)
    _ = _ := by ring
end AdaptiveRefresh.Main
end
/- AdjacencyFreedmanReductionCheck -/
section
namespace AdaptiveRefresh.Main
open Filter MeasureTheory
open Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
private theorem adjacencyProjection_contractive {n : ℕ} (a : CounterControl n) :
    Loewner (adjacencyControlP a * (adjacencyControlP a).transpose) 1 := by
  cases a with
  | idle | stop | sample => intro x; simp [adjacencyControlP]
  | refresh u f id =>
    have h := resetProjection_diagonal u (fun _ => 1)
    rw [Matrix.diagonal_one, mul_one] at h
    change Loewner (resetProjection u * (resetProjection u).transpose) 1
    rw [h, ← Matrix.diagonal_one]
    intro x
    apply Finset.sum_le_sum
    intro v _
    simp [Matrix.diagonal_apply, mul_ite, ite_mul]
    by_cases hv : v = u
    · simp [hv, mul_self_nonneg]
    · simp [hv]
private theorem adjacencyInnovation_norm {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (i : ℕ) (ω : ℕ → ℝ) :
    opNorm (adjacencyControlZ p (ω i) (counterRunControl (n := n) G η t S i ω)) ≤ p⁻¹ := by
  cases h : counterRunControl (n := n) G η t S i ω with
  | idle | stop | refresh =>
    change ‖(0 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ p⁻¹
    simp [inv_nonneg.mpr hp.le]
  | sample e es =>
    have he := hG.2 e (counterRunControl_sample_mem G η t S ω i e es h)
    change ‖adjacencyCoin p (ω i) • adjacencyEdge n e‖ ≤ p⁻¹
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |adjacencyCoin p (ω i)| * 1 :=
        mul_le_mul_of_nonneg_left (adjacencyEdge_opNorm_le_one e he.1 he.2.1 he.2.2.1)
          (abs_nonneg _)
      _ ≤ p⁻¹ := by simpa using adjacencyCoin_abs_bound p (ω i) hp hp1
private theorem adjacencyInnovation_measurable {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (p : ℝ) (i : ℕ) (u v : Fin n) :
    Measurable[tapePast (i + 1)] (fun ω =>
      adjacencyControlZ p (ω i) (counterRunControl G η t S i ω) u v) := by
  let f (ω : ℕ → ℝ) := adjacencyEdgeOfControl (counterRunControl G η t S i ω) u v
  have hPred : Measurable[tapePast i] f :=
    counterControl_observation_measurable G η t S hS i (fun _ a => adjacencyEdgeOfControl a u v)
      (fun _ _ _ => rfl)
  letI : MeasurableSpace (ℕ → ℝ) := tapePast (i + 1)
  have hf : Measurable f := hPred.mono (tapePast.mono (Nat.le_succ i)) le_rfl
  have hx : Measurable (fun ω : ℕ → ℝ => ω i) :=
    tapePast_measurable_coordinate (Nat.lt_succ_self i)
  have he : (fun ω => adjacencyControlZ p (ω i) (counterRunControl G η t S i ω) u v) =
      (adjacencyCoin p ∘ fun ω : ℕ → ℝ => ω i) * f := by
    funext ω
    simp [adjacencyControlZ_as_smul, f]
  rw [he]
  exact ((adjacencyCoin_measurable p).comp hx).mul hf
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
theorem counterControl_pending {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
    (cmd : Option ℕ) :
    match counterControl Δ η t s cmd with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True := by
  by_cases hst : s.stopped = true
  · simp [counterControl, hst]
  · cases hpend : s.pending with
    | cons e es => simp [counterControl, hst, hpend]
    | nil =>
      simp only [counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend]
      cases counterChoice Δ false s with
      | some u => trivial
      | none =>
        dsimp only
        cases degreeChoice η Δ s with
        | some u => trivial
        | none =>
          dsimp only
          by_cases ht : t ≤ s.deletions
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            cases cmd with
            | none => trivial
            | some d =>
              dsimp only
              cases s.live.find? (fun e => e.id = d) with
              | none => trivial
              | some e => by_cases hu : e.u < n <;> simp [hu]
private theorem filter_partition_perm {α : Type*} (p : α → Bool) (l : List α) :
    ((l.filter (fun e => !p e)) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    cases h : p e
    · simpa [h] using ih.cons e
    · simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        using (List.perm_middle : (l.filter (fun e => !p e) ++ e :: l.filter p).Perm
          (e :: (l.filter (fun e => !p e) ++ l.filter p))).trans (ih.cons e)
theorem incident_partition_perm (L : Graph) (u : ℕ) :
    (removeIncident L u ++ incident L u).Perm L := by
  have he : (fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)) =
      (fun e => !decide (e.u = u ∨ e.v = u)) := by
    funext e
    by_cases hu : e.u = u <;> by_cases hv : e.v = u <;> simp [hu, hv]
  unfold incident removeIncident
  rw [he]
  exact filter_partition_perm _ _
theorem refreshRun_partition_perm (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := budgetRefreshRun K m n G η t false S ω i
    (s.transient ++ s.pending).Perm s.live := by
  induction i with
  | zero => simp [budgetRefreshRun]
  | succ i ih =>
    dsimp only at ih ⊢
    let s := budgetRefreshRun K m n G η t false S ω i
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let a := counterRunControl K m (n := n) G η t S i ω
    have hc : budgetRefreshRun K m n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
      refreshStep_applyCounterControl K m n G η t S ω i s
    have hp := counterControl_pending (initialMaxDegree n G) η t s
      (decodeDeleteResponse (S (counterStrategyInput s)))
    change (match (generalizing := false) a with
      | .sample e es => s.pending = e :: es
      | .refresh _ _ _ => s.pending = []
      | _ => True) at hp
    rw [hc]
    cases ha : a with
    | idle | stop => exact ih
    | sample e es =>
      change (s.transient ++ s.pending).Perm s.live at ih
      rw [ha] at hp
      have he : s.pending = e :: es := hp
      rw [he] at ih
      simpa [applyCounterControl, List.append_assoc] using ih
    | refresh u flag id =>
      cases id <;> exact incident_partition_perm _ _
theorem adjacency_perm (n : ℕ) {G H : Graph} (h : G.Perm H) :
    adjacency n G = adjacency n H := by
  ext a b
  change (G.map _).sum = (H.map _).sum
  exact (h.map _).sum_eq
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
open BudgetAnalysis (refreshRun_partition_perm)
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
open BudgetAnalysis (refreshRun_partition_perm)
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
theorem removeIncident_counterDeletion_eq (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (u : Fin n)
    (b : Bool) (id : Option ℕ)
    (h : counterRunControl K m (n := n) G η t S i ω = .refresh u b id) :
    let s := budgetRefreshRun K m n G η t false S ω i
    removeIncident (counterRepairInput s id).live u.val = removeIncident s.live u.val := by
  dsimp only
  cases id with
  | none => rfl
  | some id =>
    let s := budgetRefreshRun K m n G η t false S ω i
    have hs := (refreshRun_live_deletion_bounds K m n G η t S ω i).1
    obtain ⟨e, he, hid, hu⟩ :=
      counterControl_deletedEndpoint (initialMaxDegree n G) η t s
        (decodeDeleteResponse (S (counterStrategyInput s))) u b id h
    change removeIncident (s.live.filter fun e => e.id ≠ id) u.val = removeIncident s.live u.val
    unfold removeIncident
    rw [List.filter_filter]
    apply List.filter_congr
    intro f hf
    by_cases hfid : f.id = id
    · have hfe : f = e :=
        List.inj_on_of_nodup_map hG.1 (hs.subset hf) (hs.subset he) (hfid.trans hid.symm)
      simp [hfid, hfe, hu]
    · simp [hfid]
theorem counterRunControl_sample_mem (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (ω : ℕ → ℝ) (i : ℕ) (e : Edge) (es : Graph)
    (h : counterRunControl K m (n := n) G η t S i ω = .sample e es) : e ∈ G := by
  let s := budgetRefreshRun K m n G η t false S ω i
  have hp := counterControl_pending (initialMaxDegree n G) η t s
    (decodeDeleteResponse (S (counterStrategyInput s)))
  change (match counterRunControl K m (n := n) G η t S i ω with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True) at hp
  rw [h] at hp
  have hmem : e ∈ s.transient ++ s.pending := by simp [hp]
  have hLive : e ∈ s.live := (refreshRun_partition_perm K m G η t S ω i).mem_iff.mp hmem
  exact (refreshRun_live_deletion_bounds K m n G η t S ω i).1.subset hLive
private theorem adjacencyState_sample {n : ℕ} (s : RefreshState n) (e : Edge) (es : Graph)
    (p x : ℝ) (hw : e.weight = 1) :
    adjacencyError (applyCounterControl p x s (.sample e es)) =
      adjacencyError s + adjacencyCoin p x • adjacencyEdge n e := by
  by_cases h : x < p
  · simp only [applyCounterControl, adjacencyError, if_pos h, adjacency_append,
      adjacency_single_edge, adjacencyCoin, hw]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [adjacencyEdge]
    ring
  · simp only [applyCounterControl, adjacencyError, if_neg h, adjacency_append,
      adjacency_single_edge, adjacencyCoin, hw]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
private theorem adjacencyVariance_sample {n : ℕ} (s : RefreshState n) (e : Edge) (es : Graph)
    (p x : ℝ) :
    adjacencyStateVariance (applyCounterControl p x s (.sample e es)) =
      adjacencyStateVariance s + p⁻¹ • adjacencyEdgeDiagonal n e := by
  simp only [adjacencyStateVariance, adjacencyEdgeDiagonal, applyCounterControl]
  rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext v
  by_cases h : v.val = e.u ∨ v.val = e.v <;> simp [h]
private theorem adjacencyContract_variance {n : ℕ} (s : RefreshState n) (u : Fin n)
    (flag : Bool) (x : ℝ) :
    adjacencyStateVariance (contract u flag false x s) =
      resetProjection u * adjacencyStateVariance s * (resetProjection u).transpose := by
  unfold adjacencyStateVariance
  rw [resetProjection_diagonal]
  congr 1
  funext v
  simp [contract, Function.update_apply]
theorem adjacencyStep_recurrences (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let s := budgetRefreshRun K m n G η t false S ω i
    let s' := budgetRefreshRun K m n G η t false S ω (i + 1)
    let a := counterRunControl K m (n := n) G η t S i ω
    let P := adjacencyControlP a
    adjacencyError s' = P * adjacencyError s * P.transpose + adjacencyControlZ p (ω i) a ∧
    adjacencyStateVariance s' =
      P * adjacencyStateVariance s * P.transpose + adjacencyControlW p a := by
  dsimp only
  let p := budgetSamplingRate K m η (initialMaxDegree n G)
  let s := budgetRefreshRun K m n G η t false S ω i
  let a := counterRunControl K m (n := n) G η t S i ω
  have he : budgetRefreshRun K m n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
    (show budgetRefreshStep K m n G η t false S ω i s = _ from refreshStep_applyCounterControl K m n G η t S ω i s)
  change adjacencyError (budgetRefreshRun K m n G η t false S ω (i + 1)) =
      adjacencyControlP a * adjacencyError s * (adjacencyControlP a).transpose +
        adjacencyControlZ p (ω i) a ∧
    adjacencyStateVariance (budgetRefreshRun K m n G η t false S ω (i + 1)) =
      adjacencyControlP a * adjacencyStateVariance s * (adjacencyControlP a).transpose +
        adjacencyControlW p a
  rw [he]
  clear he
  cases ha : a with
  | idle | stop =>
    simp [adjacencyControlP, adjacencyControlZ, adjacencyControlW, applyCounterControl,
      adjacencyError, adjacencyStateVariance]
  | sample e es =>
    have hm : e ∈ G := counterRunControl_sample_mem K m G η t S ω i e es ha
    simpa [adjacencyControlP, adjacencyControlZ, adjacencyControlW] using
      And.intro (adjacencyState_sample s e es p (ω i) (hw e hm))
        (adjacencyVariance_sample s e es p (ω i))
  | refresh u flag id =>
    let q := counterRepairInput s id
    have hApplied : applyCounterControl p (ω i) s (.refresh u flag id) =
        contract u flag false (ω i) q := by
      cases id <;> rfl
    have hAdjH : q.H = s.H := by cases id <;> rfl
    have hVar : adjacencyStateVariance q = adjacencyStateVariance s := by cases id <;> rfl
    have hL := removeIncident_counterDeletion_eq K m G η t hg S ω i u flag id ha
    have hp := counterControl_pending (initialMaxDegree n G) η t s
      (decodeDeleteResponse (S (counterStrategyInput s)))
    change (match (generalizing := false) a with
      | .sample e es => s.pending = e :: es
      | .refresh _ _ _ => s.pending = []
      | _ => True) at hp
    rw [ha] at hp
    have hperm := refreshRun_partition_perm K m (n := n) G η t S ω i
    change (s.transient ++ s.pending).Perm s.live at hperm
    have hap : adjacency n s.transient = adjacency n s.live := by
      rw [show s.pending = [] from hp, List.append_nil] at hperm
      exact adjacency_perm n hperm
    simp only [hApplied, adjacencyControlP, adjacencyControlZ, adjacencyControlW, add_zero]
    refine ⟨?_, (adjacencyContract_variance q u flag (ω i)).trans (by rw [hVar])⟩
    change adjacency n (removeIncident q.H u.val) - adjacency n (removeIncident q.live u.val) =
      resetProjection u * adjacencyError s * (resetProjection u).transpose
    change removeIncident q.live u.val = removeIncident s.live u.val at hL
    rw [hAdjH, hL, adjacency_resetProjection, adjacency_resetProjection, ← hap]
    unfold adjacencyError
    rw [Matrix.mul_sub, Matrix.sub_mul]
noncomputable def adjacencyMatrixInput (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (A : CounterControl n → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → (ℕ → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 0
  | i + 1 => fun ω => A (counterRunControl K m G η t S i ω)
noncomputable def adjacencyInnovation (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) :
    ℕ → (ℕ → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 0
  | i + 1 => fun ω =>
    adjacencyControlZ (budgetSamplingRate K m η (initialMaxDegree n G)) (ω i)
      (counterRunControl K m G η t S i ω)
theorem adjacencyProcess_recursions (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let P := adjacencyMatrixInput K m (n := n) G η t S adjacencyControlP
    let W := adjacencyMatrixInput K m G η t S
      (adjacencyControlW (budgetSamplingRate K m η (initialMaxDegree n G)))
    let Z := adjacencyInnovation K m (n := n) G η t S
    let s := budgetRefreshRun K m n G η t false S ω i
    matrixProcess P Z i ω = adjacencyError s ∧ matrixProcess P W i ω = adjacencyStateVariance s := by
  induction i with
  | zero =>
    simp [matrixProcess, budgetRefreshRun, adjacencyStateVariance, adjacencyError, adjacency_nil]
  | succ i ih =>
    dsimp only at ih ⊢
    simp only [matrixProcess, adjacencyMatrixInput, adjacencyInnovation, ih.1, ih.2]
    exact ⟨(adjacencyStep_recurrences K m G η t hg hw S ω i).1.symm,
      (adjacencyStep_recurrences K m G η t hg hw S ω i).2.symm⟩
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
/- BudgetAdjacencyFreedman -/
section
namespace BudgetAdjacency
open Filter MeasureTheory AdaptiveRefresh.Main
open scoped Matrix.Norms.L2Operator
theorem adjacencyControl_square (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (p : ℝ) (ω : ℕ → ℝ) (i : ℕ) :
    let a := counterRunControl K m (n := n) G η t S i ω
    adjacencyControlZ p (ω i) a * adjacencyControlZ p (ω i) a =
      Matrix.diagonal (fun v => adjacencyCoin p (ω i) ^ 2 * adjacencyDiagonalOfControl a v) := by
  dsimp only
  cases ha : counterRunControl K m (n := n) G η t S i ω with
  | idle | stop | refresh => simp [adjacencyControlZ, adjacencyDiagonalOfControl]
  | sample e es =>
    have he := hG.2 e (counterRunControl_sample_mem K m G η t S ω i e es ha)
    rw [adjacencyControlZ, smul_mul_assoc, mul_smul_comm,
      adjacencyEdge_square e he.1 he.2.1 he.2.2.1, smul_smul, ← pow_two]
    simp only [adjacencyDiagonalOfControl, adjacencyEdgeDiagonal, ← Matrix.diagonal_smul,
      Pi.smul_apply, smul_eq_mul]
    rfl
private theorem condExp_predictable_mul_const {i : ℕ} {f g : (ℕ → ℝ) → ℝ}
    (hf : Measurable[tapePast i] f) (hg : Measurable g)
    (hfNorm : ∀ ω, |f ω| ≤ 1) (B C : ℝ) (hB : 0 ≤ B) (hBnd : ∀ ω, |g ω| ≤ B)
    (hmean : continuousTapeLaw[g | tapePast i] =ᵐ[continuousTapeLaw] fun _ => C) :
    continuousTapeLaw[f * g | tapePast i] =ᵐ[continuousTapeLaw] fun ω => f ω * C := by
  have hfg : Measurable (f * g) := (hf.mono (tapePast.le i) le_rfl).mul hg
  have hgI : Integrable g continuousTapeLaw :=
    Integrable.of_bound hg.aestronglyMeasurable B
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hBnd ω)
  have hfgI : Integrable (f * g) continuousTapeLaw := by
    refine Integrable.of_bound hfg.aestronglyMeasurable B (Eventually.of_forall fun ω => ?_)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hfNorm ω) (hBnd ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hfgI hgI).trans ?_
  filter_upwards [hmean] with ω hω
  change f ω * continuousTapeLaw[g | tapePast i] ω = f ω * C
  rw [hω]
theorem adjacency_conditional_firstMoment (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    let Z ω := adjacencyControlZ p (ω i) (counterRunControl K m (n := n) G η t S i ω)
    ∀ᵐ ω ∂continuousTapeLaw, conditionalMatrix continuousTapeLaw (tapePast i) Z ω = 0 := by
  dsimp only
  have he (u v : Fin n) :
      continuousTapeLaw[fun ω => adjacencyControlZ p (ω i)
        (counterRunControl K m G η t S i ω) u v | tapePast i] =ᵐ[continuousTapeLaw] fun _ => 0 := by
    let f (ω : ℕ → ℝ) := adjacencyEdgeOfControl (counterRunControl K m G η t S i ω) u v
    let g (ω : ℕ → ℝ) := adjacencyCoin p (ω i)
    have hf : Measurable[tapePast i] f :=
      counterControl_observation_measurable K m G η t S hS i (fun _ a => adjacencyEdgeOfControl a u v)
        (fun _ _ _ => rfl)
    have hfg : (fun ω => adjacencyControlZ p (ω i) (counterRunControl K m G η t S i ω) u v) = f * g := by
      funext ω
      simp [adjacencyControlZ_as_smul, f, g, mul_comm]
    have hfn (ω : ℕ → ℝ) : |f ω| ≤ 1 := by
      unfold f
      cases counterRunControl K m (n := n) G η t S i ω <;> simp [adjacencyEdgeOfControl, adjacencyEdge]
      split <;> norm_num
    rw [hfg]
    have h := condExp_predictable_mul_const hf ((adjacencyCoin_measurable p).comp (measurable_pi_apply i))
      hfn p⁻¹ 0 (by positivity) (fun ω => adjacencyCoin_abs_bound p (ω i) hp hp1)
      (adjacencyCoin_moments i p hp hp1).1
    change continuousTapeLaw[f * g | tapePast i] =ᵐ[continuousTapeLaw]
      (fun ω => f ω * 0) at h
    simpa only [mul_zero] using h
  have h : ∀ᵐ ω ∂continuousTapeLaw, ∀ u v : Fin n,
      continuousTapeLaw[fun ξ => adjacencyControlZ p (ξ i)
        (counterRunControl K m G η t S i ξ) u v | tapePast i] ω = 0 :=
    ae_all_iff.mpr (fun u => ae_all_iff.mpr (he u))
  filter_upwards [h] with ω hω
  ext u v
  exact hω u v
theorem adjacency_conditional_secondMoment (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (hS : Measurable S)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    let Z ω := adjacencyControlZ p (ω i) (counterRunControl K m (n := n) G η t S i ω)
    ∀ᵐ ω ∂continuousTapeLaw,
      conditionalMatrix continuousTapeLaw (tapePast i) (fun ξ => Z ξ * Z ξ) ω =
        Matrix.diagonal (fun v =>
          (p⁻¹ - 1) * adjacencyDiagonalOfControl (counterRunControl K m G η t S i ω) v) := by
  dsimp only
  let q (ω : ℕ → ℝ) := counterRunControl K m (n := n) G η t S i ω
  let g (ω : ℕ → ℝ) := adjacencyCoin p (ω i) ^ 2
  have he (v : Fin n) :
      continuousTapeLaw[(fun ω => adjacencyDiagonalOfControl (q ω) v) * g | tapePast i]
        =ᵐ[continuousTapeLaw]
        fun ω => adjacencyDiagonalOfControl (q ω) v * (p⁻¹ - 1) := by
    apply condExp_predictable_mul_const _
      (((adjacencyCoin_measurable p).pow_const 2).comp (measurable_pi_apply i))
      _ (p⁻¹ ^ 2) _ (sq_nonneg _) _ (adjacencyCoin_moments i p hp hp1).2
    · exact counterControl_observation_measurable K m G η t S hS i
        (fun _ a => adjacencyDiagonalOfControl a v) (fun _ _ _ => rfl)
    · intro ω
      unfold q
      cases counterRunControl K m (n := n) G η t S i ω <;> simp [adjacencyDiagonalOfControl]
      split <;> norm_num
    · intro ω
      change |adjacencyCoin p (ω i) ^ 2| ≤ p⁻¹ ^ 2
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (adjacencyCoin_abs_bound p (ω i) hp hp1) 2
  have hv : ∀ᵐ ω ∂continuousTapeLaw, ∀ v : Fin n,
      continuousTapeLaw[(fun ξ => adjacencyDiagonalOfControl (q ξ) v) * g | tapePast i] ω =
        adjacencyDiagonalOfControl (q ω) v * (p⁻¹ - 1) :=
    ae_all_iff.mpr he
  have hsquare : (fun ω =>
      adjacencyControlZ p (ω i) (q ω) * adjacencyControlZ p (ω i) (q ω)) =
      (fun ω => Matrix.diagonal (fun v => g ω * adjacencyDiagonalOfControl (q ω) v)) := by
    funext ω
    exact adjacencyControl_square K m G η t S hG p ω i
  change ∀ᵐ ω ∂continuousTapeLaw,
    conditionalMatrix continuousTapeLaw (tapePast i)
      (fun ξ => adjacencyControlZ p (ξ i) (q ξ) * adjacencyControlZ p (ξ i) (q ξ)) ω =
      Matrix.diagonal (fun v => (p⁻¹ - 1) * adjacencyDiagonalOfControl (q ω) v)
  rw [hsquare]
  filter_upwards [hv] with ω hω
  ext u v
  by_cases huv : u = v
  · subst v
    have hmul : (fun ξ => g ξ * adjacencyDiagonalOfControl (q ξ) u) =
        (fun ξ => adjacencyDiagonalOfControl (q ξ) u) * g := by
      funext ξ
      exact mul_comm _ _
    simpa [conditionalMatrix, hmul, mul_comm (adjacencyDiagonalOfControl (q ω) u)] using hω u
  · simp [conditionalMatrix, Matrix.diagonal_apply_ne _ huv, condExp_const (tapePast.le i)]
theorem adjacency_conditional_variance_bound (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (hS : Measurable S)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    let Z ω := adjacencyControlZ p (ω i) (counterRunControl K m (n := n) G η t S i ω)
    ∀ᵐ ω ∂continuousTapeLaw,
      Loewner (conditionalMatrix continuousTapeLaw (tapePast i) (fun ξ => Z ξ * Z ξ) ω)
        (adjacencyControlW p (counterRunControl K m G η t S i ω)) := by
  dsimp only
  filter_upwards [adjacency_conditional_secondMoment K m G η t S hG hS p hp hp1 i] with ω hω
  rw [hω, adjacencyControlW_as_diagonal]
  intro x
  apply Finset.sum_le_sum
  intro u _
  simp [Matrix.diagonal_apply, mul_ite, ite_mul]
  have hpv : 0 ≤ adjacencyDiagonalOfControl (counterRunControl K m (n := n) G η t S i ω) u := by
    cases counterRunControl K m (n := n) G η t S i ω <;> simp [adjacencyDiagonalOfControl]
    split <;> norm_num
  calc
    _ = ((p⁻¹ - 1) * adjacencyDiagonalOfControl (counterRunControl K m G η t S i ω) u) * x u ^ 2 := by ring
    _ ≤ (p⁻¹ * adjacencyDiagonalOfControl (counterRunControl K m G η t S i ω) u) * x u ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpv) (sq_nonneg _)
    _ = _ := by ring
private theorem adjacencyProjection_contractive {n : ℕ} (a : CounterControl n) :
    Loewner (adjacencyControlP a * (adjacencyControlP a).transpose) 1 := by
  cases a with
  | idle | stop | sample => intro x; simp [adjacencyControlP]
  | refresh u f id =>
    have h := resetProjection_diagonal u (fun _ => 1)
    rw [Matrix.diagonal_one, mul_one] at h
    change Loewner (resetProjection u * (resetProjection u).transpose) 1
    rw [h, ← Matrix.diagonal_one]
    intro x
    apply Finset.sum_le_sum
    intro v _
    simp [Matrix.diagonal_apply, mul_ite, ite_mul]
    by_cases hv : v = u
    · simp [hv, mul_self_nonneg]
    · simp [hv]
private theorem adjacencyInnovation_norm (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (i : ℕ) (ω : ℕ → ℝ) :
    opNorm (adjacencyControlZ p (ω i) (counterRunControl K m (n := n) G η t S i ω)) ≤ p⁻¹ := by
  cases h : counterRunControl K m (n := n) G η t S i ω with
  | idle | stop | refresh =>
    change ‖(0 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ p⁻¹
    simp [inv_nonneg.mpr hp.le]
  | sample e es =>
    have he := hG.2 e (counterRunControl_sample_mem K m G η t S ω i e es h)
    change ‖adjacencyCoin p (ω i) • adjacencyEdge n e‖ ≤ p⁻¹
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |adjacencyCoin p (ω i)| * 1 :=
        mul_le_mul_of_nonneg_left (adjacencyEdge_opNorm_le_one e he.1 he.2.1 he.2.2.1)
          (abs_nonneg _)
      _ ≤ p⁻¹ := by simpa using adjacencyCoin_abs_bound p (ω i) hp hp1
private theorem adjacencyInnovation_measurable (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (p : ℝ) (i : ℕ) (u v : Fin n) :
    Measurable[tapePast (i + 1)] (fun ω =>
      adjacencyControlZ p (ω i) (counterRunControl K m G η t S i ω) u v) := by
  let f (ω : ℕ → ℝ) := adjacencyEdgeOfControl (counterRunControl K m G η t S i ω) u v
  have hPred : Measurable[tapePast i] f :=
    counterControl_observation_measurable K m G η t S hS i (fun _ a => adjacencyEdgeOfControl a u v)
      (fun _ _ _ => rfl)
  letI : MeasurableSpace (ℕ → ℝ) := tapePast (i + 1)
  have hf : Measurable f := hPred.mono (tapePast.mono (Nat.le_succ i)) le_rfl
  have hx : Measurable (fun ω : ℕ → ℝ => ω i) :=
    tapePast_measurable_coordinate (Nat.lt_succ_self i)
  have he : (fun ω => adjacencyControlZ p (ω i) (counterRunControl K m G η t S i ω) u v) =
      (adjacencyCoin p ∘ fun ω : ℕ → ℝ => ω i) * f := by
    funext ω
    simp [adjacencyControlZ_as_smul, f]
  rw [he]
  exact ((adjacencyCoin_measurable p).comp hx).mul hf
theorem variance_conditioned_tail (K m n : ℕ) (G : Graph) (η : ℝ) (t N : ℕ)
    (S : Strategy) (hS : Measurable S) (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    {k : ℕ} (f : Fin k ↪ Fin n) (hk : 0 < k)
    (hf : ∀ e ∈ G, ∀ u : Fin n, (u.val = e.u ∨ u.val = e.v) → u ∈ Set.range f)
    (V τ : ℝ) (hvariance : 0 ≤ V) (hτ : 0 ≤ τ)
    (hp : 0 < budgetSamplingRate K m η (initialMaxDegree n G))
    (hp1 : budgetSamplingRate K m η (initialMaxDegree n G) ≤ 1) :
    continuousTapeLaw {ω | ∃ i ≤ N,
      τ ≤ opNorm (adjacencyError (budgetRefreshRun K m n G η t false S ω i)) ∧
      opNorm (adjacencyStateVariance (budgetRefreshRun K m n G η t false S ω i)) ≤ V} ≤
      ENNReal.ofReal (2 * (k : ℝ) * ((N : ℝ) + 1) *
        freedmanFactor (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹ V τ) := by
  let p := budgetSamplingRate K m η (initialMaxDegree n G)
  let P := adjacencyMatrixInput K m (n := n) G η t S adjacencyControlP
  let W := adjacencyMatrixInput K m (n := n) G η t S (adjacencyControlW p)
  let Z := adjacencyInnovation K m (n := n) G η t S
  let D (i : ℕ) (ω : ℕ → ℝ) (v : Fin n) := P i ω v v

  have hD (i : ℕ) (ω : ℕ → ℝ) : Matrix.diagonal (D i ω) = P i ω := by
    cases i with
    | zero => simp [D,P,adjacencyMatrixInput]
    | succ i =>
      cases h : counterRunControl K m (n := n) G η t S i ω with
      | idle | stop | sample => simp [D,P,adjacencyMatrixInput,adjacencyControlP,h]
      | refresh u b id => simp [D,P,adjacencyMatrixInput,adjacencyControlP,h,resetProjection]
  have hprob :
      continuousTapeLaw {ω | ∃ i ≤ N, τ ≤ opNorm (matrixProcess P Z i ω) ∧
        opNorm (matrixProcess P W i ω) ≤ V} ≤
        ENNReal.ofReal (2 * (k : ℝ) * ((N : ℝ) + 1) * freedmanFactor p⁻¹ V τ) := by
    have he : (fun i ω => Matrix.diagonal (D i ω)) = P := funext fun i => funext (hD i)
    rw [← he]
    apply BudgetMatrix.contractive_freedman_supported continuousTapeLaw f hk N tapePast D W Z p⁻¹ V τ
      (by positivity) hvariance hτ
    · intro j hj _ u
      cases j with
      | zero => omega
      | succ i =>
        exact counterControl_observation_measurable K m G η t S hS i
          (fun _ a => adjacencyControlP a u u) (fun _ _ _ => rfl)
    · intro j hj _ u v
      cases j with
      | zero => omega
      | succ i =>
        exact counterControl_observation_measurable K m G η t S hS i
          (fun _ a => adjacencyControlW p a u v) (fun _ _ _ => rfl)
    · intro j hj _ u v
      cases j with
      | zero => omega
      | succ i => exact adjacencyInnovation_measurable K m G η t S hS p i u v
    · intro j hj _
      cases j with
      | zero => omega
      | succ i =>
        exact Eventually.of_forall fun ω => by
          change (adjacencyControlW p (counterRunControl K m (n := n) G η t S i ω)).IsSymm
          rw [adjacencyControlW_as_diagonal]
          exact Matrix.isSymm_diagonal _
    · intro j hj _
      cases j with
      | zero => omega
      | succ i =>
        exact Eventually.of_forall fun ω => by
          change (adjacencyControlZ p (ω i) (counterRunControl K m (n := n) G η t S i ω)).IsSymm
          cases counterRunControl K m (n := n) G η t S i ω with
          | idle | stop | refresh => simp [adjacencyControlZ, Matrix.IsSymm]
          | sample e es =>
            simp only [adjacencyControlZ, Matrix.IsSymm, Matrix.transpose_smul]
            exact congrArg (fun A => adjacencyCoin p (ω i) • A) (adjacencyEdge_symm n e)
    · intro j hj _
      cases j with
      | zero => omega
      | succ i =>
        exact Eventually.of_forall fun ω => by
          rw [hD]
          exact adjacencyProjection_contractive (counterRunControl K m (n := n) G η t S i ω)
    · intro j hj _
      cases j with
      | zero => omega
      | succ i => exact adjacency_conditional_firstMoment K m G η t S hS p hp hp1 i
    · intro j hj _
      cases j with
      | zero => omega
      | succ i => exact adjacency_conditional_variance_bound K m G η t S hg hS p hp hp1 i
    · intro j hj _
      cases j with
      | zero => omega
      | succ i => exact Eventually.of_forall (adjacencyInnovation_norm K m (n := n) G η t S hg p hp hp1 i)
    · intro j ω u v huv
      cases j with
      | zero => rfl
      | succ i =>
        cases h : counterRunControl K m (n := n) G η t S i ω with
        | idle | stop | refresh => simp [Z,adjacencyInnovation,h,adjacencyControlZ]
        | sample e es =>
          have hem := counterRunControl_sample_mem K m G η t S ω i e es h
          have heq : ¬ ((u.val = e.u ∧ v.val = e.v) ∨ (u.val = e.v ∧ v.val = e.u)) := by
            rintro (⟨hu,hv⟩ | ⟨hu,hv⟩)
            · exact huv.elim (fun h => h (hf e hem u (Or.inl hu))) (fun h => h (hf e hem v (Or.inr hv)))
            · exact huv.elim (fun h => h (hf e hem u (Or.inr hu))) (fun h => h (hf e hem v (Or.inl hv)))
          have hxy : ¬ ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) := by simpa [eq_comm] using heq
          simp [Z,adjacencyInnovation,h,adjacencyControlZ,adjacencyEdge,hxy]
  refine (measure_mono ?_).trans hprob
  intro ω hω
  obtain ⟨i, hi, he, hv⟩ := hω
  have hr := adjacencyProcess_recursions K m G η t hg hw S ω i
  exact ⟨i, hi, hr.1 ▸ he, hr.2 ▸ hv⟩
end BudgetAdjacency
end
/- BudgetDegreeConcentration -/
section
namespace BudgetAnalysis
open MeasureTheory ProbabilityTheory
open AdaptiveRefresh.Main
local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
end BudgetAnalysis
end
/- BudgetDegreeConcentration -/
section
namespace BudgetAnalysis
open MeasureTheory ProbabilityTheory
open AdaptiveRefresh.Main
open scoped BigOperators
open MeasureTheory
open AdaptiveRefresh.Main
open MeasureTheory AdaptiveRefresh.Main
theorem capacity_log_le (M : ℕ) (hM : 2 ≤ M) :
    Real.log (M : ℝ) ≤ 1 + (M.log2 : ℝ) := by
  have hp : M < 2 ^ (M.log2 + 1) := Nat.lt_log2_self
  have hreal : (M : ℝ) ≤ (2 : ℝ) ^ (M.log2 + 1) := by exact_mod_cast hp.le
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hreal
  rw [Real.log_pow] at hl
  push_cast at hl
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hx := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (M.log2 : ℝ) + 1 by positivity)
  linarith
end BudgetAnalysis
end
/- BudgetAdjacencyConstants -/
section
namespace BudgetAdjacency
open AdaptiveRefresh.Main
theorem amplified_constants (m g k K : ℕ) (η Δ B c : ℝ)
    (hg : g ≤ m) (hk : k ≤ 2*m) (hη : 0 < η) (hu : η < 1/2)
    (hΔ : 0 < Δ) (hB : 0 ≤ B) (hc : 0 < c)
    (hK : (c+13)*(2*B+1) ≤ (K : ℝ))
    (hs : budgetSamplingRate K m η Δ < 1) :
    let M : ℝ := ((max 2 m : ℕ) : ℝ)
    let p := budgetSamplingRate K m η Δ
    2 * k * ((8*(g+1)^2 : ℕ) + 1 : ℝ) *
      freedmanFactor p⁻¹ (p⁻¹ * Δ * B * Real.log M) (η*Δ/2) ≤ budgetFailureHalf m c / 4 := by
  dsimp only
  let M : ℝ := ((max 2 m : ℕ) : ℝ)
  let b := 1 + (((max 2 m).log2 : ℕ) : ℝ)
  let p := budgetSamplingRate K m η Δ
  let τ := η*Δ/2
  let V := p⁻¹*Δ*B*Real.log M
  let den := 2*V+(2/3 : ℝ)*p⁻¹*τ
  have hM2 : 2 ≤ M := by dsimp [M]; exact_mod_cast (le_max_left 2 m)
  have hM : 0 < M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hlb : Real.log M ≤ b := BudgetAnalysis.capacity_log_le _ (le_max_left 2 m)
  have hb : 1 ≤ b := by exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hKpos : 0 < (K : ℝ) := lt_of_lt_of_le (by positivity) hK
  have hp : 0 < p := lt_min (by norm_num) (by positivity)
  have hden : 0 < den := by dsimp [den,V,τ]; positivity
  have hr : η^2*p*Δ = 10000*(K:ℝ)*b^2 := by
    have hr' : 10^4 * (K:ℝ) * Δ⁻¹ * η⁻¹^2 * b^2 < 1 := by
      exact (min_lt_iff.mp hs).resolve_left (lt_irrefl _)
    dsimp [p,budgetSamplingRate]
    rw [min_eq_right hr'.le]
    field_simp [hη.ne',hΔ.ne'] <;> ring
  have hd : den ≤ p⁻¹*Δ*((2*B+1)*b) := by
    have hh : (2/3 : ℝ)*(η/2) ≤ b := by linarith
    have hbr : 2*B*Real.log M + (2/3)*(η/2) ≤ (2*B+1)*b := by
      linarith [mul_le_mul_of_nonneg_left hlb (show 0 ≤ 2*B by positivity)]
    have he := mul_le_mul_of_nonneg_left hbr (show 0 ≤ p⁻¹*Δ by positivity)
    dsimp [den,V,τ]
    convert he using 1 <;> first | rfl | ring
  have hExp : (c+13)*Real.log M ≤ τ^2/den := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ ((c+13)*b) * (p⁻¹*Δ*((2*B+1)*b)) := by gcongr
      _ = p⁻¹*Δ*(((c+13)*(2*B+1))*b^2) := by ring
      _ ≤ p⁻¹*Δ*((K:ℝ)*b^2) := by gcongr
      _ = τ^2/2500 := by
        have hh : (K:ℝ)*b^2 = (η^2*p*Δ)/10000 := by linarith [hr]
        rw [hh]
        dsimp [τ]
        field_simp [hp.ne'] <;> ring
      _ ≤ τ^2 := by nlinarith [sq_nonneg τ]
  have hG : (g : ℝ) ≤ M := by dsimp [M]; exact_mod_cast hg.trans (le_max_right 2 m)
  have hdim : (k : ℝ) ≤ 2*M := by
    change (k:ℝ) ≤ 2 * ((max 2 m : ℕ) : ℝ)
    exact_mod_cast hk.trans (Nat.mul_le_mul_left 2 (le_max_right 2 m))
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
  have htail : freedmanFactor p⁻¹ V τ ≤ Real.exp (-(c+13)*Real.log M) := by
    unfold freedmanFactor
    rw [if_neg hden.ne', neg_div]
    exact Real.exp_le_exp.mpr (by linarith)
  change 2 * k * ((8*(g+1)^2 : ℕ) + 1 : ℝ) * freedmanFactor p⁻¹ V τ ≤ _
  calc
    _ ≤ M^10 * Real.exp (-(c+13)*Real.log M) := by
      apply mul_le_mul hsize htail _ (by positivity)
      unfold freedmanFactor
      split <;> positivity
    _ = Real.rpow M (-c) * M⁻¹^3 := by
      rw [show M^10 = Real.exp (10 * Real.log M) by
        simpa [Real.exp_log hM] using (Real.exp_nat_mul (Real.log M) 10).symm,
        ← Real.exp_add, show Real.rpow M (-c) = Real.exp (Real.log M * -c) from Real.rpow_def_of_pos hM (-c), inv_pow,
        show M^3 = Real.exp (3 * Real.log M) by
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
private lemma incident_incident_eq_multiplicity {n : ℕ} (L : Graph) {u v : Fin n} (huv : v ≠ u) :
    (incident (incident L u.val) v.val).length = multiplicity L u.val v.val := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h.symm)
  unfold incident AdaptiveRefresh.Main.multiplicity
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  by_cases h1 : e.u = u.val <;> by_cases h2 : e.v = u.val <;>
    by_cases h3 : e.u = v.val <;> by_cases h4 : e.v = v.val <;>
    simp_all
private lemma contract_variance_invariant {n : ℕ} (G : Graph) (Δ p : ℝ) (hp : 0 ≤ p⁻¹)
    (hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ Δ)
    (u : Fin n) (isCounter exact : Bool) (x : ℝ) (s : RefreshState n)
    (hs_live : s.live.Sublist G)
    (hs_pend : s.pending = [])
    (hs_var : ∀ v : Fin n, s.variance v + p⁻¹ * ((incident s.pending v.val).length : ℝ) ≤
      p⁻¹ * (s.trueCounter v + Δ)) :
    let s' := contract u isCounter exact x s
    s'.live.Sublist G ∧
      ∀ v : Fin n, s'.variance v + p⁻¹ * ((incident s'.pending v.val).length : ℝ) ≤
        p⁻¹ * (s'.trueCounter v + Δ) := by
  dsimp only [contract]
  refine ⟨hs_live, ?_⟩
  intro v
  by_cases hv : v = u
  · subst hv
    simp only [Function.update_self, ↓reduceIte, zero_add]
    have hsub1 : (incident (incident s.live v.val) v.val).Sublist (incident s.live v.val) :=
      List.filter_sublist
    have hsub2 : (incident s.live v.val).Sublist (incident G v.val) :=
      hs_live.filter _
    have hlen : ((incident (incident s.live v.val) v.val).length : ℝ) ≤ Δ :=
      le_trans (Nat.cast_le.mpr (hsub1.trans hsub2).length_le) (hinc v)
    exact mul_le_mul_of_nonneg_left hlen hp
  · have ihv := hs_var v
    rw [hs_pend] at ihv
    simp only [incident, List.filter_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero] at ihv
    simp only [Function.update_of_ne hv, hv, ↓reduceIte]
    rw [incident_incident_eq_multiplicity s.live hv]
    calc
      s.variance v + p⁻¹ * (multiplicity s.live u.val v.val : ℝ)
        ≤ p⁻¹ * (s.trueCounter v + Δ) + p⁻¹ * (multiplicity s.live u.val v.val : ℝ) :=
          add_le_add ihv le_rfl
      _ = p⁻¹ * (s.trueCounter v + (multiplicity s.live u.val v.val : ℝ) + Δ) := by ring
private lemma refreshRun_variance_invariant (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hp0 : 0 ≤ budgetSamplingRate K m η (initialMaxDegree n G)) (S : Strategy) (exact : Bool) (ω : ℕ → ℝ) (i : ℕ) :
    let s := budgetRefreshRun K m n G η t exact S ω i
    let Δ := initialMaxDegree n G
    let p := budgetSamplingRate K m η Δ
    s.live.Sublist G ∧
      ∀ v : Fin n, s.variance v + p⁻¹ * ((incident s.pending v.val).length : ℝ) ≤
        p⁻¹ * (s.trueCounter v + Δ) := by
  have hp : 0 ≤ (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹ :=
    inv_nonneg.mpr hp0
  have hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G :=
    incident_length_le_initialMaxDegree n G hG hw
  induction i with
  | zero =>
    refine ⟨List.Sublist.refl G, ?_⟩
    intro v
    simp only [budgetRefreshRun, zero_add]
    exact mul_le_mul_of_nonneg_left (hinc v) hp
  | succ i ih =>
    rcases ih with ⟨ih_live, ih_var⟩
    dsimp only [budgetRefreshRun]
    set s := budgetRefreshRun K m n G η t exact S ω i
    dsimp only [budgetRefreshStep]
    by_cases hstop : s.stopped = true
    · simp only [hstop, ↓reduceIte]
      exact ⟨ih_live, ih_var⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        refine ⟨ih_live, ?_⟩
        intro v
        have ihv := ih_var v
        rw [hpend] at ihv
        dsimp only
        simp only [incident, List.filter_cons] at ihv ⊢
        have hve' : (v.val = e.u ∨ v.val = e.v) ↔ (e.u = v.val ∨ e.v = v.val) := by
          simp only [eq_comm]
        by_cases hve : e.u = v.val ∨ e.v = v.val
        · simp only [hve, hve', decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one] at ihv ⊢
          linarith
        · simp only [hve, hve', decide_false, Bool.false_eq_true, ↓reduceIte, add_zero] at ihv ⊢
          exact ihv
      | nil =>
        have ih_var_nil : ∀ v : Fin n,
            s.variance v + (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹ *
              ((incident ([] : Graph) v.val).length : ℝ) ≤
            (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹ *
              (s.trueCounter v + initialMaxDegree n G) := by
          simpa [hpend] using ih_var
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) exact s with
        | some u =>
          dsimp only
          exact contract_variance_invariant G (initialMaxDegree n G)
            (budgetSamplingRate K m η (initialMaxDegree n G)) hp hinc u true exact (ω i) s
            ih_live hpend ih_var
        | none =>
          dsimp only
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only
            exact contract_variance_invariant G (initialMaxDegree n G)
              (budgetSamplingRate K m η (initialMaxDegree n G)) hp hinc u false exact (ω i) s
              ih_live hpend ih_var
          | none =>
            dsimp only
            split_ifs with hdel
            · exact ⟨ih_live, ih_var_nil⟩
            · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                  s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
              | mk fst snd =>
                cases fst with
                | nil => exact ⟨ih_live, ih_var_nil⟩
                | cons a as =>
                  cases a with
                  | zero => exact ⟨ih_live, ih_var_nil⟩
                  | succ k =>
                    cases k with
                    | succ _ => exact ⟨ih_live, ih_var_nil⟩
                    | zero =>
                      cases as with
                      | nil => exact ⟨ih_live, ih_var_nil⟩
                      | cons id bs =>
                        cases bs with
                        | cons _ _ => exact ⟨ih_live, ih_var_nil⟩
                        | nil =>
                          cases snd with
                          | cons _ _ => exact ⟨ih_live, ih_var_nil⟩
                          | nil =>
                            simp only [Nat.zero_add]
                            cases hfind : s.live.find? (fun e => e.id = id) with
                            | none => exact ⟨ih_live, ih_var_nil⟩
                            | some e =>
                              dsimp only
                              split_ifs with hu
                              · have hs'_live : (s.live.filter (fun e => e.id ≠ id)).Sublist G :=
                                  (List.filter_sublist).trans ih_live
                                let s' : RefreshState n := { s with live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1, history := (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]) ++ [1, id], s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) }
                                exact contract_variance_invariant G (initialMaxDegree n G)
                                  (budgetSamplingRate K m η (initialMaxDegree n G)) hp hinc
                                  ⟨e.u, hu⟩ false exact (ω i) s' hs'_live hpend ih_var
                              · exact ⟨ih_live, ih_var_nil⟩
theorem variance_counter (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hp0 : 0 ≤ budgetSamplingRate K m η (initialMaxDegree n G)) (S : Strategy) (exact : Bool) (ω : ℕ → ℝ)
    (i : ℕ) (v : Fin n) :
    (budgetRefreshRun K m n G η t exact S ω i).variance v ≤
      (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹ *
        ((budgetRefreshRun K m n G η t exact S ω i).trueCounter v + initialMaxDegree n G) := by
  have hinv := (refreshRun_variance_invariant K m n G η t hG hw hp0 S exact ω i).2 v
  have hp : 0 ≤ (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹ :=
    inv_nonneg.mpr hp0
  have hpend : 0 ≤ (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹ *
      ((incident (budgetRefreshRun K m n G η t exact S ω i).pending v.val).length : ℝ) :=
    mul_nonneg hp (Nat.cast_nonneg _)
  linarith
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
theorem refresh_variance_nonneg (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hp0 : 0 ≤ budgetSamplingRate K m η (initialMaxDegree n G)) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (v : Fin n) :
    0 ≤ (budgetRefreshRun K m n G η t false S ω i).variance v := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    let s := budgetRefreshRun K m n G η t false S ω i
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let a := counterRunControl K m (n := n) G η t S i ω
    have hs : budgetRefreshRun K m n G η t false S ω (i + 1) =
        applyCounterControl p (ω i) s a :=
      refreshStep_applyCounterControl K m n G η t S ω i s
    change 0 ≤ s.variance v at ih
    rw [hs]
    cases a with
    | idle | stop => exact ih
    | sample e es =>
      change 0 ≤ s.variance v + if v.val = e.u ∨ v.val = e.v then p⁻¹ else 0
      apply add_nonneg ih
      have hp : 0 ≤ p := hp0
      split <;> positivity
    | refresh u flag id =>
      cases id <;> by_cases hv : v = u <;>
        simp [applyCounterControl, contract, Function.update_apply, counterWithDeletion, hv, ih]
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
theorem adjacency_tail_of_trueCounter (c : ℝ) (hc : 0 < c) (L : ℕ)
    (hcounter : TrueCounterTail c) :
    ∃ K : ℕ, max 1 L ≤ K ∧ ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → (∀ e ∈ G, e.weight = 1) →
      Measurable S → G ≠ [] →
      budgetSamplingRate K m η (initialMaxDegree n G) < 1 →
      continuousTapeLaw {ω | ∃ i ≤ 8*(G.length+1)^2,
        opNorm (adjacencyError (budgetRefreshRun K m n G η T false S ω i)) >
          η * initialMaxDegree n G / 2} ≤ ENNReal.ofReal (budgetFailureHalf m c / 2) := by
  obtain ⟨B,hB,hct⟩ := hcounter
  let Y := (c+13)*(2*B+1)
  let K := max (max 1 L) ⌈Y⌉₊
  have hKL : max 1 L ≤ K := le_max_left _ _
  have hK : Y ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (max 1 L) ⌈Y⌉₊)
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hKL
  refine ⟨K,hKL,?_⟩
  intro n m T η G S hη hu hg hm hw hS hne hs
  let M : ℝ := ((max 2 m : ℕ) : ℝ)
  let N := 8*(G.length+1)^2
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let V := p⁻¹*Δ*B*Real.log M
  let τ := η*Δ/2
  let run := budgetRefreshRun K m n G η T false S
  have hd : 0 < Δ := delta_pos n G hg hw hne
  have hkpos : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hp : 0 < p := lt_min (by norm_num) (by positivity)
  have hlog : (1/2 : ℝ) ≤ Real.log M := by
    have hM : (2:ℝ) ≤ M := by dsimp [M]; exact_mod_cast le_max_left 2 m
    exact (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) hM)
  have hlog0 : 0 ≤ Real.log M := by linarith
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨k,hk,hkm,f,hf⟩ := active_endpoints n m G hg hm hne
  let badC := {ω | ∃ i ≤ N, ∃ v, (run ω i).trueCounter v > (B-2)*Δ*Real.log M}
  let badA := {ω | ∃ i ≤ N, τ ≤ opNorm (adjacencyError (run ω i)) ∧
    opNorm (adjacencyStateVariance (run ω i)) ≤ V}
  have hC : continuousTapeLaw badC ≤ ENNReal.ofReal (budgetFailureHalf m c / 4) :=
    hct K n m T η G S hK1 hη hu hg hm hw hS hne hs
  have hA : continuousTapeLaw badA ≤ ENNReal.ofReal (budgetFailureHalf m c / 4) :=
    (variance_conditioned_tail K m n G η T N S hS hg hw f hk hf V τ
      (by dsimp [V]; positivity) (by dsimp [τ]; positivity) hp hs.le).trans
      (ENNReal.ofReal_le_ofReal (amplified_constants m G.length k K η Δ B c hm hkm hη hu hd hB0 hc hK hs))
  have hsub : {ω | ∃ i ≤ N, τ < opNorm (adjacencyError (run ω i))} ⊆ badA ∪ badC := by
    intro ω hω
    obtain ⟨i,hi,ha⟩ := hω
    by_cases hbad : ω ∈ badC
    · exact Or.inr hbad
    refine Or.inl ⟨i,hi,ha.le,?_⟩
    change ‖Matrix.diagonal (run ω i).variance‖ ≤ V
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by dsimp [V]; positivity)).mpr
    intro v
    rw [Real.norm_eq_abs, abs_of_nonneg (refresh_variance_nonneg K m n G η T hp.le S ω i v)]
    have ht : (run ω i).trueCounter v ≤ (B-2)*Δ*Real.log M := le_of_not_gt (fun hv => hbad ⟨i,hi,v,hv⟩)
    have hscale := mul_le_mul_of_nonneg_right hlog hd.le
    calc
      _ ≤ p⁻¹ * ((run ω i).trueCounter v + Δ) :=
        BudgetVariance.variance_counter K m n G η T hg hw hp.le S false ω i v
      _ ≤ p⁻¹ * (Δ*B*Real.log M) := mul_le_mul_of_nonneg_left (by nlinarith [ht,hscale]) (inv_nonneg.mpr hp.le)
      _ = _ := by dsimp [V]; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hA hC).trans ?_))
  have hb : 0 ≤ budgetFailureHalf m c / 4 :=
    div_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)) (by norm_num)
  rw [← ENNReal.ofReal_add hb hb]
  apply ENNReal.ofReal_le_ofReal
  linarith
end BudgetAdjacency
end

open AdaptiveRefresh.Main MeasureTheory in
theorem solution (h : ℕ) (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∃ K : ℕ, max 1 L ≤ K ∧ ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → (∀ e ∈ G, e.weight = 1) →
      T ≤ (n+m+2)^h → Measurable S → G ≠ [] →
      budgetSamplingRate K m η (initialMaxDegree n G) < 1 →
      continuousTapeLaw {ω | ∃ i ≤ 8*(G.length+1)^2,
        opNorm (adjacencyError (budgetRefreshRun K m n G η T false S ω i)) >
          η * initialMaxDegree n G / 2} ≤ ENNReal.ofReal (budgetFailureHalf m c / 2) := by
  obtain ⟨K, hK, ht⟩ := BudgetAdjacency.adjacency_tail_of_trueCounter c hc L
    (AdaptiveRefresh.Main.budget_true_counter_tail c hc)
  refine ⟨K, hK, ?_⟩
  intro n m T η G S he hu hg hm hw _ hS hn hp
  exact ht n m T η G S he hu hg hm hw hS hn hp
