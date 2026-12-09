-- Prove2me | solution 1 for PPSLattice.GarbRows.prepareReplay_ideal_exact
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T02:53:50.215928+00:00
-- url     : https://prove2.me/submissions/134b9f13-0358-45ff-8267-35e67106bbb1

import Mathlib
import Definitions.hex_39.hex_2e.Def_PPSLattice_UniformPRF
import Definitions.hex_52.hex_95.Def_PPSLattice_PointAndPermuteIdealChallenge
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_50.hex_1e.Def_PPSLattice_PointAndPermuteNativeReplay
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_91.hex_2f.Def_RestrictedDec_Adversary
import Definitions.hex_89.hex_d7.Def_RestrictedDec_Circuit

section FILE_GarbFixedTopology

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[simp] theorem run_nil (w : Str) : run w [] = w := rfl
@[simp] theorem run_cons (w : Str) (g : Gate) (gs : List Gate) :
    run w (g::gs) = run (step w g) gs := rfl

@[simp] theorem run_append (w : Str) (gs hs : List Gate) :
    run w (gs ++ hs) = run (run w gs) hs := by simp [run, List.foldl_append]

@[simp] theorem step_length (w : Str) (g : Gate) : (step w g).length = w.length+1 := by
  simp [step]

@[simp] theorem run_length (w : Str) (gs : List Gate) :
    (run w gs).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [run_cons, ih, step_length, List.length_cons]; omega

theorem getD_step_of_lt (w : Str) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (step w g).getD i false = w.getD i false := by
  simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_run_of_lt (w : Str) (gs : List Gate) (i : ℕ) (hi : i < w.length) :
    (run w gs).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [run_cons, ih _ (by simpa using Nat.lt_succ_of_lt hi), getD_step_of_lt _ _ _ hi]

@[simp] theorem length_selectSteps (base : ℕ) (ws : List ℕ) (i : Option ℕ) :
    (selectSteps base ws i).length = ws.length := by
  induction ws generalizing base i with
  | nil => rfl
  | cons w ws ih => simp [selectSteps, ih]

theorem shape_selectSteps (base : ℕ) (ws : List ℕ) (i j : Option ℕ) :
    shape (selectSteps base ws i) = shape (selectSteps base ws j) := by
  induction ws generalizing base i j with
  | nil => rfl
  | cons w ws ih =>
    change (w,base) :: shape (selectSteps (base+1) ws (advance i)) =
      (w,base) :: shape (selectSteps (base+1) ws (advance j))
    rw [ih]

@[simp] theorem length_select (base : ℕ) (ws : List ℕ) (i : ℕ) :
    (select base ws i).length = ws.length+1 := by simp [select]

theorem shape_select (base : ℕ) (ws : List ℕ) (i j : ℕ) :
    shape (select base ws i) = shape (select base ws j) := by
  change (0,0) :: shape (selectSteps base ws (some i)) =
    (0,0) :: shape (selectSteps base ws (some j))
  rw [shape_selectSteps base ws (some i) (some j)]

end PPSLattice.FixedTopology

end FILE_GarbFixedTopology

section FILE_GarbFixedCompiler

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[simp] theorem shape_append (gs hs : List Gate) : shape (gs ++ hs) = shape gs ++ shape hs := by
  simp [shape]

@[simp] theorem length_compileGate (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) :
    (compileGate base ws g).length = 2*(ws.length+1)+1 := by
  simp only [compileGate, List.length_append, length_select, List.length_cons, List.length_nil]
  omega

theorem shape_compileGate (base : ℕ) (ws : List ℕ) (g g' : Option (ℕ × ℕ)) :
    shape (compileGate base ws g) = shape (compileGate base ws g') := by
  unfold compileGate
  simp only [shape, List.map_append, List.map_cons, List.map_nil]
  change (shape (select base ws (g.getD (0,0)).1) ++
    shape (select (base+ws.length+1) ws (g.getD (0,0)).2)) ++ _ =
    (shape (select base ws (g'.getD (0,0)).1) ++
    shape (select (base+ws.length+1) ws (g'.getD (0,0)).2)) ++ _
  rw [shape_select base ws (g.getD (0,0)).1 (g'.getD (0,0)).1,
    shape_select (base+ws.length+1) ws (g.getD (0,0)).2 (g'.getD (0,0)).2]

theorem shape_compileGates (base : ℕ) (ws : List ℕ) (gs hs : List (Option (ℕ × ℕ)))
    (h : gs.length = hs.length) :
    (shape (compileGates base ws gs).1, (compileGates base ws gs).2) =
      (shape (compileGates base ws hs).1, (compileGates base ws hs).2) := by
  induction gs generalizing base ws hs with
  | nil => cases hs <;> simp_all
  | cons g gs ih =>
    cases hs with
    | nil => simp at h
    | cons j js =>
      let k := nextWire base ws
      have ch := ih (k+1) (ws ++ [k]) js (by simpa using h)
      have hl := congrArg Prod.fst ch
      have hr := congrArg Prod.snd ch
      dsimp only at hl hr
      simp only [compileGates, shape_append]
      rw [shape_compileGate base ws g j, hl, hr]

@[simp] theorem compileGates_wires_size (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ))) :
    (compileGates base ws gs).2.length = ws.length+gs.length := by
  induction gs generalizing base ws with
  | nil => simp [compileGates]
  | cons g gs ih => simp only [compileGates, ih, List.length_append, List.length_cons, List.length_nil]; omega

@[simp] theorem compileOutputs_size (base : ℕ) (ws js : List ℕ) :
    (compileOutputs base ws js).1.length = (ws.length+1)*js.length := by
  induction js generalizing base with
  | nil => simp [compileOutputs]
  | cons j js ih =>
    simp only [compileOutputs, List.length_append, length_select, ih, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    omega

end PPSLattice.FixedTopology

end FILE_GarbFixedCompiler

section FILE_GarbTopologyReduction

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

@[simp] private theorem padded_length (s : ℕ) (gs : List (ℕ × ℕ)) :
    (padded s gs).length = s := by
  simp only [padded, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

theorem compile_gateCount (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (compile ell s C).1.length = baseGateCount ell s + (ell+s+1)*C.outs.length := by
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let g0 := compileGates ell (List.range ell) (padded s [])
  have h : shape g.1 = shape g0.1 :=
    congrArg Prod.fst (shape_compileGates ell (List.range ell) (padded s C.gates) (padded s []) (by simp))
  have hg : g.1.length = g0.1.length := by simpa [shape] using congrArg List.length h
  have hlen : g.2.length = ell+s := by simp [g]
  change (g.1 ++ (compileOutputs (ell+g.1.length) g.2 C.outs).1).length =
    (g0.1 ++ []).length + (ell+s+1)*C.outs.length
  rw [List.length_append, compileOutputs_size, hlen, hg, List.append_nil]

end PPSLattice.FixedTopology

end FILE_GarbTopologyReduction

section FILE_GarbTopologyScope

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

theorem wellScoped_append (base : ℕ) (gs hs : List Gate) :
    WellScoped base (gs++hs) ↔ WellScoped base gs ∧ WellScoped (base+gs.length) hs := by
  induction gs generalizing base with
  | nil => simp [WellScoped]
  | cons g gs ih =>
    simp only [List.cons_append, WellScoped, ih, List.length_cons]
    rw [show base+1+gs.length = base+(gs.length+1) by omega]
    tauto

theorem scoped_selectSteps (base : ℕ) (ws : List ℕ) (i : Option ℕ)
    (hw : ∀ j ∈ ws, j < base+1) :
    WellScoped (base+1) (selectSteps base ws i) := by
  induction ws generalizing base i with
  | nil => trivial
  | cons j js ih =>
    refine ⟨hw j (by simp), Nat.lt_succ_self base, ih (base+1) (advance i) ?_⟩
    intro k hk
    exact Nat.lt_succ_of_lt (hw k (by simp [hk]))

theorem scoped_select (base : ℕ) (ws : List ℕ) (i : ℕ) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) : WellScoped base (select base ws i) := by
  refine ⟨hb, hb, scoped_selectSteps base ws (some i) ?_⟩
  intro j hj
  exact Nat.lt_succ_of_lt (hw j hj)

theorem scoped_compileGate (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) : WellScoped base (compileGate base ws g) := by
  simp only [compileGate, wellScoped_append, List.length_append, length_select]
  refine ⟨⟨scoped_select _ _ _ hb hw, ?_⟩, ?_⟩
  · rw [show base+(ws.length+1) = base+ws.length+1 by omega]
    apply scoped_select _ _ _ (by omega)
    intro j hj
    have h := hw j hj
    omega
  · change (base+ws.length < base+((ws.length+1)+(ws.length+1))) ∧
      (base+ws.length+1+ws.length < base+((ws.length+1)+(ws.length+1))) ∧ True
    exact ⟨by omega, by omega, trivial⟩

theorem scoped_compileGates (base : ℕ) (ws : List ℕ) (gs : List (Option (ℕ × ℕ)))
    (hb : 0 < base) (hw : ∀ j ∈ ws, j < base) :
    WellScoped base (compileGates base ws gs).1 ∧
      ∀ j ∈ (compileGates base ws gs).2, j < base + (compileGates base ws gs).1.length := by
  induction gs generalizing base ws with
  | nil => simpa [compileGates, WellScoped] using hw
  | cons g gs ih =>
    let k := nextWire base ws
    have hlen : base + (compileGate base ws g).length = k+1 := by
      simp [k,nextWire]
      omega
    have hk (i : ℕ) (hi : i ∈ ws ++ [k]) : i < k+1 := by
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · have h := hw i hi
        simp only [k, nextWire]
        omega
      · omega
    obtain ⟨ht, htws⟩ := ih (k+1) (ws ++ [k]) (by omega) hk
    change WellScoped base ((compileGate base ws g) ++ (compileGates (k+1) (ws++[k]) gs).1) ∧ _
    simp only [compileGates, wellScoped_append, List.length_append, ← Nat.add_assoc, hlen]
    exact ⟨⟨scoped_compileGate base ws g hb hw, ht⟩, htws⟩

theorem scoped_compileOutputs (base : ℕ) (ws js : List ℕ) (hb : 0 < base)
    (hw : ∀ j ∈ ws, j < base) :
    WellScoped base (compileOutputs base ws js).1 ∧
      ∀ j ∈ (compileOutputs base ws js).2, j < base+(compileOutputs base ws js).1.length := by
  induction js generalizing base with
  | nil => simp [compileOutputs, WellScoped]
  | cons j js ih =>
    let k := base+ws.length
    have hlen : base+(select base ws j).length = k+1 := by simp [k, Nat.add_assoc]
    have hk (i : ℕ) (hi : i ∈ ws) : i < k+1 := by
      have h := hw i hi
      omega
    obtain ⟨ht, htws⟩ := ih (k+1) (by omega) hk
    change WellScoped base (select base ws j ++ (compileOutputs (k+1) ws js).1) ∧
      ∀ i ∈ k :: (compileOutputs (k+1) ws js).2,
      i < base+(select base ws j ++ (compileOutputs (k+1) ws js).1).length
    simp only [wellScoped_append, List.length_append, ← Nat.add_assoc, hlen]
    refine ⟨⟨scoped_select base ws j hb hw, ht⟩, ?_⟩
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · omega
    · exact htws i hi

/-- The compiler's gate and output indices are valid for the WW24 straight-line model. -/
theorem compile_wellScoped (ell s : ℕ) (C : RestrictedDec.Circuit) (he : 0 < ell) :
    WellScoped ell (compile ell s C).1 ∧
      ∀ j ∈ (compile ell s C).2, j < ell+(compile ell s C).1.length := by
  unfold compile
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let m := ell + g.1.length
  let outs := compileOutputs m g.2 C.outs
  have hg : WellScoped ell g.1 ∧ ∀ j ∈ g.2, j < m :=
    scoped_compileGates ell _ _ he (by simp)
  have hm : 0 < m := by omega
  obtain ⟨houts, houtws⟩ := scoped_compileOutputs m g.2 C.outs hm hg.2
  change WellScoped ell (g.1 ++ outs.1) ∧ ∀ j ∈ outs.2, j < ell+(g.1 ++ outs.1).length
  simp only [wellScoped_append, List.length_append, ← Nat.add_assoc]
  exact ⟨⟨hg.1,houts⟩,houtws⟩

end PPSLattice.FixedTopology

end FILE_GarbTopologyScope

section FILE_GarbClosedTopology

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace PPSLattice.FixedTopology

theorem gateStart_succ (base ell j : ℕ) :
    gateStart base ell (j+1) = gateOutput base ell j+1 := by
  simp only [gateOutput, gateStart]
  ring

def slots (base : ℕ) (init : List ℕ) (j : ℕ) : List ℕ :=
  init ++ (List.range j).map (gateOutput base init.length)

@[simp] theorem slots_zero (base : ℕ) (init : List ℕ) : slots base init 0 = init := by
  simp [slots]

@[simp] theorem slots_length (base : ℕ) (init : List ℕ) (j : ℕ) :
    (slots base init j).length = init.length+j := by simp [slots]

theorem slots_succ (base : ℕ) (init : List ℕ) (j : ℕ) :
    slots base init (j+1) = slots base init j ++ [gateOutput base init.length j] := by
  simp [slots, List.range_succ, List.append_assoc]

theorem compileGates_closedForm (base : ℕ) (init : List ℕ) (j : ℕ) (raw : List (Option (ℕ × ℕ))) :
    compileGates (gateStart base init.length j) (slots base init j) raw =
      ((raw.mapIdx (fun k g =>
          compileGate (gateStart base init.length (j+k)) (slots base init (j+k)) g)).flatten,
        slots base init (j+raw.length)) := by
  induction raw generalizing j with
  | nil => simp [compileGates]
  | cons g gs ih =>
    have hk : nextWire (gateStart base init.length j) (slots base init j) =
        gateOutput base init.length j := by simp [nextWire, gateOutput]
    simp only [compileGates, hk, ← gateStart_succ, ← slots_succ, ih, List.mapIdx_cons,
      List.flatten_cons, List.length_cons, Nat.add_zero]
    rw [show j+(gs.length+1) = j+1+gs.length by omega]
    have he (k : ℕ) : j+1+k = j+(k+1) := by omega
    simp only [he]

/-- The generated topology's size is available without constructing the gate list. -/
theorem length_compileGates_exact (base : ℕ) (init : List ℕ) (j : ℕ) (raw : List (Option (ℕ × ℕ))) :
    (compileGates (gateStart base init.length j) (slots base init j) raw).1.length =
      gateStart base init.length (j+raw.length) - gateStart base init.length j := by
  induction raw generalizing j with
  | nil => simp [compileGates]
  | cons g gs ih =>
    have hk : nextWire (gateStart base init.length j) (slots base init j) =
        gateOutput base init.length j := by simp [nextWire, gateOutput]
    simp only [compileGates, hk, ← gateStart_succ, ← slots_succ, List.length_append,
      length_compileGate, slots_length, ih, List.length_cons]
    rw [show j+(gs.length+1) = j+1+gs.length by omega]
    have h := gateStart_succ base init.length j
    simp only [gateOutput] at h
    have hmono : gateStart base init.length (j+1) ≤ gateStart base init.length (j+1+gs.length) := by
      simp only [gateStart]
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
    omega

theorem compileOutputs_closedForm (base : ℕ) (ws js : List ℕ) (j : ℕ) :
    compileOutputs (base+j*(ws.length+1)) ws js =
      ((js.mapIdx (fun i out => select (base+(j+i)*(ws.length+1)) ws out)).flatten,
        (List.range js.length).map (fun i => base+(j+i)*(ws.length+1)+ws.length)) := by
  induction js generalizing j with
  | nil => rfl
  | cons o os ih =>
    have h : base+j*(ws.length+1)+ws.length+1 = base+(j+1)*(ws.length+1) := by ring
    simp only [compileOutputs, h, ih, List.mapIdx_cons, List.flatten_cons, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    have haa (i : ℕ) :
        base+(j+(i+1))*(ws.length+1)+ws.length = base+(j+1+i)*(ws.length+1)+ws.length := by
      rw [show j+(i+1)=j+1+i by omega]
    have he (i : ℕ) : j+(i+1)=j+1+i := by omega
    have hfun :
        (fun i out => select (base+(j+(i+1))*(ws.length+1)) ws out) =
        (fun i out => select (base+(j+1+i)*(ws.length+1)) ws out) := by
      funext i out
      rw [he i]
    have hpos :
        (fun i => base+(j+i)*(ws.length+1)+ws.length) ∘ Nat.succ =
        (fun i => base+(j+1+i)*(ws.length+1)+ws.length) := by
      funext i
      exact haa i
    rw [hfun,hpos]

theorem baseGateCount_closedForm (ell s : ℕ) :
    baseGateCount ell s = s*(2*ell+s+2) := by
  have h := length_compileGates_exact ell (List.range ell) 0 (padded s [])
  rw [show (padded s ([] : List (ℕ × ℕ))).length = s by simp [padded]] at h
  simp only [List.length_range, slots_zero, gateStart, Nat.zero_mul, Nat.add_zero,
    Nat.zero_add, Nat.add_sub_cancel_left] at h
  simpa [baseGateCount, compile, compileOutputs] using h

end PPSLattice.FixedTopology

end FILE_GarbClosedTopology

section FILE_UniformCoinLaws

set_option autoImplicit false

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e]
  rw [tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    have hb : b ≠ e a := by
      intro h
      exact ha ((e.eq_symm_apply).mpr h.symm)
    simp [hb]

/-- Two independent finite uniform samples are jointly uniform. -/
theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  classical
  ext p
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
    · intro b hb
      simp [Prod.ext_iff, Ne.symm hb]
  · intro a ha
    have hz : (PMF.map (a, ·) (PMF.uniformOfFintype β)) p = 0 := by
      rw [PMF.map_apply]
      simp [Prod.ext_iff, Ne.symm ha]
    simp [hz]

end UniformCoins
end PPSLattice

end FILE_UniformCoinLaws

section FILE_FigureCodecs

set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

end PPSLattice

end FILE_FigureCodecs

section FILE_GarbRows

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem padAddress_inj {a b : Str} {g h : ℕ} {r s : Row} {p q : Bool}
    (e : padAddress a g r p = padAddress b h s q) : a = b ∧ g = h ∧ r = s ∧ p = q := by
  have z := congrArg BeyondDS.untup e
  have harg : a = b ∧ encNat g = encNat h ∧ r.1 = s.1 ∧ r.2 = s.2 ∧ p = q := by
    simpa [padAddress] using z
  obtain ⟨rfl, hg, hfst, hsnd, rfl⟩ := harg
  have hg' : g = h := by simpa using congrArg BeyondDS.decNat hg
  exact ⟨rfl,hg', Prod.ext hfst hsnd,rfl⟩

theorem xorLabel_cancel {n : ℕ} (a b : Label n) : xorLabel (xorLabel a b) b = a := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [xorLabel,ha,hb]

def xorEquiv {n : ℕ} (mask : Label n) : Label n ≃ Label n where
  toFun a := xorLabel a mask
  invFun a := xorLabel a mask
  left_inv a := xorLabel_cancel a mask
  right_inv a := xorLabel_cancel a mask

end PPSLattice.GarbRows

end FILE_GarbRows

section FILE_GarbRealGate

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[simp] theorem wireLabel_color {n : ℕ} (K : WireKeys n) (b : Bool) :
    color (wireLabel K b) = xor b K.flip := by simp [color, wireLabel]

end PPSLattice.GarbRows

end FILE_GarbRealGate

section FILE_GarbSerialization

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity PPSLattice.UniformCoins

namespace PPSLattice.GarbRows

private def splitWord (a b : ℕ) :
    Label (a+b) ≃ Label a × Label b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem uniformDist_bind_append (a b : ℕ) :
    ((AvgPHETH.uniformDist a).bind fun x => (AvgPHETH.uniformDist b).map (x ++ ·)) =
      AvgPHETH.uniformDist (a+b) := by
  let q := fun p : Label a × Label b => List.ofFn p.1 ++ List.ofFn p.2
  have he (w : Label (a+b)) : List.ofFn w = q (splitWord a b w) := List.ofFn_add
  simp only [AvgPHETH.uniformDist]
  conv_rhs => arg 1; ext w; rw [he]
  change _ = (PMF.uniformOfFintype (Label (a+b))).map (q ∘ splitWord a b)
  rw [← PMF.map_comp, UniformCoins.map_equiv, ← UniformCoins.prod, PMF.map_bind]
  simp [q, PMF.map, PMF.bind_bind]

private theorem rowToFin_val (r : Row) : (rowToFin r).val = rowNumber r := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def tableIndex {n : ℕ} (r : Row) (k : Fin n) : Fin (4*n) := finProdFinEquiv (rowToFin r,k)

@[simp] theorem tableIndex_val {n : ℕ} (r : Row) (k : Fin n) :
    (tableIndex r k).val = k.val+n*rowNumber r := by
  simp [tableIndex,finProdFinEquiv,rowToFin_val]

theorem tableBits_symm_index {n : ℕ} (w : Label (4*n)) (r : Row) (k : Fin n) :
    (tableBits n).symm w r k = w (tableIndex r k) := rfl

theorem tableWord_rows {n : ℕ} (T : Table n) :
    tableWord T = rows.flatMap (fun r => List.ofFn (T r)) := by
  unfold tableWord rows
  rw [List.ofFn_mul]
  simp only [List.flatMap_def,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h := tableBits_symm_index (tableBits n T) (rowToFin.symm i) j
  rw [Equiv.symm_apply_apply,tableIndex,Equiv.apply_symm_apply] at h
  convert h.symm using 2
  apply Fin.ext
  simp [finProdFinEquiv]
  ring

theorem uniform_tableWord (n : ℕ) :
    (PMF.uniformOfFintype (Table n)).map tableWord = AvgPHETH.uniformDist (4*n) := by
  unfold tableWord AvgPHETH.uniformDist
  change (PMF.uniformOfFintype (Table n)).map (List.ofFn ∘ tableBits n) = _
  rw [← PMF.map_comp, UniformCoins.map_equiv]

end PPSLattice.GarbRows

end FILE_GarbSerialization

section FILE_GarbBitEval

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[simp] theorem readLabel_ofFn_append {n : ℕ} (x : Label n) (rest : Str) :
    readLabel n (List.ofFn x ++ rest) = x := by
  funext i
  have hi : i.val < (List.ofFn x).length := by simp
  simp [readLabel, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

@[simp] theorem tableWord_length {n : ℕ} (T : Table n) : (tableWord T).length = 4*n := by
  simp [tableWord]

@[simp] theorem readTables_encoded {n : ℕ} (T : List (Table n)) (rest : Str) :
    readTables n T.length (T.flatMap tableWord ++ rest) = T := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readTables]
    have hlen : (tableWord t).length = 4*n := tableWord_length t
    have hd : (tableWord t ++ (ts.flatMap tableWord ++ rest)).drop (4*n) =
        ts.flatMap tableWord ++ rest := by rw [← hlen, List.drop_left]
    rw [hd, ih]
    change (tableBits n).symm (readLabel (4*n) (List.ofFn (tableBits n t) ++ _)) :: ts = _
    rw [readLabel_ofFn_append, Equiv.symm_apply_apply]

theorem compiledOuts_length (ell s : ℕ) (C : RestrictedDec.Circuit) :
    (FixedTopology.compile ell s C).2.length = C.outs.length := by
  have h (base : ℕ) (ws os : List ℕ) : (FixedTopology.compileOutputs base ws os).2.length = os.length := by
    induction os generalizing base with
    | nil => rfl
    | cons o os ih => simp [FixedTopology.compileOutputs, ih]
  exact h _ _ _

end PPSLattice.GarbRows

end FILE_GarbBitEval

section FILE_TimedLists

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

theorem boundedRange_of_le (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    boundedRange clock n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left h]

theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

end PPSLattice

end FILE_TimedLists

section FILE_StaticSize

set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

namespace PPSLattice

end PPSLattice

end FILE_StaticSize

section FILE_GarbInitialRuntime

set_option autoImplicit false
set_option maxHeartbeats 800000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.GarbRows

theorem nativeWire_exact (nField raw : Str) (j : ℕ) (b : Bool) :
    nativeWire nField raw j b =
      List.ofFn (wireLabel (rawKey (BeyondDS.decNat nField) raw j) b) := by
  let n := BeyondDS.decNat nField
  let K := rawKey n raw j
  have h : List.ofFn (wireLabel K b) = List.ofFn (K.key b) ++ [xor b K.flip] := by
    rw [List.ofFn_add]
    congr 1
    · apply congrArg List.ofFn
      funext i
      rw [show (i.castLE (Nat.le_add_right n 1) : Fin (n+1)) = i.castSucc from Fin.ext rfl]
      apply Fin.lastCases_castSucc
    · apply List.ext_getElem
      · simp
      · intro i hi hi'
        have hzero : i = 0 := by
          simp at hi'
          omega
        subst i
        have hfin : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext rfl
        simp [wireLabel,hfin]
  rw [nativeWire, boundedRange_of_le _ _ (BeyondDS.decNat_le_length nField), h]
  congr 1
  apply List.ext_getElem
  · simp [n]
  · intro k hk hk'
    simp [K, rawKey, n]

end PPSLattice.GarbRows

end FILE_GarbInitialRuntime

section FILE_GarbNativeTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

private theorem selectSteps_index (base : ℕ) (ws : List ℕ) (i : Option ℕ) :
    selectSteps base ws i =
      ws.mapIdx (fun j wire => ⟨wire,base+j,fun a b => if i = some j then a else b⟩) := by
  induction ws generalizing base i with
  | nil => rfl
  | cons w ws ih =>
    have h (k : ℕ) : advance i = some k ↔ i = some (k+1) := by
      cases i with
      | none => simp [advance]
      | some j => cases j <;> simp [advance]
    simp only [selectSteps, List.mapIdx_cons, Nat.add_zero, ih]
    rw [show (fun j wire => (⟨wire,base+1+j,fun a b => if advance i = some j then a else b⟩ : Gate)) =
      (fun j wire => ⟨wire,base+(j+1),fun a b => if i = some (j+1) then a else b⟩) by
        funext j wire
        simp [h,Nat.add_right_comm, Nat.add_assoc]]

theorem nativeSelect_exact (base : ℕ) (ws : List ℕ) (out : ℕ) :
    (nativeSelect base ws out).map interpret = select base ws out := by
  rw [nativeSelect, List.map_cons, select, selectSteps_index]
  congr 1
  have h (j w : ℕ) :
      interpret (w,base+j,if out = j then 1 else 2) =
        (⟨w,base+j,fun a b => if some out = some j then a else b⟩ : Gate) := by
    by_cases he : out = j <;> simp [interpret, he]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_mapIdx]
    exact h _ _

theorem nativeBlock_exact (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) :
    (nativeBlock base ws (g.getD (0,0)) g.isSome).map interpret = compileGate base ws g := by
  cases g <;> simp [nativeBlock, compileGate, nativeSelect_exact, interpret]

theorem nativeSlots_exact (clock : Str) (ell j : ℕ) (he : ell ≤ clock.length) (hj : j ≤ clock.length) :
    nativeSlots clock ell j = slots ell (List.range ell) j := by
  simp [nativeSlots, slots, boundedRange_of_le _ _ he, boundedRange_of_le _ _ hj]

private theorem mapIdx_getD {α β : Type} (f : ℕ → α → β) (xs : List α) (d : α) :
    xs.mapIdx f = (List.range xs.length).map (fun i => f i (xs.getD i d)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < xs.length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem padded_length' (s : ℕ) (gs : List (ℕ × ℕ)) :
    (padded s gs).length = s := by
  simp only [padded, List.length_append, List.length_map, List.length_take, List.length_replicate]
  omega

private theorem padded_getD (s : ℕ) (gs : List (ℕ × ℕ)) (j : ℕ) (hj : j < s) :
    (padded s gs).getD j none = if j < gs.length then some (gs.getD j (0,0)) else none := by
  unfold padded
  by_cases h : j < gs.length
  · have hh : j < ((gs.take s).map some).length := by simp [hj,h]
    rw [if_pos h, List.getD_eq_getElem?_getD, List.getElem?_append_left hh]
    simp only [List.getElem?_map, List.getElem?_take_of_lt hj, List.getElem?_eq_getElem h,
      Option.map_some, Option.getD_some, List.getD_eq_getElem _ _ h]
  · have hh : ((gs.take s).map some).length ≤ j := by
      simp only [List.length_map,List.length_take]
      omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hh,
      List.getElem?_replicate, h, if_false]
    split <;> rfl

private theorem gateStart_zero (base ell : ℕ) : gateStart base ell 0 = base := by
  simp [gateStart]

private theorem map_mapIdx_eq {α β γ : Type} (g : β → γ) (f : ℕ → α → β) (xs : List α) :
    (xs.mapIdx f).map g = xs.mapIdx (fun i x => g (f i x)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The bounded native planner has exactly the same gate tables and output wire indices
as the fixed-topology compiler on the encoded public size parameters. -/
theorem nativePlan_exact (clock : Str) (ell s : ℕ) (C : RestrictedDec.Circuit)
    (he : ell ≤ clock.length) (hs : s ≤ clock.length) :
    let p := nativePlan clock ell s C.gates C.outs
    (p.1.map interpret,p.2) = compile ell s C := by
  let g := compileGates ell (List.range ell) (padded s C.gates)
  let ws := slots ell (List.range ell) s
  let base := gateStart ell ell s
  have hlen := padded_length' s C.gates
  have hg := compileGates_closedForm ell (List.range ell) 0 (padded s C.gates)
  simp only [List.length_range, gateStart_zero, slots_zero, Nat.zero_add, hlen] at hg
  have hg1 := congrArg Prod.fst hg
  have hg2 : g.2 = ws := congrArg Prod.snd hg
  have hbase : ell+g.1.length = base := by
    have h := length_compileGates_exact ell (List.range ell) 0 (padded s C.gates)
    simp only [List.length_range, gateStart_zero, slots_zero, Nat.zero_add, hlen] at h
    change g.1.length = base-ell at h
    have hb : ell ≤ base := by simp [base,gateStart]
    omega
  have hm : ((boundedRange clock s).flatMap fun j =>
      nativeBlock (gateStart ell ell j) (nativeSlots clock ell j)
        (C.gates.getD j (0,0)) (decide (j < C.gates.length))).map interpret = g.1 := by
    rw [boundedRange_of_le _ _ hs, List.map_flatMap]
    have heq : g.1 = (List.range s).flatMap (fun j =>
      compileGate (gateStart ell ell j) (slots ell (List.range ell) j)
        ((padded s C.gates).getD j none)) := by
      rw [mapIdx_getD _ _ none, hlen] at hg1
      exact hg1
    rw [heq]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have hi := List.mem_range.mp hj
    rw [nativeSlots_exact _ _ _ he (by omega), padded_getD _ _ _ hi]
    by_cases h : j < C.gates.length
    · simpa [h] using nativeBlock_exact (gateStart ell ell j) (slots ell (List.range ell) j)
        (some (C.gates.getD j (0,0)))
    · have hdef : C.gates.getD j (0,0) = (0,0) := by simp [Nat.le_of_not_lt h]
      simpa [h,hdef] using nativeBlock_exact (gateStart ell ell j) (slots ell (List.range ell) j) none
  have hout := compileOutputs_closedForm base ws C.outs 0
  simp only [Nat.zero_mul, Nat.add_zero,Nat.zero_add] at hout
  simp only [nativePlan, compile, List.map_append, hm, nativeSlots_exact _ _ _ he hs]
  change (g.1 ++ ((C.outs.mapIdx (fun j w => nativeSelect (base+j*(ws.length+1)) ws w)).flatten).map interpret,
      (List.range C.outs.length).map (fun j => base+j*(ws.length+1)+ws.length)) =
    (g.1 ++ (compileOutputs (ell+g.1.length) g.2 C.outs).1,
      (compileOutputs (ell+g.1.length) g.2 C.outs).2)
  rw [hbase,hg2,hout]
  congr 1
  rw [List.map_flatten, map_mapIdx_eq]
  simp only [nativeSelect_exact]

end PPSLattice.FixedTopology

end FILE_GarbNativeTopology

section FILE_GarbNativeRows

set_option autoImplicit false
set_option maxHeartbeats 900000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem sliceWidth_exact (clock data : Str) (off count : ℕ) (h : count ≤ clock.length) :
    sliceWidth clock data off count =
      List.ofFn (fun i : Fin count => data.getD (off+i.val) false) := by
  rw [sliceWidth, boundedRange_of_le _ _ h]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem sliceWidth_le (clock data : Str) (off count : ℕ) :
    (sliceWidth clock data off count).length ≤ count := by
  simp [sliceWidth, boundedRange]

theorem prfWord_args (F : PRFFamily) (nField k q : Str) :
    prfWord F (BeyondDS.tup [nField,k,q]) =
      List.ofFn (F (BeyondDS.decNat nField) (readLabel (BeyondDS.decNat nField) k) q) := by
  unfold prfWord
  rw [BeyondDS.untup_tup_checked]
  rfl

theorem rawXor_ofFn {n : ℕ} (a b : Label n) :
    TwoKeyTree.rawXor (List.ofFn a) (List.ofFn b) = List.ofFn (xorLabel a b) := by
  apply List.ext_getElem
  · simp [TwoKeyTree.rawXor]
  · intro i hi hj
    simp [TwoKeyTree.rawXor,xorLabel]

end PPSLattice.GarbRows

end FILE_GarbNativeRows

section FILE_GarbNativeRealRows

set_option autoImplicit false
set_option maxHeartbeats 900000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem nativeFullWire_exact (nField raw internal : Str) (ell j : ℕ) (b : Bool) :
    nativeFullWire nField raw internal ell j b =
      List.ofFn (wireLabel (fullKey (BeyondDS.decNat nField) ell raw internal j) b) := by
  by_cases h : j < ell <;> simp [nativeFullWire,fullKey,h,nativeWire_exact]

theorem nativeFlip_exact (nField raw internal : Str) (ell j : ℕ) :
    nativeFlip nField raw internal ell j = (fullKey (BeyondDS.decNat nField) ell raw internal j).flip := by
  rw [nativeFlip,nativeFullWire_exact]
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw internal j
  change (List.ofFn (wireLabel K false)).getD n false = K.flip
  have hread : readLabel (n+1) (List.ofFn (wireLabel K false)) = wireLabel K false := by
    simpa only [List.append_nil] using readLabel_ofFn_append (wireLabel K false) []
  have h := congrArg (@color n) hread
  change (List.ofFn (wireLabel K false)).getD n false = color (wireLabel K false) at h
  rw [h,wireLabel_color]
  simp

end PPSLattice.GarbRows

end FILE_GarbNativeRealRows

section FILE_GarbSimClock

set_option autoImplicit false
set_option maxHeartbeats 600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

noncomputable def uniformTables (n : ℕ) : ℕ → PMF (List (Table n))
  | 0 => PMF.pure []
  | k+1 => (PMF.uniformOfFintype (Table n)).bind fun t => (uniformTables n k).map (t :: ·)

/-- The joint circuit simulator has an equivalent deterministic transformation of
one uniform string containing all gate rows. -/
theorem uniformTables_word (n k : ℕ) :
    (uniformTables n k).map (fun ts => ts.flatMap tableWord) = AvgPHETH.uniformDist (4*n*k) := by
  induction k with
  | zero =>
    have hz : AvgPHETH.uniformDist 0 = PMF.pure [] := by
      unfold AvgPHETH.uniformDist
      change (PMF.uniformOfFintype (Fin 0 → Bool)).map (Function.const _ []) = _
      exact PMF.map_const _ _
    rw [Nat.mul_zero,hz]
    simp [uniformTables, PMF.pure_map]
  | succ k ih =>
    rw [uniformTables, PMF.map_bind]
    simp only [PMF.map_comp]
    have he (t : Table n) :
        (fun ts : List (Table n) => ts.flatMap tableWord) ∘ (t :: ·) =
          (tableWord t ++ ·) ∘ (fun ts : List (Table n) => ts.flatMap tableWord) := by
      funext ts
      simp
    simp only [he, ← PMF.map_comp, ih, Nat.mul_succ]
    rw [show 4*n*k+4*n = 4*n+4*n*k by omega, ← uniformDist_bind_append (4*n) (4*n*k),
      ← uniform_tableWord n]
    simp [PMF.bind_map, Function.comp_def]

end PPSLattice.GarbRows

end FILE_GarbSimClock

section FILE_GarbCoinWords

set_option autoImplicit false
set_option maxHeartbeats 500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  classical
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [PMF.mem_support_iff] at ha
    simp [ha]

theorem uniform_length (n : ℕ) (w : Str) (h : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

theorem uniformTables_support_length (n k : ℕ) (ts : List (Table n))
    (h : ts ∈ (uniformTables n k).support) : ts.length = k := by
  induction k generalizing ts with
  | zero =>
    simpa [uniformTables, PMF.support_pure] using h
  | succ k ih =>
    obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨rest,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    simp [ih _ hr]

theorem map_congr_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  apply bind_congr_support
  intro a ha
  simp [h a ha]

end PPSLattice.GarbRows

end FILE_GarbCoinWords

section FILE_GarbRedactedRows

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- A cell whose pad is independent of all other fields is uniformly random
after masking. This law can be applied inside an adaptive transcript kernel. -/
theorem uniform_replacement_cell {n : ℕ} (plaintext other : Label n) :
    (PMF.uniformOfFintype (Label n)).map (fun pad => xorLabel plaintext (xorLabel pad other)) =
      PMF.uniformOfFintype (Label n) := by
  let e := (xorEquiv other).trans (xorEquiv plaintext)
  have he (x : Label n) : xorLabel plaintext (xorLabel x other) = e x := by
    funext i
    cases h₁ : plaintext i <;> cases h₂ : other i <;> cases h₃ : x i <;>
      simp [xorLabel,xorEquiv,e,h₁,h₂,h₃]
  simpa only [he] using UniformCoins.map_equiv e

end PPSLattice.GarbRows

end FILE_GarbRedactedRows

section FILE_GarbHybridCells

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem scoped_cell (gs : List FixedTopology.Gate) (base : ℕ) (i : Fin gs.length)
    (h : FixedTopology.WellScoped base gs) : gs[i].left < base+i.val ∧ gs[i].right < base+i.val := by
  induction gs generalizing base with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    obtain ⟨hl,hr,hs⟩ := h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using And.intro hl hr
    · have h' := ih (base+1) j hs
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

private theorem rank_bound (r : Row) : rowNumber r < 4 := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem rank_injective (r q : Row) (h : rowNumber r = rowNumber q) : r=q := by
  rcases r with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [rowNumber]

theorem cellNumber_inj {i j : ℕ} {r q : Row} (h : cellNumber i r = cellNumber j q) :
    i=j ∧ r=q := by
  have hr := rank_bound r
  have hq := rank_bound q
  unfold cellNumber at h
  have hi : i=j := by omega
  exact ⟨hi,rank_injective r q (by omega)⟩

/-- One inactive row contains at least one pad keyed by the non-reachable
side of a well-scoped source wire. Select that port in the public order. -/
def hiddenPortAt {n : ℕ} (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (i : Fin gs.length) (r : Row) : Bool :=
  let prior := FixedTopology.run start (gs.take i.val)
  let g := gs[i]
  decide (xor r.1 (K g.left).flip = prior.getD g.left false)

end PPSLattice.GarbRows

end FILE_GarbHybridCells

section FILE_GarbNativeOracle

set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

theorem replayLookup_exact (q : Str) (log : Memo) :
    replayLookup q log = (log.lookup q).getD [] := by
  induction log with
  | nil => rfl
  | cons a log ih =>
    obtain ⟨j,v⟩ := a
    by_cases h : j=q
    · subst j
      simp [replayLookup,List.lookup_cons]
    · have hb : (q == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simpa [replayLookup,List.lookup_cons,h,hb] using ih

theorem nativeOraclePad_exact (F : PRFFamily) (nField raw coins : Str) (ell : ℕ)
    (nonce : Str) (slot : ℕ) (hidden : Bool) (log : Memo) (i : ℕ)
    (r : Row) (port : Bool) (w : ℕ) (side : Bool) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    let oracle := fun address => readLabel (n+1) (replayLookup address log)
    nativeOraclePad (prfWord F) ((nField,raw,coins,ell,nonce),slot,hidden,log) (encNat i) r port w side =
      List.ofFn (addressedPad (F n) K slot hidden oracle w side (padAddress nonce i r port)) := by
  unfold nativeOraclePad addressedPad
  dsimp only
  split
  · rw [sliceWidth_exact _ _ _ _ (by
      simpa using Nat.succ_le_succ (BeyondDS.decNat_le_length nField))]
    simp only [Nat.zero_add]
    rfl
  · rw [prfWord_args,nativeFullWire_exact]
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    have hn := readLabel_ofFn_append (wireLabel (K w) side) []
    rw [List.append_nil] at hn
    have hk : readLabel n (List.ofFn (wireLabel (K w) side)) = (K w).key side := by
      funext k
      have hh := congrFun hn k.castSucc
      simpa [readLabel,wireLabel] using hh
    change List.ofFn (F n (readLabel n (List.ofFn (wireLabel (K w) side)))
      (nativeAddress nonce (encNat i) r port)) = _
    rw [hk]
    rfl

end PPSLattice.GarbRows

end FILE_GarbNativeOracle

section FILE_GarbNativeMoves

set_option autoImplicit false
set_option maxHeartbeats 1700000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

@[simp] theorem canonicalUnary_exact (w : Str) : canonicalUnary w = encNat (BeyondDS.decNat w) := by
  rw [canonicalUnary,boundedReplicate_of_le _ _ _ (BeyondDS.decNat_le_length w)]
  rfl

theorem canonicalCircuit_exact (w : Str) :
    canonicalCircuit w = (⟨(nativeCircuit w).1,(nativeCircuit w).2⟩ : RestrictedDec.Circuit).code := by
  have hg : canonicalGate = (fun w => BeyondDS.tup [
      encNat (BeyondDS.decNat ((BeyondDS.untup w).getD 0 [])),
      encNat (BeyondDS.decNat ((BeyondDS.untup w).getD 1 []))]) := by
    funext w
    simp [canonicalGate]
  have hu : canonicalUnary = (fun w => encNat (BeyondDS.decNat w)) :=
    funext canonicalUnary_exact
  simp [canonicalCircuit,hg,hu,nativeCircuit,RestrictedDec.Circuit.code,List.map_map,Function.comp_def]

theorem decCircuit_native (w : Str) :
    RestrictedDec.decCircuit w =
      if circuitAdmissible w then some ⟨(nativeCircuit w).1,(nativeCircuit w).2⟩ else none := by
  simp [RestrictedDec.decCircuit,circuitAdmissible,canonicalCircuit_exact,nativeCircuit]

end PPSLattice.GarbRows

end FILE_GarbNativeMoves

section FILE_GarbNativeClear

set_option autoImplicit false
set_option maxHeartbeats 1300000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem clearTape_exact (gs : List FixedTopology.GateCode) (x : Str) :
    gs.foldl (fun tape g => clearStep (tape,g)) x =
      FixedTopology.run x (gs.map FixedTopology.interpret) := by
  simp [clearStep,FixedTopology.run,List.foldl_map,Function.comp_def]

end PPSLattice.GarbRows

end FILE_GarbNativeClear

section FILE_GarbNativeOracleRows

set_option autoImplicit false
set_option maxHeartbeats 1800000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem nativeOracleRow_exact (F : PRFFamily) (nField raw coins : Str) (base : ℕ)
    (nonce : Str) (slot : ℕ) (hidden : Bool) (log : UniformPRF.Memo) (i : ℕ)
    (g : FixedTopology.GateCode) (r : Row) :
    let n := BeyondDS.decNat nField
    let K := fullKey n base raw coins
    let oracle := fun address => readLabel (n+1) (replayLookup address log)
    nativeOracleRow (prfWord F) ((nField,raw,coins,base,nonce),slot,hidden,log)
        (encNat i) (base+i) g r =
      List.ofFn (realOracleRow (F n) nonce K slot hidden oracle base i (FixedTopology.interpret g) r) := by
  unfold nativeOracleRow nativeGateSide realOracleRow
  simp only [nativeOraclePad_exact,nativeFlip_exact,nativeFullWire_exact,rawXor_ofFn]
  rfl

end PPSLattice.GarbRows

end FILE_GarbNativeOracleRows

section FILE_GarbNativeTarget

set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem read_port_prefix (x : Str) (gs : List FixedTopology.Gate) (i : Fin gs.length)
    (w : ℕ) (hw : w < x.length+i.val) :
    (FixedTopology.run x (gs.take i.val)).getD w false = (FixedTopology.run x gs).getD w false := by
  have hLen : (FixedTopology.run x (gs.take i.val)).length=x.length+i.val := by
    rw [FixedTopology.run_length,List.length_take,Nat.min_eq_left i.isLt.le]
  have hh := FixedTopology.getD_run_of_lt (FixedTopology.run x (gs.take i.val)) (gs.drop i.val) w (hLen ▸ hw)
  rw [← FixedTopology.run_append,List.take_append_drop] at hh
  exact hh.symm

private theorem target_bits (r : Row) (fL fR xL xR : Bool) (wL wR : ℕ) :
    (if xor r.1 fL=xL then (decide (xor r.2 fR ≠ xR),true,wR,xor r.2 fR)
      else (true,false,wL,xor r.1 fL)) =
    (decide (r ≠ (xor xL fL,xor xR fR)),decide (xor r.1 fL=xL),
      (if decide (xor r.1 fL=xL) then (wR,xor r.2 fR) else (wL,xor r.1 fL)).1,
      (if decide (xor r.1 fL=xL) then (wR,xor r.2 fR) else (wL,xor r.1 fL)).2) := by
  obtain ⟨a,b⟩ := r
  cases a <;> cases b <;> cases fL <;> cases fR <;> cases xL <;> cases xR <;> simp

/-- The decision is based only on clear values and permutation bits, so it
can be made before reading the marked oracle pad. -/
theorem nativeTarget_exact (nField raw coins nonce : Str) (ell : ℕ)
    (x : Str) (gs : List FixedTopology.GateCode) (i : Fin gs.length) (r : Row)
    (h : FixedTopology.WellScoped x.length (gs.map FixedTopology.interpret)) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    let G := gs.map FixedTopology.interpret
    let j : Fin G.length := ⟨i.val,by simpa [G] using i.isLt⟩
    let port := hiddenPortAt K x G j r
    let key := portKeyAt K G j r port
    nativeTarget (nField,raw,coins,ell,nonce) (FixedTopology.run x G) gs[i] r =
      (decide (r ≠ activeRowAt K x G j),port,key.1,key.2) := by
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw coins
  let G := gs.map FixedTopology.interpret
  let j : Fin G.length := ⟨i.val,by simpa [G] using i.isLt⟩
  let port := hiddenPortAt K x G j r
  let key := portKeyAt K G j r port
  change nativeTarget (nField,raw,coins,ell,nonce) (FixedTopology.run x G) gs[i] r =
    (decide (r ≠ activeRowAt K x G j),port,key.1,key.2)
  have hg : G[j] = FixedTopology.interpret gs[i] := by
    change (gs.map FixedTopology.interpret)[i.val]'(by simpa using i.isLt) =
      FixedTopology.interpret gs[i]
    rw [List.getElem_map]
    rfl
  have hScope := scoped_cell G x.length j h
  have hl := read_port_prefix x G j G[j].left hScope.1
  have hr := read_port_prefix x G j G[j].right hScope.2
  rw [hg] at hl hr
  change (FixedTopology.run x (G.take j.val)).getD gs[i].1 false =
    (FixedTopology.run x G).getD gs[i].1 false at hl
  change (FixedTopology.run x (G.take j.val)).getD gs[i].2.1 false =
    (FixedTopology.run x G).getD gs[i].2.1 false at hr
  unfold key nativeTarget nativeGateSide portKeyAt
  simp only [port,hiddenPortAt,activeRowAt,nativeFlip_exact,hg,wireLabel_color,FixedTopology.interpret,hl,hr,row]
  exact target_bits r (K gs[i].1).flip (K gs[i].2.1).flip
    ((FixedTopology.run x G).getD gs[i].1 false) ((FixedTopology.run x G).getD gs[i].2.1 false)
    gs[i].1 gs[i].2.1

end PPSLattice.GarbRows

end FILE_GarbNativeTarget

section FILE_GarbHybridTape

set_option autoImplicit false
set_option maxHeartbeats 1800000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem uniformTables_fromTape (n k : ℕ) :
    (AvgPHETH.uniformDist (4*n*k)).map (readTables n k) = uniformTables n k := by
  rw [← uniformTables_word n k,PMF.map_comp]
  have h := map_congr_support (uniformTables n k)
    (readTables n k ∘ fun ts => ts.flatMap tableWord) id (fun ts hs => by
      have hk := uniformTables_support_length n k ts hs
      simp only [Function.comp_apply,id]
      rw [← hk]
      simpa using (readTables_encoded ts []))
  rw [h,PMF.map_id]

end PPSLattice.GarbRows

end FILE_GarbHybridTape

section FILE_GarbNativeHybridRow

set_option autoImplicit false
set_option maxHeartbeats 2200000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem readTables_at {n count : ℕ} (raw : Str) (i : Fin count) :
    (readTables n count raw).getD i.val (fun _ _ => false) =
      (tableBits n).symm (readLabel (4*n) (raw.drop (4*n*i.val))) := by
  induction count generalizing raw with
  | zero => exact Fin.elim0 i
  | succ count ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have h := ih (raw.drop (4*n)) j
      simpa only [Fin.val_succ,readTables,List.getD_cons_succ,List.drop_drop,Nat.mul_succ,Nat.add_comm] using h

private theorem rowFromTape {n count : ℕ} (raw clock : Str) (i : Fin count) (r : Row)
    (h : n ≤ clock.length) :
    sliceWidth clock raw (n*cellNumber i.val r) n =
      List.ofFn ((readTables n count raw).getD i.val (fun _ _ => false) r) := by
  rw [sliceWidth_exact _ _ _ _ h,readTables_at]
  congr 1
  funext j
  simp only [tableBits_symm_index,readLabel,List.getD_eq_getElem?_getD,List.getElem?_drop,
    cellNumber,tableIndex_val]
  have hJ : n*(4*i.val+rowNumber r)+j.val = 4*n*i.val+(j.val+n*rowNumber r) := by ring
  rw [hJ]

/-- Every emitted native row is the exact semantic partially redacted row
for these compiled gates, including independent tape padding on short words. -/
theorem nativeHybridRow_exact (F : PRFFamily) (nField raw coins nonce : Str) (ell : ℕ)
    (slot : ℕ) (side : Bool) (log : UniformPRF.Memo)
    (x : Str) (gates : List FixedTopology.GateCode) (i : Fin gates.length) (r : Row)
    (cut : ℕ) (rowTape clock : Str) (hIx : i.val ≤ clock.length)
    (hScoped : FixedTopology.WellScoped x.length (gates.map FixedTopology.interpret))
    (hInput : x.length=ell) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    let gs := gates.map FixedTopology.interpret
    let j : Fin gs.length := ⟨i.val,by simpa [gs] using i.isLt⟩
    let O := fun addr => readLabel (n+1) (replayLookup addr log)
    let rnd := (readTables (n+1) gates.length rowTape).getD i.val (fun _ _ => false)
    nativeHybridRow (prfWord F) (((nField,raw,coins,ell,nonce),slot,side,log),
      FixedTopology.run x gs,rowTape,cut,clock) i.val gates[i] r =
      List.ofFn (oracleHybridTable (F n) nonce K x gs slot side O cut j rnd r) := by
  dsimp only
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw coins
  let gs := gates.map FixedTopology.interpret
  let j : Fin gs.length := ⟨i.val,by simpa [gs] using i.isLt⟩
  have ht := congrArg (fun z : Bool × Bool × ℕ × Bool => z.1)
    (nativeTarget_exact nField raw coins nonce ell x gates i r hScoped)
  change (nativeTarget (nField,raw,coins,ell,nonce) (FixedTopology.run x gs) gates[i] r).1 =
    decide (r ≠ activeRowAt K x gs j) at ht
  have hg : gs[j] = FixedTopology.interpret gates[i] := by
    change (gates.map FixedTopology.interpret)[i.val]'(by simpa using i.isLt) = _
    rw [List.getElem_map]
    rfl
  unfold nativeHybridRow oracleHybridTable
  dsimp only
  rw [ht,← Bool.decide_and]
  let cond := cellNumber i.val r < cut ∧ r ≠ activeRowAt K x gs j
  change (if decide cond then _ else _) = List.ofFn (if cond then _ else _)
  by_cases hc : cond
  · rw [if_pos (decide_eq_true hc),if_pos hc]
    have hWidth : n+1 ≤ (false::nField).length :=
      Nat.succ_le_succ (BeyondDS.decNat_le_length nField)
    exact rowFromTape rowTape (false::nField) i r hWidth
  · have hFalse : ¬ decide cond = true := by simp only [decide_eq_true_eq,hc,not_false_eq_true]
    rw [if_neg hFalse,if_neg hc,boundedReplicate_of_le _ _ _ hIx]
    change nativeOracleRow (prfWord F) ((nField,raw,coins,ell,nonce),slot,side,log)
      (encNat i.val) (ell+i.val) gates[i] r = _
    rw [nativeOracleRow_exact,hInput,hg]

end PPSLattice.GarbRows

end FILE_GarbNativeHybridRow

section FILE_GarbCircuitReplay

set_option autoImplicit false
set_option maxHeartbeats 1700000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def renderOracleCircuit {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (slot : ℕ) (side : Bool) (O : Str → Label (n+1)) (cut : ℕ)
    (randomRows : List (Table (n+1))) : Str :=
  let cells := List.ofFn fun i : Fin gs.length =>
    oracleHybridTable F nonce K start gs slot side O cut i (randomRows.getD i.val (fun _ _ => false))
  nonce ++ cells.flatMap tableWord ++ realOutputMasks K outs

end PPSLattice.GarbRows

end FILE_GarbCircuitReplay

section FILE_GarbNativeHybridBits

set_option autoImplicit false
set_option maxHeartbeats 3200000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem nativeHybridBits_exact (F : PRFFamily) (nField raw coins nonce : Str) (ell : ℕ)
    (slot : ℕ) (side : Bool) (log : UniformPRF.Memo)
    (x : Str) (gates : List FixedTopology.GateCode) (outs : List ℕ) (cut : ℕ)
    (rowTape clock : Str) (hClock : gates.length ≤ clock.length)
    (hScope : FixedTopology.WellScoped x.length (gates.map FixedTopology.interpret)) (hx : x.length=ell) :
    let n := BeyondDS.decNat nField
    let K := fullKey n ell raw coins
    let gs := gates.map FixedTopology.interpret
    let O := fun addr => readLabel (n+1) (replayLookup addr log)
    nativeHybridBits (prfWord F) (((nField,raw,coins,ell,nonce),slot,side,log),
      FixedTopology.run x gs,rowTape,cut,clock) gates outs =
      renderOracleCircuit (F n) nonce K x gs outs slot side O cut (readTables (n+1) gates.length rowTape) := by
  let n := BeyondDS.decNat nField
  let K := fullKey n ell raw coins
  let gs := gates.map FixedTopology.interpret
  let O := fun addr => readLabel (n+1) (replayLookup addr log)
  let rnd := readTables (n+1) gates.length rowTape
  let job : RenderContext := (((nField,raw,coins,ell,nonce),slot,side,log),
      FixedTopology.run x gs,rowTape,cut,clock)
  let tables := List.ofFn fun i : Fin gs.length =>
    oracleHybridTable (F n) nonce K x gs slot side O cut i (rnd.getD i.val (fun _ _ => false))
  have hWords : gates.mapIdx (nativeHybridTableWord (prfWord F) job) =
      tables.map tableWord := by
    apply List.ext_getElem
    · simp [tables,gs]
    · intro k h₁ h₂
      have hk : k < gates.length := by simpa only [List.length_mapIdx] using h₁
      let i : Fin gates.length := ⟨k,hk⟩
      simp only [List.getElem_mapIdx,tables,List.getElem_map,List.getElem_ofFn]
      rw [tableWord_rows]
      unfold nativeHybridTableWord
      congr 1
      funext r
      exact nativeHybridRow_exact F nField raw coins nonce ell slot side log x gates i r cut rowTape clock
        (hk.le.trans hClock) hScope hx
  change nativeHybridBits (prfWord F) job gates outs = _
  unfold nativeHybridBits nativeHybridPayload renderOracleCircuit
  change nonce ++ (gates.mapIdx (nativeHybridTableWord (prfWord F) job)).flatten ++
    outs.map (nativeFlip nField raw coins ell) =
    nonce ++ tables.flatMap tableWord ++ realOutputMasks K outs
  have hFlip : nativeFlip nField raw coins ell = (fun j => (K j).flip) := by
    funext j
    exact nativeFlip_exact nField raw coins ell j
  simp only [hWords,hFlip,List.flatMap_def,realOutputMasks]

end PPSLattice.GarbRows

end FILE_GarbNativeHybridBits

section FILE_GarbOracleDomain

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev PadIndex (nonceCount gateCount : ℕ) := Fin nonceCount × (Fin gateCount × Row × Bool)

/-- For a fixed pool of nonces and size cap, enumerate the only addresses
the adaptive circuit transcript can touch. The pool is fixed before replay. -/
def indexedAddress {n k g : ℕ} (nonces : Fin k → Label n) (i : PadIndex k g) : Str :=
  padAddress (List.ofFn (nonces i.1)) i.2.1.val i.2.2.1 i.2.2.2

theorem indexedAddress_injective {n k g : ℕ} (nonces : Fin k → Label n)
    (h : Function.Injective nonces) : Function.Injective (@indexedAddress n k g nonces) := by
  rintro ⟨i,j,r,p⟩ ⟨i',j',r',p'⟩ he
  obtain ⟨hI,hJ,hR,hP⟩ := padAddress_inj (show
    padAddress (List.ofFn (nonces i)) j.val r p =
      padAddress (List.ofFn (nonces i')) j'.val r' p' from he)
  have hi := h (List.ofFn_injective hI)
  obtain rfl : j=j' := Fin.ext hJ
  subst i' r' p'
  rfl

end PPSLattice.GarbRows

namespace PPSLattice.UniformPRF

open GarbRows

/-- Query a public finite list and record the replies before local replay.
The oracle can use the earlier terms of the table in a lazy ideal simulation. -/
noncomputable def collect (answer : Memo → Str → PMF Str) :
    List Str → Memo → PMF Memo
  | [], seen => PMF.pure seen
  | q::qs, seen => (answer seen q).bind fun w => collect answer qs ((q,w)::seen)

end PPSLattice.UniformPRF

end FILE_GarbOracleDomain

section FILE_GarbBatchReplayLaw

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity
open PPSLattice.GarbRows

namespace PPSLattice.UniformPRF

@[simp] theorem decode_emitQuery (q : Str) : decodeMove (emitQuery q) = .query q := by
  simp [decodeMove,emitQuery]

@[simp] theorem decode_emitFinish (b : Bool) : decodeMove (emitFinish b) = .finish b := by
  simp [decodeMove,emitFinish]

/-- Separate the oracle's own memo from the observer's accumulated transcript.
Real and lazy-random oracles can then use the same collection procedure. -/
noncomputable def collectWithMemo (step : Memo → Str → PMF (Memo × Str)) :
    List Str → Memo → Memo → PMF Memo
  | [],_,log => PMF.pure log
  | q::qs,seen,log => (step seen q).bind fun out =>
    collectWithMemo step qs out.1 ((q,out.2)::log)

private theorem lookup_none_of_notMem (seen : Memo) (q : Str)
    (h : q ∉ seen.map Prod.fst) : seen.lookup q = none := by
  induction seen with
  | nil => rfl
  | cons a seen ih =>
    obtain ⟨u,v⟩ := a
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [List.lookup_cons,beq_eq_false_iff_ne.mpr h.1]
    exact ih h.2

theorem collectWithMemo_ideal_fresh (n : ℕ) (qs : List Str) (log : Memo)
    (hn : qs.Nodup) (hf : ∀ q ∈ qs, q ∉ log.map Prod.fst) :
    collectWithMemo (randomResponse n) qs log log =
      collect (fun _ _ => AvgPHETH.uniformDist (n+1)) qs log := by
  induction qs generalizing log with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hHead,hTail⟩ := List.nodup_cons.mp hn
    have hl := lookup_none_of_notMem log q (hf q (by simp))
    simp only [collectWithMemo,randomResponse,hl,PMF.bind_map,Function.comp_def,collect]
    congr 1
    funext w
    apply ih _ hTail
    intro u hu
    have he : u ≠ q := fun e => hHead (e ▸ hu)
    simp [he,hf u (List.mem_cons_of_mem _ hu)]

structure BatchFrame where
  context : Str
  requests : List Str

abbrev FrameInvariant := Str → Str → List Str → Memo → Prop

/-- After the initial sample, the replay is a deterministic sequence of
queries. Only reachable serialized states and legal oracle replies are
required, so this contract permits finite activation truncation. -/
structure BatchTransitions (A : RestrictedDec.Adversary) (n : ℕ)
    (prepare : PMF BatchFrame) (pack : Str → Str → List Str → Memo → Str)
    (finish : Str → Memo → Bool) (good : FrameInvariant) : Prop where
  initial : A.activate n [] [] = prepare.map (fun frame =>
    match frame.requests with
    | [] => ([],emitFinish (finish frame.context []))
    | q::qs => (pack frame.context q qs [],emitQuery q))
  initial_good : ∀ frame ∈ prepare.support, ∀ q qs,
    frame.requests=q::qs → good frame.context q qs []
  resume : ∀ context q qs log reply, good context q qs log → reply.length=n+1 →
    A.activate n (pack context q qs log) reply = PMF.pure
      (let log' := (q,reply)::log
       match qs with
       | [] => ([],emitFinish (finish context log'))
       | q'::more => (pack context q' more log',emitQuery q'))
  preserve : ∀ context q q' qs log reply, good context q (q'::qs) log → reply.length=n+1 →
    good context q' qs ((q,reply)::log)

def SizedMemo (n : ℕ) (seen : Memo) : Prop := ∀ e ∈ seen, e.2.length=n+1

def SizedResponse (n : ℕ) (step : Memo → Str → PMF (Memo × Str)) : Prop :=
  ∀ seen q out, SizedMemo n seen → out ∈ (step seen q).support →
    out.2.length=n+1 ∧ SizedMemo n out.1

private theorem mem_of_lookup_some (seen : Memo) (q w : Str) (h : seen.lookup q=some w) :
    (q,w) ∈ seen := by
  induction seen with
  | nil => contradiction
  | cons p tail ih =>
    obtain ⟨u,v⟩ := p
    by_cases hq : q=u
    · subst u
      simp only [List.lookup_cons,beq_self_eq_true,Option.some.injEq] at h
      subst v
      simp
    · have hq' : (q == u) = false := beq_eq_false_iff_ne.mpr hq
      rw [List.lookup_cons,hq'] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem sizedResponse_ideal (n : ℕ) : SizedResponse n (randomResponse n) := by
  intro seen q out hSeen hOut
  cases h : seen.lookup q with
  | some w =>
    have hEq : out=(seen,w) := by simpa [randomResponse,h] using hOut
    rw [hEq]
    exact ⟨hSeen (q,w) (mem_of_lookup_some seen q w h),hSeen⟩
  | none =>
    rw [randomResponse,h] at hOut
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hOut
    have hlen : w.length=n+1 := GarbRows.uniform_length _ _ hw
    refine ⟨hlen,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact hlen
    · exact hSeen _ hp

private theorem oracleRun_batch_tail (A : RestrictedDec.Adversary) (n : ℕ)
    (step : Memo → Str → PMF (Memo × Str))
    (stepLen : SizedResponse n step)
    (prepare : PMF BatchFrame) (pack : Str → Str → List Str → Memo → Str)
    (finish : Str → Memo → Bool) (good : FrameInvariant) (h : BatchTransitions A n prepare pack finish good)
    (context q : Str) (qs : List Str) (log seen : Memo) (reply : Str) (fuel : ℕ)
    (hfuel : qs.length+1 ≤ fuel) (hgood : good context q qs log) (hlen : reply.length=n+1) (hseen : SizedMemo n seen) :
    oracleRun A n step fuel seen (pack context q qs log) reply =
      (collectWithMemo step qs seen ((q,reply)::log)).map (finish context) := by
  induction qs generalizing q log seen reply fuel with
  | nil =>
    obtain ⟨k,rfl⟩ : ∃ k, fuel=k+1 := ⟨fuel-1,by simp at hfuel; omega⟩
    simp only [oracleRun,h.resume _ _ _ _ _ hgood hlen,PMF.pure_bind,decode_emitFinish,collectWithMemo,PMF.pure_map]
  | cons query qs ih =>
    obtain ⟨k,rfl⟩ : ∃ k, fuel=k+1 := ⟨fuel-1,by simp at hfuel; omega⟩
    simp only [oracleRun,h.resume _ _ _ _ _ hgood hlen,PMF.pure_bind,decode_emitQuery,collectWithMemo,PMF.map_bind]
    apply bind_congr_support
    intro out hs
    exact ih query ((q,reply)::log) out.1 out.2 k (by simpa using hfuel)
      (h.preserve _ _ _ _ _ _ hgood hlen) (stepLen seen query out hseen hs).1
      (stepLen seen query out hseen hs).2

theorem oracleRun_batch (A : RestrictedDec.Adversary) (n : ℕ)
    (step : Memo → Str → PMF (Memo × Str))
    (stepLen : SizedResponse n step)
    (prepare : PMF BatchFrame) (pack : Str → Str → List Str → Memo → Str)
    (finish : Str → Memo → Bool) (good : FrameInvariant) (h : BatchTransitions A n prepare pack finish good)
    (fuel : ℕ) (hfuel : ∀ frame ∈ prepare.support, frame.requests.length ≤ fuel) :
    oracleRun A n step (fuel+1) [] [] [] =
      prepare.bind fun frame =>
        (collectWithMemo step frame.requests [] []).map (finish frame.context) := by
  rw [oracleRun,h.initial,PMF.bind_map]
  apply bind_congr_support
  intro frame hFrame
  cases hw : frame.requests with
  | nil => simp [hw,Function.comp_def,collectWithMemo,PMF.pure_map]
  | cons q qs =>
    simp only [hw,Function.comp_def,decode_emitQuery,collectWithMemo,PMF.map_bind]
    apply bind_congr_support
    intro out hs
    have hEmpty : SizedMemo n [] := by simp [SizedMemo]
    obtain ⟨hlen,hseen⟩ := stepLen [] q out hEmpty hs
    exact oracleRun_batch_tail A n step stepLen prepare pack finish good h frame.context q qs [] out.1 out.2 fuel
      (by simpa [hw] using hfuel frame hFrame) (h.initial_good frame hFrame q qs hw) hlen hseen

end PPSLattice.UniformPRF

end FILE_GarbBatchReplayLaw

section FILE_GarbNativeBatch

set_option autoImplicit false
set_option maxHeartbeats 2700000
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

@[simp] theorem decodeMemo_word (log : Memo) : decodeMemo (memoWord log) = log := by
  unfold decodeMemo memoWord
  rw [BeyondDS.untup_tup_checked]
  simp [List.map_map,Function.comp_def]

theorem batchStep_initial (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (nField coins : Str) :
    batchStep prepare finish (BeyondDS.tup [nField,[],[],coins]) =
      let frame := prepare (nField,coins)
      batchContinue finish frame.1 frame.2 [] := by simp [batchStep]

theorem batchStep_resume (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (nField coins ctx q : Str) (qs : List Str) (log : Memo) (reply : Str) :
    batchStep prepare finish (BeyondDS.tup [nField,batchPack ctx q qs log,reply,coins]) =
      batchContinue finish ctx qs ((q,reply)::log) := by
  have h : (batchPack ctx q qs log).isEmpty = false := by
    unfold batchPack
    cases ctx <;> rfl
  unfold batchStep
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,h,Bool.false_eq_true,if_false]
  simp [batchPack]

end PPSLattice.UniformPRF

end FILE_GarbNativeBatch

section FILE_GarbLocalReplies

set_option autoImplicit false
set_option maxHeartbeats 6500000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

theorem requestPlan_exact (p : ReplyRequest) (C : RestrictedDec.Circuit)
    (hC : RestrictedDec.decCircuit p.2.2.2 = some C)
    (he : BeyondDS.decNat (replayField p.1 3) ≤ (replayField p.1 13).length)
    (hs : BeyondDS.decNat (replayField p.1 2) ≤ (replayField p.1 13).length) :
    ((requestPlan p).1.map FixedTopology.interpret,(requestPlan p).2) =
      FixedTopology.compile (BeyondDS.decNat (replayField p.1 3))
        (BeyondDS.decNat (replayField p.1 2)) C := by
  let D : RestrictedDec.Circuit := ⟨(nativeCircuit p.2.2.2).1,(nativeCircuit p.2.2.2).2⟩
  rw [decCircuit_native] at hC
  change (if circuitAdmissible p.2.2.2 then some D else none) = some C at hC
  have hD : D=C := by split at hC <;> first | exact Option.some.inj hC | contradiction
  have hPair : nativeCircuit p.2.2.2=(C.gates,C.outs) := by
    change (D.gates,D.outs)=_
    rw [hD]
  unfold requestPlan
  rw [hPair]
  exact FixedTopology.nativePlan_exact (replayField p.1 13)
    (BeyondDS.decNat (replayField p.1 3)) (BeyondDS.decNat (replayField p.1 2)) C he hs

/-- On a legal replay command the native renderer evaluates the exact
compiled oracle circuit, with no additional choice of pads or nonce. -/
theorem renderRequest_exact (F : PRFFamily) (p : ReplyRequest) (challenge : Bool)
    (x : Str) (C : RestrictedDec.Circuit) (hC : RestrictedDec.decCircuit p.2.2.2=some C)
    (he : BeyondDS.decNat (replayField p.1 3) ≤ (replayField p.1 13).length)
    (hs : BeyondDS.decNat (replayField p.1 2) ≤ (replayField p.1 13).length)
    (hc : (requestPlan p).1.length ≤ (replayField p.1 13).length)
    (hx : x.length=BeyondDS.decNat (replayField p.1 3))
    (hu : 0 < x.length)
    (hX : x = if challenge then replayField p.2.1 2
      else boundedReplicate (replayField p.1 13) (BeyondDS.decNat (replayField p.1 3)) false) :
    let plan := FixedTopology.compile (BeyondDS.decNat (replayField p.1 3))
      (BeyondDS.decNat (replayField p.1 2)) C
    let job := requestJob p challenge
    let context := job.1.1
    let n := BeyondDS.decNat context.1
    let K := fullKey n context.2.2.2.1 context.2.1 context.2.2.1
    let O := fun addr => readLabel (n+1) (replayLookup addr job.1.2.2.2)
    renderRequest (prfWord F) p challenge =
      renderOracleCircuit (F n) context.2.2.2.2 K x plan.1 plan.2 job.1.2.1 job.1.2.2.1 O
        job.2.2.2.1 (readTables (n+1) plan.1.length job.2.2.1) := by
  let plan := FixedTopology.compile (BeyondDS.decNat (replayField p.1 3))
    (BeyondDS.decNat (replayField p.1 2)) C
  have hp := requestPlan_exact p C hC he hs
  have hGate : (requestPlan p).1.map FixedTopology.interpret=plan.1 := congrArg Prod.fst hp
  have hOut : (requestPlan p).2=plan.2 := congrArg Prod.snd hp
  have hLen : (requestPlan p).1.length=plan.1.length := by
    simpa using congrArg List.length hGate
  have hClear : requestClear p challenge=FixedTopology.run x ((requestPlan p).1.map FixedTopology.interpret) := by
    unfold requestClear
    rw [← hX,clearTape_exact]
  have hScope : FixedTopology.WellScoped x.length ((requestPlan p).1.map FixedTopology.interpret) := by
    rw [hGate,hx]
    exact (FixedTopology.compile_wellScoped _ _ C (hx ▸ hu)).1
  let job := requestJob p challenge
  let context := job.1.1
  have hBase : context.2.2.2.1 = BeyondDS.decNat (replayField p.1 3) := rfl
  dsimp only [renderRequest]
  change nativeHybridBits (prfWord F) job (requestPlan p).1 (requestPlan p).2 = _
  have hm := nativeHybridBits_exact F context.1 context.2.1 context.2.2.1 context.2.2.2.2 context.2.2.2.1
    job.1.2.1 job.1.2.2.1 job.1.2.2.2 x (requestPlan p).1 (requestPlan p).2
    job.2.2.2.1 job.2.2.1 job.2.2.2.2 hc hScope (hx.trans hBase.symm)
  have hJob : ((job.1,FixedTopology.run x ((requestPlan p).1.map FixedTopology.interpret),
      job.2.2.1,job.2.2.2.1,job.2.2.2.2) : RenderContext)=job := by
    rw [← hClear]
    rfl
  change nativeHybridBits (prfWord F)
    (job.1,FixedTopology.run x ((requestPlan p).1.map FixedTopology.interpret),
      job.2.2.1,job.2.2.2.1,job.2.2.2.2) (requestPlan p).1 (requestPlan p).2 = _ at hm
  rw [hJob] at hm
  simpa only [hGate,hOut,hLen] using hm

end PPSLattice.GarbRows

end FILE_GarbLocalReplies

section FILE_FiniteOracleTable

open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice.FiniteOracleTable

theorem map_uniform_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply,tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have h : b ≠ e a := fun h => ha (e.injective (h.symm.trans (e.apply_symm_apply b).symm))
    simp [h]

theorem uniform_prod_eq_bind {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    PMF.uniformOfFintype (α × β) = (PMF.uniformOfFintype α).bind
      (fun a => (PMF.uniformOfFintype β).map (fun b => (a,b))) := by
  classical
  ext x
  rcases x with ⟨a,b⟩
  simp only [PMF.bind_apply,PMF.map_apply,tsum_fintype,PMF.uniformOfFintype_apply,
    Fintype.card_prod,Nat.cast_mul,Prod.mk.injEq]
  have hInner (a' : α) : (∑ j : β,
      if a = a' ∧ b = j then ((Fintype.card β : ℝ≥0∞)⁻¹) else 0) =
        if a = a' then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h : a = a' <;> simp [h]
  simp only [hInner,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))

/-- Resampling one cell independently from a uniform finite table preserves
its full uniform law, including the independently uniform other cells. -/
theorem uniform_table_resample {κ α : Type} [Fintype κ] [DecidableEq κ]
    [Fintype α] [Nonempty α] (index : κ) :
    (PMF.uniformOfFintype α).bind (fun v =>
      (PMF.uniformOfFintype (κ → α)).map fun table => Function.update table index v) =
      PMF.uniformOfFintype (κ → α) := by
  classical
  let Rem := {j : κ // j ≠ index}
  let e : (κ → α) ≃ α × (Rem → α) := Equiv.funSplitAt index α
  let all := PMF.uniformOfFintype (κ → α)
  let prior := PMF.uniformOfFintype α
  let rem := PMF.uniformOfFintype (Rem → α)
  have hTable : (prior.bind fun a => rem.map fun b => e.symm (a,b)) = all := by
    change _ = PMF.uniformOfFintype (κ → α)
    rw [← map_uniform_equiv e.symm,uniform_prod_eq_bind,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def,prior,rem]
  have hOff : ∀ a b v, Function.update (e.symm (a,b)) index v = e.symm (v,b) := by
    intro a b v
    funext j
    by_cases h : j = index
    · subst j
      simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
    · simp [e,Equiv.funSplitAt,Equiv.piSplitAt,Function.update_of_ne,h]
  change (prior.bind fun v => all.map (fun table => Function.update table index v)) = all
  conv_lhs => rw [← hTable]
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,hOff,PMF.bind_const]
  exact hTable

/-- Fill all unread cells from a fresh independent uniform table. -/
def complete {κ α : Type} (read : κ → Option α) (table : κ → α) : κ → α :=
  fun k => (read k).getD (table k)

/-- Draws from a uniform completion of a partial table can be streamed one
unread cell at a time without changing the law of any subsequent computation. -/
theorem reveal_fresh {κ α β : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [Nonempty α]
    (read : κ → Option α) (index : κ) (hIndex : read index = none)
    (observe : α → (κ → α) → PMF β) :
    ((PMF.uniformOfFintype (κ → α)).bind fun table =>
      observe (table index) (complete read table)) =
    ((PMF.uniformOfFintype α).bind fun v => (PMF.uniformOfFintype (κ → α)).bind fun table =>
      observe v (complete (Function.update read index (some v)) table)) := by
  conv_lhs => rw [← uniform_table_resample index]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,Function.update_self]
  apply congrArg (PMF.bind (PMF.uniformOfFintype α))
  funext v
  apply congrArg (PMF.bind (PMF.uniformOfFintype (κ → α)))
  funext table
  congr 1
  funext j
  by_cases h : j = index
  · subst j
    simp [complete,hIndex]
  · simp [complete,Function.update_of_ne,h]

end PPSLattice.FiniteOracleTable

end FILE_FiniteOracleTable

section FILE_GarbGameBudgets

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows
open BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

private theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

private theorem untupAux_count_bound (cur w : Str) :
    (BeyondDS.untupAux cur w).length ≤ w.length := by
  match w with
  | [] => rfl
  | [_] => simp [BeyondDS.untupAux]
  | a :: b :: bits =>
    cases a <;> cases b
    · have h := untupAux_count_bound (false :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound [] bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound cur bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound (true :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
termination_by w.length

theorem decoded_circuit_outputs_le (code : Str) (C : RestrictedDec.Circuit)
    (h : RestrictedDec.decCircuit code=some C) : C.outs.length ≤ code.length := by
  unfold RestrictedDec.decCircuit at h
  dsimp only at h
  split at h
  · have h' := Option.some.inj h
    subst C
    have hb := (untupAux_count_bound [] ((BeyondDS.untup code).getD 1 [])).trans
        (untup_field_length_le code 1)
    simpa only [List.length_map,BeyondDS.untup] using hb
  · contradiction

theorem compile_cells_le (s ell budget : ℕ) (C : RestrictedDec.Circuit)
    (hs : s ≤ budget) (he : ell ≤ budget) (hm : C.outs.length ≤ budget) :
    4*(FixedTopology.compile ell s C).1.length ≤ cellCap budget := by
  rw [FixedTopology.compile_gateCount,FixedTopology.baseGateCount_closedForm,cellCap]
  have h₁ : 2*ell+s+2 ≤ 4*budget+2 := by omega
  have h₂ : ell+s+1 ≤ 2*budget+1 := by omega
  exact Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.mul_le_mul hs h₁) (Nat.mul_le_mul h₂ hm))

end PPSLattice.GarbRows

end FILE_GarbGameBudgets

section FILE_HILLGuessCoins

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice.HILLBridge

theorem two_pow_size_le (B : ℕ) : 2^B.size ≤ 2*(B+1) := by
  cases h : B.size with
  | zero => omega
  | succ k =>
    have hk : k < B.size := by rw [h]; omega
    have hb := Nat.lt_size.mp hk
    rw [pow_succ]
    omega

end PPSLattice.HILLBridge

end FILE_HILLGuessCoins

section FILE_GarbIdealReplay

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1950000

namespace PPSLattice.GarbRows

abbrev OracleBlock (κ : Type) (n : ℕ) := κ → Label n
abbrev OtherPads {κ : Type} (j : κ) (n : ℕ) := {i : κ // i ≠ j} → Label n

noncomputable def independentBlocks {α : Type} (p : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | k+1 => p.bind (fun a => (independentBlocks p k).map (a::·))

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

open UniformPRF FiniteOracleTable

/-- The typed cells at distinct query positions have the same joint law as
the finite log filled by the ideal oracle. The log retains the actual addresses. -/
theorem collect_finite_table {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (addr : κ → Str) (qs : List κ) (log : Memo) (read : κ → Option (Label (n+1)))
    (hn : qs.Nodup) (hr : ∀ q ∈ qs, read q = none) :
    collect (fun _ _ => AvgPHETH.uniformDist (n+1)) (qs.map addr) log =
    (PMF.uniformOfFintype (κ → Label (n+1))).map (fun table =>
      (qs.map (fun i => (addr i,List.ofFn (complete read table i)))).reverse ++ log) := by
  induction qs generalizing log read with
  | nil =>
    change PMF.pure log = (PMF.uniformOfFintype (κ → Label (n+1))).map (Function.const _ log)
    exact (PMF.map_const _ _).symm
  | cons q qs ih =>
    obtain ⟨h0,h1⟩ := List.nodup_cons.mp hn
    have hc : read q = none := hr q (by simp)
    let uniform := PMF.uniformOfFintype (κ → Label (n+1))
    let observe (r : Label (n+1)) (t : κ → Label (n+1)) :=
      PMF.pure ((qs.map fun i => (addr i,List.ofFn (t i))).reverse ++ (addr q,List.ofFn r)::log)
    change collect (fun _ _ => AvgPHETH.uniformDist (n+1)) ((q::qs).map addr) log =
      (uniform.map fun t => ((q::qs).map (fun i => (addr i,List.ofFn (complete read t i)))).reverse ++ log)
    have hEq (table : κ → Label (n+1)) :
        ((q::qs).map fun i => (addr i,List.ofFn (complete read table i))).reverse ++ log =
          (qs.map (fun i => (addr i,List.ofFn (complete read table i)))).reverse ++
          (addr q,List.ofFn (table q))::log := by
      simp [List.reverse_cons,List.append_assoc,complete,hc]
    simp only [hEq]
    simp only [List.map_cons,collect,AvgPHETH.uniformDist,PMF.bind_map,Function.comp_def]
    change _ = uniform.bind (fun t => observe (t q) (complete read t))
    rw [reveal_fresh read q hc observe]
    apply GarbRows.bind_congr_support
    intro v _
    change _ = uniform.map (fun t =>
      (qs.map fun i => (addr i,List.ofFn (complete (Function.update read q (some v)) t i))).reverse ++
        (addr q,List.ofFn v)::log)
    apply ih _ _ h1
    intro i hi
    have hneq : i ≠ q := fun e => h0 (e ▸ hi)
    rw [Function.update_of_ne hneq]
    exact hr i (List.mem_cons_of_mem _ hi)

theorem prequery_ideal_table {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (addr : κ → Str) (hinj : Function.Injective addr) (qs : List κ) (hn : qs.Nodup) :
    collectWithMemo (randomResponse n) (qs.map addr) [] [] =
      (PMF.uniformOfFintype (κ → Label (n+1))).map (fun table =>
        (qs.map (fun i => (addr i,List.ofFn (table i)))).reverse) := by
  rw [collectWithMemo_ideal_fresh _ _ _ (hn.map hinj) (fun _ _ => by simp)]
  simpa only [complete,Option.getD_none,List.append_nil] using
    collect_finite_table n addr qs [] (fun _ => none) hn (fun _ _ => rfl)

/-- A uniform table indexed by reserved nonce and pad address can be sampled
as a list of independent nonce blocks, preserving all its coordinates. -/
theorem uniformBlocks_ofFn {α : Type} [Fintype α] [Nonempty α] (k : ℕ) :
    (PMF.uniformOfFintype (Fin k → α)).map List.ofFn =
      independentBlocks (PMF.uniformOfFintype α) k := by
  induction k with
  | zero =>
    have h : (List.ofFn : (Fin 0 → α) → List α) = Function.const _ [] := by
      funext t
      simp
    rw [h,PMF.map_const]
    rfl
  | succ k ih =>
    let e : α × (Fin k → α) ≃ (Fin (k+1) → α) := Fin.consEquiv (fun _ => α)
    rw [← FiniteOracleTable.map_uniform_equiv e,FiniteOracleTable.uniform_prod_eq_bind,PMF.map_bind]
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,independentBlocks]
    apply GarbRows.bind_congr_support
    intro head _
    let emit := fun (t : Fin k → α) => head :: List.ofFn t
    have h (t : Fin k → α) : List.ofFn (e (head,t)) = emit t := by
      unfold e emit
      exact List.ofFn_succ
    simp only [h,emit,← ih,PMF.map_comp,Function.comp_def]

end PPSLattice.GarbRows

end FILE_GarbIdealReplay

section FILE_GarbIdealMarkedRow

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem addressedPad_update_of_ne {n : ℕ} (F : PRFFunction n) (K : ℕ → WireKeys n)
    (j : ℕ) (hidden : Bool) (O : Str → Label (n+1)) (target : Str) (v : Label (n+1))
    (w : ℕ) (side : Bool) (address : Str) (h : address ≠ target) :
    addressedPad F K j hidden (Function.update O target v) w side address =
      addressedPad F K j hidden O w side address := by
  simp [addressedPad, Function.update_of_ne h]

theorem realOracleRow_update_of_address_ne {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (target : Str) (v : Label (n+1)) (base i : ℕ) (g : FixedTopology.Gate) (r : Row)
    (hLeft : padAddress nonce i r false ≠ target)
    (hRight : padAddress nonce i r true ≠ target) :
    realOracleRow F nonce K j hidden (Function.update O target v) base i g r =
      realOracleRow F nonce K j hidden O base i g r := by
  unfold realOracleRow
  dsimp only
  rw [addressedPad_update_of_ne _ _ _ _ _ _ _ _ _ _ hLeft,
    addressedPad_update_of_ne _ _ _ _ _ _ _ _ _ _ hRight]

/-- Address separation can use the nonce, gate number, or table row. -/
theorem realOracleRow_update_of_row_ne {n : ℕ} (F : PRFFunction n) (nonce markedNonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (base i k : ℕ) (g : FixedTopology.Gate) (r markedRow : Row) (port : Bool) (v : Label (n+1))
    (hne : nonce ≠ markedNonce ∨ i ≠ k ∨ r ≠ markedRow) :
    realOracleRow F nonce K j hidden (Function.update O (padAddress markedNonce k markedRow port) v)
      base i g r = realOracleRow F nonce K j hidden O base i g r := by
  have separated (p : Bool) : padAddress nonce i r p ≠ padAddress markedNonce k markedRow port := by
    intro he
    obtain ⟨hNonce, hGate, hRow, _⟩ := padAddress_inj he
    rcases hne with h | h | h
    · exact h hNonce
    · exact h hGate
    · exact h hRow
  exact realOracleRow_update_of_address_ne F nonce K j hidden O _ v base i g r
    (separated false) (separated true)

theorem oracleHybridTable_update_of_row_ne {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (j : ℕ)
    (hidden : Bool) (O : Str → Label (n+1)) (cut : ℕ) (i k : Fin gs.length)
    (randomRows : Table (n+1)) (r markedRow : Row) (port : Bool) (v : Label (n+1))
    (hne : i ≠ k ∨ r ≠ markedRow) :
    oracleHybridTable F nonce K start gs j hidden
      (Function.update O (padAddress nonce k.val markedRow port) v) cut i randomRows r =
      oracleHybridTable F nonce K start gs j hidden O cut i randomRows r := by
  unfold oracleHybridTable
  split
  · rfl
  · apply realOracleRow_update_of_row_ne
    exact Or.inr (hne.imp (fun hi h => hi (Fin.ext h)) id)

/-- The locally computed label in a real row before either of its two pads. -/
def oracleRowPlain {n : ℕ} (K : ℕ → WireKeys n) (base i : ℕ)
    (g : FixedTopology.Gate) (r : Row) : Label (n+1) :=
  wireLabel (K (base+i)) (g.table (xor r.1 (K g.left).flip) (xor r.2 (K g.right).flip))

/-- Evaluate the chosen port of a real row using the given oracle. -/
def oracleRowPadAt {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (i : ℕ) (g : FixedTopology.Gate) (r : Row) (port : Bool) : Label (n+1) :=
  if port then
    addressedPad F K j hidden O g.right (xor r.2 (K g.right).flip) (padAddress nonce i r true)
  else
    addressedPad F K j hidden O g.left (xor r.1 (K g.left).flip) (padAddress nonce i r false)

theorem oracleRowPadAt_update_other_port {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (i : ℕ) (g : FixedTopology.Gate) (r : Row) (port : Bool) (v : Label (n+1)) :
    oracleRowPadAt F nonce K j hidden (Function.update O (padAddress nonce i r port) v) i g r
      (!port) = oracleRowPadAt F nonce K j hidden O i g r (!port) := by
  have sep : padAddress nonce i r (!port) ≠ padAddress nonce i r port := by
    intro h
    have hp := (padAddress_inj h).2.2.2
    cases port <;> contradiction
  cases port
  · exact addressedPad_update_of_ne _ _ _ _ _ _ _ _ _ _ sep
  · exact addressedPad_update_of_ne _ _ _ _ _ _ _ _ _ _ sep

/-- Updating a row at its designated hidden port changes precisely that pad. The
opposite pad may use the same hidden key because its port address still differs. -/
theorem realOracleRow_update_marked {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (base : ℕ) (gs : List FixedTopology.Gate) (i : Fin gs.length)
    (r : Row) (port : Bool) (v : Label (n+1))
    (h : portKeyAt K gs i r port = (j,hidden)) :
    realOracleRow F nonce K j hidden (Function.update O (padAddress nonce i.val r port) v)
      base i.val gs[i] r =
    xorLabel (oracleRowPlain K base i.val gs[i] r)
      (xorLabel v (oracleRowPadAt F nonce K j hidden O i.val gs[i] r (!port))) := by
  let O' := Function.update O (padAddress nonce i.val r port) v
  have hOther := oracleRowPadAt_update_other_port F nonce K j hidden O i.val gs[i] r port v
  change oracleRowPadAt F nonce K j hidden O' i.val gs[i] r (!port) = _ at hOther
  have hMarked : oracleRowPadAt F nonce K j hidden O' i.val gs[i] r port = v := by
    cases port
    · have hk : gs[i].left = j ∧ xor r.1 (K gs[i].left).flip = hidden := by
        simpa [portKeyAt] using h
      change addressedPad F K j hidden O' gs[i].left (xor r.1 (K gs[i].left).flip)
        (padAddress nonce i.val r false) = v
      unfold addressedPad
      rw [if_pos hk]
      exact Function.update_self _ _ _
    · have hk : gs[i].right = j ∧ xor r.2 (K gs[i].right).flip = hidden := by
        simpa [portKeyAt] using h
      change addressedPad F K j hidden O' gs[i].right (xor r.2 (K gs[i].right).flip)
        (padAddress nonce i.val r true) = v
      unfold addressedPad
      rw [if_pos hk]
      exact Function.update_self _ _ _
  change xorLabel (oracleRowPlain K base i.val gs[i] r)
    (xorLabel (oracleRowPadAt F nonce K j hidden O' i.val gs[i] r false)
      (oracleRowPadAt F nonce K j hidden O' i.val gs[i] r true)) = _
  cases port
  · exact congrArg (fun p => xorLabel (oracleRowPlain K base i.val gs[i] r) p)
      (congrArg₂ xorLabel hMarked hOther)
  · rw [show oracleRowPadAt F nonce K j hidden O' i.val gs[i] r true = v from hMarked]
    change oracleRowPadAt F nonce K j hidden O' i.val gs[i] r false = _ at hOther
    rw [hOther]
    congr 1
    funext k
    exact Bool.xor_comm _ _

theorem oracleHybridTable_update_marked {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (j : ℕ)
    (hidden : Bool) (O : Str → Label (n+1)) (cut : ℕ) (i : Fin gs.length)
    (randomRows : Table (n+1)) (r : Row) (port : Bool) (v : Label (n+1))
    (hKey : portKeyAt K gs i r port = (j,hidden))
    (hRow : ¬ (cellNumber i.val r < cut ∧ r ≠ activeRowAt K start gs i)) :
    oracleHybridTable F nonce K start gs j hidden
      (Function.update O (padAddress nonce i.val r port) v) cut i randomRows r =
    xorLabel (oracleRowPlain K start.length i.val gs[i] r)
      (xorLabel v (oracleRowPadAt F nonce K j hidden O i.val gs[i] r (!port))) := by
  unfold oracleHybridTable
  rw [if_neg hRow]
  exact realOracleRow_update_marked F nonce K j hidden O start.length gs i r port v hKey

end PPSLattice.GarbRows

end FILE_GarbIdealMarkedRow

section FILE_GarbIdealChallengeWord

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice.GarbRows

/-- Override exactly the designated row in the emitted challenge word. -/
def oracleChallengeWithRow {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (outs : List ℕ) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (cut : ℕ) (R : Fin gs.length → Table (n+1)) (i : Fin gs.length) (r : Row) (v : Label (n+1)) : Str :=
  nonce ++ (List.ofFn (fun q => tableWord (fun t =>
    if q=i ∧ t=r then v else oracleHybridTable F nonce K start gs j hidden O cut q (R q) t))).flatten ++
    realOutputMasks K outs

/-- Using the protected pad affects exactly the designated row. All remaining
rows keep their values even if they use other pads from the same key. -/
theorem oracleChallengeWord_markedPad {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (outs : List ℕ) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (i : Fin gs.length) (r : Row) (port : Bool) (v : Label (n+1))
    (R : Fin gs.length → Table (n+1)) (hPort : portKeyAt K gs i r port = (j,hidden)) :
    oracleChallengeWord F nonce K start gs outs j hidden
      (Function.update O (padAddress nonce i.val r port) v) (cellNumber i.val r) R =
    oracleChallengeWithRow F nonce K start gs outs j hidden O (cellNumber i.val r) R i r
      (xorLabel (oracleRowPlain K start.length i.val gs[i] r)
        (xorLabel v (oracleRowPadAt F nonce K j hidden O i.val gs[i] r (!port)))) := by
  unfold oracleChallengeWord oracleChallengeWithRow
  apply congrArg (fun words : List Str => nonce ++ words.flatten ++ realOutputMasks K outs)
  apply congrArg List.ofFn
  funext q
  apply congrArg tableWord
  funext t
  by_cases h : q=i ∧ t=r
  · obtain ⟨rfl,rfl⟩ := h
    simp only [and_self,if_true]
    exact oracleHybridTable_update_marked F nonce K start gs j hidden O (cellNumber q.val t)
      q (R q) t port v hPort (fun hc => (Nat.lt_irrefl _) hc.1)
  · rw [if_neg h]
    exact oracleHybridTable_update_of_row_ne F nonce K start gs j hidden O
      (cellNumber i.val r) q i (R q) t r port v (not_and_or.mp h)

/-- Advancing a cut by one changes only its marked inactive row, and uses the
corresponding entry of the independent row table there. -/
theorem oracleChallengeWord_nextCut {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (outs : List ℕ) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (i : Fin gs.length) (r : Row) (R : Fin gs.length → Table (n+1))
    (hInactive : r ≠ activeRowAt K start gs i) :
    oracleChallengeWord F nonce K start gs outs j hidden O (cellNumber i.val r+1) R =
      oracleChallengeWithRow F nonce K start gs outs j hidden O (cellNumber i.val r) R i r (R i r) := by
  unfold oracleChallengeWord oracleChallengeWithRow
  apply congrArg (fun words : List Str => nonce ++ words.flatten ++ realOutputMasks K outs)
  apply congrArg List.ofFn
  funext q
  apply congrArg tableWord
  funext t
  by_cases h : q=i ∧ t=r
  · obtain ⟨rfl,rfl⟩ := h
    simp [oracleHybridTable,hInactive]
  · have he : cellNumber q.val t ≠ cellNumber i.val r := by
      intro he
      exact h ⟨Fin.ext (cellNumber_inj he).1,(cellNumber_inj he).2⟩
    have hLt : cellNumber q.val t < cellNumber i.val r+1 ↔ cellNumber q.val t < cellNumber i.val r := by
      omega
    simp only [if_neg h,oracleHybridTable,hLt]

end PPSLattice.GarbRows

end FILE_GarbIdealChallengeWord

section FILE_GarbIndependentMarkedRows

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace PPSLattice.GarbRows

open FiniteOracleTable

/-- A uniform finite table is a uniform marked value independent of its
unmarked coordinates. The chosen index is fixed by the current transcript. -/
theorem uniform_split_value {κ α β : Type} [Fintype κ] [DecidableEq κ]
    [Fintype α] [Nonempty α] (target : κ)
    (f : ({i : κ // i ≠ target} → α) → α → PMF β) :
    ((PMF.uniformOfFintype (κ → α)).bind fun t =>
      f (fun i : {i : κ // i ≠ target} => t i.val) (t target)) =
    ((PMF.uniformOfFintype ({i : κ // i ≠ target} → α)).bind fun other =>
      (PMF.uniformOfFintype α).bind (f other)) := by
  let Rem := {i : κ // i ≠ target} → α
  let e : (κ → α) ≃ α × Rem := Equiv.funSplitAt target α
  have htab : (PMF.uniformOfFintype (κ → α)) =
      ((PMF.uniformOfFintype Rem).bind fun other =>
        (PMF.uniformOfFintype α).map (fun v => e.symm (v,other))) := by
    rw [← map_uniform_equiv e.symm,uniform_prod_eq_bind,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def]
    have he (v : α) : (PMF.uniformOfFintype Rem).map (fun r => e.symm (v,r)) =
        (PMF.uniformOfFintype Rem).bind (fun r => PMF.pure (e.symm (v,r))) := rfl
    simp_rw [he]
    rw [PMF.bind_comm (PMF.uniformOfFintype α) (PMF.uniformOfFintype Rem)]
    rfl
  have hv (r : Rem) (v : α) : e.symm (v,r) target = v := by
    simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
  have hr (r : Rem) (v : α) : (fun i : {i : κ // i ≠ target} => e.symm (v,r) i.val) = r := by
    funext i
    simp [e,Equiv.funSplitAt,Equiv.piSplitAt,i.property]
  rw [htab]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def,hv,hr]
  rfl

/-- The guarded replay may replace a marked ideal-oracle pad by the marked
entry of its pre-sampled independent row tape. This includes the entire
joint law of every other pad, every other row and the displayed ciphertext. -/
theorem independent_marked_pad_or_row {κ ρ β : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ρ] [DecidableEq ρ] {n : ℕ} (pad : κ) (row : ρ)
    (plain mask : OtherPads pad n → OtherPads row n → Label n)
    (finish : OtherPads pad n → OtherPads row n → Label n → PMF β) :
    ((PMF.uniformOfFintype (κ → Label n)).bind fun P =>
      (PMF.uniformOfFintype (ρ → Label n)).bind fun R =>
        let p := fun i : {i : κ // i ≠ pad} => P i.val
        let r := fun i : {i : ρ // i ≠ row} => R i.val
        finish p r (xorLabel (plain p r) (xorLabel (P pad) (mask p r)))) =
    ((PMF.uniformOfFintype (κ → Label n)).bind fun P =>
      (PMF.uniformOfFintype (ρ → Label n)).bind fun R =>
        let p := fun i : {i : κ // i ≠ pad} => P i.val
        let r := fun i : {i : ρ // i ≠ row} => R i.val
        finish p r (R row)) := by
  let R := PMF.uniformOfFintype (OtherPads row n)
  let U := PMF.uniformOfFintype (Label n)
  let fL (p : OtherPads pad n) (v : Label n) := (PMF.uniformOfFintype (ρ → Label n)).bind fun A =>
    let r := fun i : {i : ρ // i ≠ row} => A i.val
    finish p r (xorLabel (plain p r) (xorLabel v (mask p r)))
  let fR (p : OtherPads pad n) (_ : Label n) := (PMF.uniformOfFintype (ρ → Label n)).bind fun A =>
    let r := fun i : {i : ρ // i ≠ row} => A i.val
    finish p r (A row)
  change ((PMF.uniformOfFintype (κ → Label n)).bind fun P => fL (fun i => P i.val) (P pad)) =
    ((PMF.uniformOfFintype (κ → Label n)).bind fun P => fR (fun i => P i.val) (P pad))
  rw [uniform_split_value pad fL,uniform_split_value pad fR]
  apply GarbRows.bind_congr_support
  intro p _
  change U.bind (fL p) = U.bind (fR p)
  have hL (v : Label n) : fL p v = R.bind (fun r => finish p r (xorLabel (plain p r) (xorLabel v (mask p r)))) := by
    have h := uniform_split_value row (fun r : OtherPads row n =>
      fun _ : Label n => finish p r (xorLabel (plain p r) (xorLabel v (mask p r))))
    simpa only [PMF.bind_const] using h
  have hR (v : Label n) : fR p v = R.bind (fun r => U.bind (finish p r)) :=
    uniform_split_value row (finish p)
  rw [funext hL,funext hR]
  simp only [PMF.bind_const]
  rw [PMF.bind_comm U R]
  apply GarbRows.bind_congr_support
  intro r _
  change U.bind (finish p r ∘ fun v => xorLabel (plain p r) (xorLabel v (mask p r))) =
    U.bind (finish p r)
  rw [← PMF.bind_map]
  have hMap : U.map (fun v => xorLabel (plain p r) (xorLabel v (mask p r))) = U :=
    uniform_replacement_cell _ _
  rw [hMap]

end PPSLattice.GarbRows

end FILE_GarbIndependentMarkedRows

section FILE_GarbNativeRequests

set_option autoImplicit false
set_option maxHeartbeats 1550000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.GarbRows

abbrev PadReq := Str × ℕ × Row × Bool

theorem batchRequests_exact (clock : Str) (nonces : List Str) (gateCap : ℕ) (h : gateCap ≤ clock.length) :
    batchRequests clock nonces gateCap =
      (nonces.product ((List.range gateCap).product allPorts)).map
        (fun p : PadReq => padAddress p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [batchRequests,boundedRange_of_le _ _ h]
  apply List.map_congr_left
  intro a ha
  obtain ⟨_,hg⟩ := List.mem_product.mp ha
  obtain ⟨hGate,_⟩ := List.mem_product.mp hg
  have hIx := (List.mem_range.mp hGate).le.trans h
  rw [boundedReplicate_of_le _ _ _ hIx]
  rfl

theorem batchRequests_length (clock : Str) (nonces : List Str) (gateCap : ℕ) (h : gateCap ≤ clock.length) :
    (batchRequests clock nonces gateCap).length = nonces.length*gateCap*8 := by
  rw [batchRequests_exact clock nonces gateCap h]
  have hLen {α β : Type} (l : List α) (r : List β) :
      (l.product r).length=l.length*r.length := List.length_product _ _
  simp only [List.length_map,hLen,List.length_range]
  rw [show allPorts.length=8 by decide,Nat.mul_assoc]

end PPSLattice.GarbRows

end FILE_GarbNativeRequests

section FILE_GarbIdealBatch

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

/-- The batch order is nonce-major, then gate-major, then row and input port. -/
def allPadIndices (k g : ℕ) : List (PadIndex k g) :=
  (List.ofFn id : List (Fin k)).product
    ((List.ofFn id : List (Fin g)).product
      (([(false,false),(false,true),(true,false),(true,true)] : List Row).product [false,true]))

theorem allPadIndices_nodup (k g : ℕ) : (allPadIndices k g).Nodup := by
  unfold allPadIndices
  exact (List.nodup_ofFn_ofInjective Function.injective_id).product
    ((List.nodup_ofFn_ofInjective Function.injective_id).product (by decide))

@[simp] theorem mem_allPadIndices {k g : ℕ} (i : PadIndex k g) : i ∈ allPadIndices k g := by
  rcases i with ⟨nonce,gate,⟨first,second⟩,port⟩
  have hm {a : ℕ} (j : Fin a) : j ∈ (List.ofFn id : List (Fin a)) := List.mem_ofFn.mpr ⟨j,rfl⟩
  exact List.mem_product.mpr ⟨hm nonce,List.mem_product.mpr ⟨hm gate, by
    cases first <;> cases second <;> cases port <;> decide⟩⟩

private theorem map_product_indices {α β γ δ : Type*} (s : List α) (t : List β)
    (f : α → γ) (h : β → δ) :
    (s.product t).map (fun p => (f p.1, h p.2)) = (s.map f).product (t.map h) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change ((t.map fun b => (a,b)) ++ s.product t).map (fun p => (f p.1, h p.2)) =
      ((t.map h).map fun b => (f a,b)) ++ (s.map f).product (t.map h)
    simp only [List.map_append,List.map_map,ih,Function.comp_def]

theorem batchRequests_indexed {n k g : ℕ} (clock : Str) (nonces : Fin k → Label n)
    (hCap : g ≤ clock.length) :
    batchRequests clock (List.ofFn (fun i => List.ofFn (nonces i))) g =
      (allPadIndices k g).map (indexedAddress nonces) := by
  let rows : List (Row × Bool) :=
    ([(false,false),(false,true),(true,false),(true,true)] : List Row).product [false,true]
  let nonceWord (i : Fin k) := List.ofFn (nonces i)
  have hn : List.ofFn nonceWord = (List.ofFn id : List (Fin k)).map nonceWord := by
    simp
  have hg : List.range g = (List.ofFn id : List (Fin g)).map Fin.val := by
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have hInner : ((List.range g).product rows) =
      (((List.ofFn id : List (Fin g)).product rows).map
        (fun p => (p.1.val,p.2))) := by
    rw [hg]
    simpa only [List.map_id,id_eq] using
      (map_product_indices (List.ofFn id : List (Fin g)) rows Fin.val id).symm
  rw [batchRequests_exact _ _ _ hCap]
  change (((List.ofFn nonceWord).product ((List.range g).product rows)).map
    fun p : PadReq => padAddress p.1 p.2.1 p.2.2.1 p.2.2.2) = _
  rw [hn,hInner,← map_product_indices,List.map_map]
  rfl

/-- The lookup log stores the exact native addresses and words in reverse query order. -/
def batchLog {n k g : ℕ} (nonces : Fin k → Label n)
    (blocks : Fin k → OracleBlock (Fin g × Row × Bool) (n+1)) : Memo :=
  ((allPadIndices k g).map fun i => (indexedAddress nonces i,List.ofFn (blocks i.1 i.2))).reverse

theorem batchLog_lookup {n k g : ℕ} (nonces : Fin k → Label n)
    (hNonce : Function.Injective nonces) (blocks : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (i : PadIndex k g) :
    replayLookup (indexedAddress nonces i) (batchLog nonces blocks) =
      List.ofFn (blocks i.1 i.2) := by
  have hKeys : ((batchLog nonces blocks).map Prod.fst).Nodup := by
    simp only [batchLog,List.map_reverse,List.map_map,Function.comp_def,List.nodup_reverse]
    exact (allPadIndices_nodup k g).map (indexedAddress_injective nonces hNonce)
  have hm : (indexedAddress nonces i,List.ofFn (blocks i.1 i.2)) ∈ batchLog nonces blocks := by
    rw [batchLog,List.mem_reverse]
    exact List.mem_map.mpr ⟨i,mem_allPadIndices i,rfl⟩
  rw [replayLookup_exact]
  have hLookup : (batchLog nonces blocks).lookup (indexedAddress nonces i) =
      some (List.ofFn (blocks i.1 i.2)) := by
    obtain ⟨before,after,he⟩ := List.append_of_mem hm
    apply List.lookup_eq_some_iff.mpr
    refine ⟨before,after,he,?_⟩
    rw [he,List.map_append,List.map_cons] at hKeys
    intro p hp
    have hPrefix : p.1 ∈ before.map Prod.fst := List.mem_map.mpr ⟨p,hp,rfl⟩
    have hDisj := (List.nodup_append'.mp hKeys).2.2
    have hNe := List.disjoint_iff_ne.mp hDisj p.1 hPrefix (indexedAddress nonces i)
      (List.mem_cons_self (a := indexedAddress nonces i) (l := after.map Prod.fst))
    exact bne_iff_ne.mpr hNe.symm
  rw [hLookup]
  rfl

theorem batchLog_readLabel {n k g : ℕ} (nonces : Fin k → Label n)
    (hNonce : Function.Injective nonces) (blocks : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (i : PadIndex k g) :
    readLabel (n+1) (replayLookup (indexedAddress nonces i) (batchLog nonces blocks)) =
      blocks i.1 i.2 := by
  rw [batchLog_lookup nonces hNonce blocks i]
  simpa only [List.append_nil] using readLabel_ofFn_append (blocks i.1 i.2) []

/-- Sampling the native lazy oracle on the full request batch has exactly the
same joint law as filling a uniform typed oracle table. -/
theorem batchIdealLaw {n k g : ℕ} (clock : Str) (nonces : Fin k → Label n)
    (hNonce : Function.Injective nonces) (hCap : g ≤ clock.length) :
    collectWithMemo (randomResponse n)
      (batchRequests clock (List.ofFn (fun i => List.ofFn (nonces i))) g) [] [] =
      (PMF.uniformOfFintype (Fin k → OracleBlock (Fin g × Row × Bool) (n+1))).map
        (batchLog nonces) := by
  rw [batchRequests_indexed clock nonces hCap, prequery_ideal_table n (indexedAddress nonces)
    (indexedAddress_injective nonces hNonce) _ (allPadIndices_nodup k g)]
  let curry := Equiv.curry (Fin k) (Fin g × Row × Bool) (Label (n+1))
  rw [← FiniteOracleTable.map_uniform_equiv curry, PMF.map_comp]
  rfl

end PPSLattice.GarbRows

end FILE_GarbIdealBatch

section FILE_GarbIdealCircuitReplay

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.GarbRows

noncomputable def oracleFromBlock {κ : Type} {n : ℕ} (addr : κ → Str)
    (block : κ → Label n) (q : Str) : Label n := by
  classical
  exact if h : ∃ i, addr i = q then block (Classical.choose h) else fun _ => false

theorem oracleFromBlock_eq {κ : Type} {n : ℕ} (addr : κ → Str) (hAddr : Function.Injective addr)
    (block : κ → Label n) (i : κ) : oracleFromBlock addr block (addr i) = block i := by
  classical
  let h : ∃ j, addr j = addr i := ⟨i,rfl⟩
  have he : Classical.choose h = i := hAddr (Classical.choose_spec h)
  unfold oracleFromBlock
  rw [dif_pos h,he]

theorem oracleFromBlock_update {κ : Type} [DecidableEq κ] {n : ℕ} (addr : κ → Str)
    (hAddr : Function.Injective addr) (block : κ → Label n) (i : κ) (v : Label n) :
    oracleFromBlock addr (Function.update block i v) =
      Function.update (oracleFromBlock addr block) (addr i) v := by
  classical
  funext q
  by_cases h : ∃ j, addr j = q
  · obtain ⟨j,rfl⟩ := h
    simp only [oracleFromBlock_eq addr hAddr]
    by_cases he : j = i
    · subst j
      simp
    · rw [Function.update_of_ne he,Function.update_of_ne (fun h => he (hAddr h)),
        oracleFromBlock_eq addr hAddr]
  · have hne : q ≠ addr i := fun hq => h ⟨i,hq.symm⟩
    rw [Function.update_of_ne hne]
    simp only [oracleFromBlock,dif_neg h]

noncomputable def fillOtherPads {κ : Type} {n : ℕ} (i : κ)
    (p : OtherPads i n) : κ → Label n := by
  classical
  exact fun j => if h : j = i then fun _ => false else p ⟨j,h⟩

theorem fillOtherPads_update {κ : Type} [DecidableEq κ] {n : ℕ} (i : κ) (block : κ → Label n) :
    Function.update (fillOtherPads i (fun j => block j.val)) i (block i) = block := by
  classical
  funext j
  by_cases h : j = i
  · subst j; simp
  · rw [Function.update_of_ne h]
    simp [fillOtherPads,h]

end PPSLattice.GarbRows

end FILE_GarbIdealCircuitReplay

section FILE_GarbIdealPadded

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace PPSLattice.GarbRows

/-- The padded row tape samples every gate and row independently, in the same
lexicographic layout used by the native response code. -/
theorem readTables_padded_law (n g : ℕ) :
    (AvgPHETH.uniformDist (4*n*g)).map (readTables n g) =
      (PMF.uniformOfFintype (Fin g × Row → Label n)).map
        (fun R => List.ofFn (fun (i : Fin g) r => R (i,r))) := by
  have hi (k : ℕ) : uniformTables n k = independentBlocks (PMF.uniformOfFintype (Table n)) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [uniformTables,independentBlocks,ih]
  rw [uniformTables_fromTape,hi,← uniformBlocks_ofFn]
  let recode := Equiv.curry (Fin g) Row (Label n)
  have he : (fun R : Fin g × Row → Label n => List.ofFn (fun (i : Fin g) r => R (i,r))) =
      List.ofFn ∘ recode := rfl
  rw [he,← PMF.map_comp,FiniteOracleTable.map_uniform_equiv]

private theorem challengeWord_padded_rowUpdate_off {ρ : Type} [DecidableEq ρ] {n : ℕ}
    (F : PRFFunction n) (nonce : Str) (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (outs : List ℕ) (j : ℕ) (hidden : Bool)
    (O : Str → Label (n+1)) (idx : Fin gs.length × Row ↪ ρ) (i : Fin gs.length) (r : Row)
    (R : ρ → Label (n+1)) (value row : Label (n+1)) :
    oracleChallengeWithRow F nonce K start gs outs j hidden O (cellNumber i.val r)
      (fun q t => Function.update R (idx (i,r)) value (idx (q,t))) i r row =
    oracleChallengeWithRow F nonce K start gs outs j hidden O (cellNumber i.val r)
      (fun q t => R (idx (q,t))) i r row := by
  unfold oracleChallengeWithRow
  apply congrArg (fun words : List Str => nonce ++ words.flatten ++ realOutputMasks K outs)
  apply congrArg List.ofFn
  funext q
  apply congrArg tableWord
  funext t
  by_cases h : q=i ∧ t=r
  · simp only [if_pos h]
  · have hne : idx (q,t) ≠ idx (i,r) := by
      intro he
      have hPair := idx.injective he
      exact h ⟨congrArg Prod.fst hPair,congrArg Prod.snd hPair⟩
    simp only [if_neg h,oracleHybridTable,Function.update_of_ne hne]

/-- The exact joint coupling still holds when compiled gate rows occupy any
injective subtable of the uniform padded row tape. The observer may retain all
padding cells, every unmarked row, and every unmarked ideal pad. -/
theorem oracleChallengeWord_ideal_fresh_padded {κ ρ β : Type}
    [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (F : PRFFunction n) (nonce : Str) (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (outs : List ℕ) (j : ℕ) (hidden : Bool)
    (addr : κ → Str) (hAddr : Function.Injective addr) (target : κ)
    (idx : Fin gs.length × Row ↪ ρ) (i : Fin gs.length) (r : Row) (port : Bool)
    (hTarget : addr target = padAddress nonce i.val r port)
    (hHit : portKeyAt K gs i r port = (j,hidden)) (hInactive : r ≠ activeRowAt K start gs i)
    (observe : OtherPads target (n+1) → OtherPads (idx (i,r)) (n+1) → Str → PMF β) :
    ((PMF.uniformOfFintype (κ → Label (n+1))).bind fun P =>
      (PMF.uniformOfFintype (ρ → Label (n+1))).bind fun R =>
        observe (fun t => P t.val) (fun t => R t.val)
          (oracleChallengeWord F nonce K start gs outs j hidden (oracleFromBlock addr P)
            (cellNumber i.val r) (fun g s => R (idx (g,s))))) =
    ((PMF.uniformOfFintype (κ → Label (n+1))).bind fun P =>
      (PMF.uniformOfFintype (ρ → Label (n+1))).bind fun R =>
        observe (fun t => P t.val) (fun t => R t.val)
          (oracleChallengeWord F nonce K start gs outs j hidden (oracleFromBlock addr P)
            (cellNumber i.val r+1) (fun g s => R (idx (g,s))))) := by
  let mark := idx (i,r)
  let plain := fun (_ : OtherPads target (n+1)) (_ : OtherPads mark (n+1)) =>
    oracleRowPlain K start.length i.val gs[i] r
  let mask := fun (p : OtherPads target (n+1)) (_ : OtherPads mark (n+1)) =>
    oracleRowPadAt F nonce K j hidden (oracleFromBlock addr (fillOtherPads target p)) i.val gs[i] r (!port)
  let finish := fun (p : OtherPads target (n+1)) (R : OtherPads mark (n+1)) row =>
    observe p R (oracleChallengeWithRow F nonce K start gs outs j hidden
      (oracleFromBlock addr (fillOtherPads target p)) (cellNumber i.val r)
      (fun g s => fillOtherPads mark R (idx (g,s))) i r row)
  have hp (P : κ → Label (n+1)) : oracleFromBlock addr P =
      Function.update (oracleFromBlock addr (fillOtherPads target (fun q => P q.val)))
        (padAddress nonce i.val r port) (P target) := by
    nth_rewrite 1 [← fillOtherPads_update target P]
    rw [oracleFromBlock_update addr hAddr,hTarget]
  have hr (R : ρ → Label (n+1)) : R =
      Function.update (fillOtherPads mark (fun q => R q.val)) mark (R mark) :=
    (fillOtherPads_update mark R).symm
  trans ((PMF.uniformOfFintype (κ → Label (n+1))).bind fun P =>
    (PMF.uniformOfFintype (ρ → Label (n+1))).bind fun R =>
      let p := fun t => P t.val
      let r' := fun t => R t.val
      finish p r' (xorLabel (plain p r') (xorLabel (P target) (mask p r'))))
  · apply bind_congr_support
    intro P _
    apply bind_congr_support
    intro R _
    unfold finish plain mask
    rw [hp P,oracleChallengeWord_markedPad F nonce K start gs outs j hidden _ _ _ _ _ _ hHit]
    congr 1
    nth_rewrite 1 [hr R]
    exact challengeWord_padded_rowUpdate_off F nonce K start gs outs j hidden _ idx i r _ _ _
  rw [independent_marked_pad_or_row (pad := target) (row := mark) plain mask finish]
  apply bind_congr_support
  intro P _
  apply bind_congr_support
  intro R _
  unfold finish
  rw [oracleChallengeWord_nextCut F nonce K start gs outs j hidden _ i r _ hInactive]
  have hOracle (O : Str → Label (n+1)) (v : Label (n+1)) :
      oracleChallengeWithRow F nonce K start gs outs j hidden
        (Function.update O (padAddress nonce i.val r port) v) (cellNumber i.val r)
        (fun g s => R (idx (g,s))) i r (R mark) =
      oracleChallengeWithRow F nonce K start gs outs j hidden O (cellNumber i.val r)
        (fun g s => R (idx (g,s))) i r (R mark) := by
    unfold oracleChallengeWithRow
    apply congrArg (fun words : List Str => nonce ++ words.flatten ++ realOutputMasks K outs)
    apply congrArg List.ofFn
    funext q
    apply congrArg tableWord
    funext t
    by_cases h : q=i ∧ t=r
    · simp only [if_pos h]
    · simp only [if_neg h]
      exact oracleHybridTable_update_of_row_ne F nonce K start gs j hidden O
        (cellNumber i.val r) q i (fun u => R (idx (q,u))) t r port v (not_and_or.mp h)
  rw [hp P,hOracle]
  apply congrArg (observe (fun t => P t.val) (fun t => R t.val))
  have heq := challengeWord_padded_rowUpdate_off F nonce K start gs outs j hidden
    (oracleFromBlock addr (fillOtherPads target (fun q => P q.val))) idx i r
    (fillOtherPads mark (fun q => R q.val)) (R mark) (R mark)
  change oracleChallengeWithRow F nonce K start gs outs j hidden
    (oracleFromBlock addr (fillOtherPads target (fun q => P q.val))) (cellNumber i.val r)
    (fun g s => Function.update (fillOtherPads mark (fun q => R q.val)) mark (R mark) (idx (g,s)))
    i r (R mark) = _ at heq
  rw [← hr R] at heq
  exact heq.symm

end PPSLattice.GarbRows

end FILE_GarbIdealPadded

section FILE_GarbIdealIndexedRender

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.GarbRows

open UniformPRF

def nonceLocalAddress {n g : ℕ} (nonce : Label n) (q : Fin g × Row × Bool) : Str :=
  padAddress (List.ofFn nonce) q.1.val q.2.1 q.2.2

theorem nonceLocalAddress_injective {n g : ℕ} (nonce : Label n) :
    Function.Injective (nonceLocalAddress (g := g) nonce) := by
  intro a b h
  obtain ⟨_,hg,hr,hp⟩ := padAddress_inj h
  exact Prod.ext (Fin.ext hg) (Prod.ext hr hp)

theorem batchLog_oracleFromBlock_agree {n k g : ℕ} (nonces : Fin k → Label n)
    (hNonce : Function.Injective nonces)
    (blocks : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (a : Fin k) (i : Fin g) (r : Row) (p : Bool) :
    readLabel (n+1) (replayLookup (padAddress (List.ofFn (nonces a)) i.val r p)
      (batchLog nonces blocks)) =
      oracleFromBlock (nonceLocalAddress (nonces a)) (blocks a) (padAddress (List.ofFn (nonces a)) i.val r p) := by
  rw [show padAddress (List.ofFn (nonces a)) i.val r p = nonceLocalAddress (nonces a) (i,r,p) from rfl,
    oracleFromBlock_eq _ (nonceLocalAddress_injective (nonces a))]
  exact batchLog_readLabel nonces hNonce blocks (a,i,r,p)

theorem oracleHybridTable_congr_addresses {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate) (j : ℕ) (side : Bool)
    (O₀ O₁ : Str → Label (n+1)) (cut : ℕ) (i : Fin gs.length) (R : Table (n+1))
    (hOracle : ∀ r p, O₀ (padAddress nonce i.val r p) = O₁ (padAddress nonce i.val r p)) :
    oracleHybridTable F nonce K x gs j side O₀ cut i R =
      oracleHybridTable F nonce K x gs j side O₁ cut i R := by
  funext r
  unfold oracleHybridTable
  split
  · rfl
  · unfold realOracleRow addressedPad
    simp only [hOracle r false,hOracle r true]

theorem renderOracleCircuit_batchLog {n k g : ℕ} (F : PRFFunction n)
    (nonces : Fin k → Label n) (hNonce : Function.Injective nonces)
    (blocks : Fin k → OracleBlock (Fin g × Row × Bool) (n+1)) (a : Fin k)
    (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (j : ℕ) (side : Bool) (cut : ℕ) (R : Fin gs.length → Table (n+1)) (hg : gs.length ≤ g) :
    renderOracleCircuit F (List.ofFn (nonces a)) K x gs outs j side
      (fun q => readLabel (n+1) (replayLookup q (batchLog nonces blocks))) cut (List.ofFn R) =
      oracleChallengeWord F (List.ofFn (nonces a)) K x gs outs j side
        (oracleFromBlock (nonceLocalAddress (nonces a)) (blocks a)) cut R := by
  unfold renderOracleCircuit oracleChallengeWord
  simp only [List.flatMap_def,List.map_ofFn]
  apply congrArg (fun words : List Str => List.ofFn (nonces a) ++ words.flatten ++ realOutputMasks K outs)
  apply congrArg List.ofFn
  funext i
  apply congrArg tableWord
  have hh : i.val < (List.ofFn R).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [List.getD_eq_getElem _ _ hh,List.getElem_ofFn]
  apply oracleHybridTable_congr_addresses
  intro r p
  exact batchLog_oracleFromBlock_agree nonces hNonce blocks a (Fin.castLE hg i) r p

end PPSLattice.GarbRows

end FILE_GarbIdealIndexedRender

section FILE_GarbIdealPartition

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice.GarbRows

/-- A finite partition may be chosen from an adaptive transcript. Equality
of the two masked observation laws on each part proves equality overall. -/
theorem map_eq_of_finite_partition {α β ι : Type} [Fintype ι] [DecidableEq ι]
    (D : PMF α) (key : α → ι) (a b : α → β)
    (h : ∀ i, D.map (fun x => if i = key x then some (a x) else none) =
      D.map (fun x => if i = key x then some (b x) else none)) :
    D.map a = D.map b := by
  classical
  ext y
  have localLaw (i : ι) :
      (∑' x, if i = key x then (if y = a x then D x else 0) else 0) =
      (∑' x, if i = key x then (if y = b x then D x else 0) else 0) := by
    have evaluate (c : α → β) :
        (D.map (fun x => if i = key x then some (c x) else none)) (some y) =
          (∑' x, if i = key x then (if y = c x then D x else 0) else 0) := by
      rw [PMF.map_apply]
      apply tsum_congr
      intro x
      by_cases hx : i = key x <;> simp [hx]
    rw [← evaluate a, ← evaluate b, h i]
  have sumLaw (c : α → β) :
      (D.map c) y = ∑ i, ∑' x, if i = key x then (if y = c x then D x else 0) else 0 := by
    rw [PMF.map_apply,← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    congr 1
    funext x
    simp
  rw [sumLaw a,sumLaw b]
  exact Finset.sum_congr rfl (fun i _ => localLaw i)

end PPSLattice.GarbRows

end FILE_GarbIdealPartition

section FILE_GarbIdealBlockPartition

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice.GarbRows

/-- Reinsert the activation's block into a family of blocks for all other activations. -/
def restoreReplayBlock {κ α : Type} [DecidableEq κ] (a : κ)
    (other : {i : κ // i ≠ a} → α) (current : α) : κ → α :=
  (Equiv.funSplitAt a α).symm (current,other)

@[simp] theorem restoreReplayBlock_at {κ α : Type} [DecidableEq κ] (a : κ)
    (other : {i : κ // i ≠ a} → α) (current : α) :
    restoreReplayBlock a other current a = current := by
  simp [restoreReplayBlock,Equiv.funSplitAt,Equiv.piSplitAt]

@[simp] theorem restoreReplayBlock_off {κ α : Type} [DecidableEq κ] {a i : κ}
    (h : i ≠ a) (other : {i : κ // i ≠ a} → α) (current : α) :
    restoreReplayBlock a other current i = other ⟨i,h⟩ := by
  simp [restoreReplayBlock,Equiv.funSplitAt,Equiv.piSplitAt,h]

theorem restoreReplayBlock_extract {κ α : Type} [DecidableEq κ] (a : κ) (T : κ → α) :
    restoreReplayBlock a (fun i => T i.val) (T a) = T := by
  exact (Equiv.funSplitAt a α).symm_apply_apply T

/-- Condition on oracle blocks for every activation other than the one that
emits the challenge. This leaves that activation's block uniform and
independent, even when the challenge time is selected adaptively. -/
theorem replay_eq_of_activation_partition {κ α ρ β : Type}
    [Fintype κ] [DecidableEq κ] [Fintype α] [Nonempty α]
    (rows : PMF ρ) (mark : (κ → α) → ρ → Option κ)
    (run₀ run₁ : (κ → α) → ρ → β)
    (miss : ∀ T R, mark T R = none → run₀ T R = run₁ T R)
    (hit : ∀ a (other : {i : κ // i ≠ a} → α),
      ((PMF.uniformOfFintype α).bind fun B => rows.map fun R =>
        let T := restoreReplayBlock a other B
        if some a = mark T R then some (run₀ T R) else none) =
      ((PMF.uniformOfFintype α).bind fun B => rows.map fun R =>
        let T := restoreReplayBlock a other B
        if some a = mark T R then some (run₁ T R) else none)) :
    ((PMF.uniformOfFintype (κ → α)).bind fun T => rows.map (run₀ T)) =
      ((PMF.uniformOfFintype (κ → α)).bind fun T => rows.map (run₁ T)) := by
  let D := (PMF.uniformOfFintype (κ → α)).bind fun T => rows.map (fun R => (T,R))
  let key : (κ → α) × ρ → Option κ := fun p => mark p.1 p.2
  let a : (κ → α) × ρ → β := fun p => run₀ p.1 p.2
  let b : (κ → α) × ρ → β := fun p => run₁ p.1 p.2
  have hMain : D.map a = D.map b := by
    apply map_eq_of_finite_partition D key a b
    intro i
    simp only [D,key,a,b,PMF.map_bind,PMF.map_comp,Function.comp_def]
    cases i with
    | none =>
      congr 1
      funext T
      congr 1
      funext R
      by_cases hn : mark T R = none
      · simp only [hn,miss T R hn,if_true]
      · rw [if_neg (Ne.symm hn),if_neg (Ne.symm hn)]
    | some i =>
      have split (run : (κ → α) → ρ → β) :
          ((PMF.uniformOfFintype (κ → α)).bind fun T => rows.map fun R =>
            if some i = mark T R then some (run T R) else none) =
            (PMF.uniformOfFintype ({j : κ // j ≠ i} → α)).bind fun other =>
              (PMF.uniformOfFintype α).bind fun B => rows.map fun R =>
                let T := restoreReplayBlock i other B
                if some i = mark T R then some (run T R) else none := by
        simpa only [restoreReplayBlock_extract] using
          (uniform_split_value i (fun other B => rows.map fun R =>
            let T := restoreReplayBlock i other B
            if some i = mark T R then some (run T R) else none))
      rw [split run₀,split run₁]
      congr 1
      funext other
      exact hit i other
  simpa only [D,a,b,PMF.map_bind,PMF.map_comp,Function.comp_def] using hMain

end PPSLattice.GarbRows

end FILE_GarbIdealBlockPartition

section FILE_GarbIdealIndexedLaw

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace PPSLattice.GarbRows

/-- Fixed data at the accepted marked challenge, after its prefix is known. -/
structure IdealIndexedChallenge (n g : ℕ) (β : Type) where
  keys : ℕ → WireKeys n
  input : Str
  gates : List FixedTopology.Gate
  outputs : List ℕ
  cap : gates.length ≤ g
  wire : ℕ
  hidden : Bool
  gate : Fin gates.length
  row : Row
  port : Bool
  hiddenPort : portKeyAt keys gates gate row port = (wire,hidden)
  inactive : row ≠ activeRowAt keys input gates gate
  resume : Str → β

noncomputable def IdealIndexedChallenge.word {n g : ℕ} {β : Type}
    (F : PRFFunction n) (nonce : Label n) (c : IdealIndexedChallenge n g β) (fresh : Bool)
    (B : OracleBlock (Fin g × Row × Bool) (n+1)) (R : Fin g × Row → Label (n+1)) : Str :=
  oracleChallengeWord F (List.ofFn nonce) c.keys c.input c.gates c.outputs c.wire c.hidden
    (oracleFromBlock (nonceLocalAddress nonce) B)
    (cellNumber c.gate.val c.row + fresh.toNat) (fun i r => R (Fin.castLE c.cap i,r))

theorem idealIndexedChallenge_eq {n g : ℕ} {β : Type} (F : PRFFunction n) (nonce : Label n)
    (c : IdealIndexedChallenge n g β) :
    ((PMF.uniformOfFintype (OracleBlock (Fin g × Row × Bool) (n+1))).bind fun B =>
      (PMF.uniformOfFintype (Fin g × Row → Label (n+1))).map fun R =>
        some (c.resume (c.word F nonce false B R))) =
    ((PMF.uniformOfFintype (OracleBlock (Fin g × Row × Bool) (n+1))).bind fun B =>
      (PMF.uniformOfFintype (Fin g × Row → Label (n+1))).map fun R =>
        some (c.resume (c.word F nonce true B R))) := by
  let idx : Fin c.gates.length × Row ↪ Fin g × Row :=
    ⟨fun i => (Fin.castLE c.cap i.1,i.2),by
      intro i j he
      exact Prod.ext (Fin.ext (congrArg (fun t : Fin g × Row => t.1.val) he)) (congrArg (fun t : Fin g × Row => t.2) he)⟩
  let target : Fin g × Row × Bool := (Fin.castLE c.cap c.gate,c.row,c.port)
  have h := oracleChallengeWord_ideal_fresh_padded F (List.ofFn nonce)
    c.keys c.input c.gates c.outputs c.wire c.hidden
    (nonceLocalAddress nonce) (nonceLocalAddress_injective nonce) target idx c.gate c.row c.port
    rfl c.hiddenPort c.inactive (fun _ _ w => PMF.pure (some (c.resume w)))
  exact h

/-- It suffices to identify, for each possible challenge activation and each
fixed set of other nonce blocks, the same prefix and continuation in both
executions. The challenge row then has exactly the required ideal law. -/
theorem indexed_replay_law {n k g : ℕ} {β : Type} (F : PRFFunction n)
    (nonces : Fin k → Label n)
    (mark : (Fin k → OracleBlock (Fin g × Row × Bool) (n+1)) →
      (Fin g × Row → Label (n+1)) → Option (Fin k))
    (run : Bool → (Fin k → OracleBlock (Fin g × Row × Bool) (n+1)) →
      (Fin g × Row → Label (n+1)) → β)
    (miss : ∀ T R, mark T R = none → run false T R = run true T R)
    (factor : ∀ a (other : {i : Fin k // i ≠ a} → OracleBlock (Fin g × Row × Bool) (n+1)),
      ∃ c : Option (IdealIndexedChallenge n g β),
      ∀ fresh B R,
        (let T := restoreReplayBlock a other B
         if some a = mark T R then some (run fresh T R) else none) =
        c.map (fun data => data.resume (data.word F (nonces a) fresh B R))) :
    ((PMF.uniformOfFintype (Fin k → OracleBlock (Fin g × Row × Bool) (n+1))).bind fun T =>
      (PMF.uniformOfFintype (Fin g × Row → Label (n+1))).map (run false T)) =
    ((PMF.uniformOfFintype (Fin k → OracleBlock (Fin g × Row × Bool) (n+1))).bind fun T =>
      (PMF.uniformOfFintype (Fin g × Row → Label (n+1))).map (run true T)) := by
  apply replay_eq_of_activation_partition _ mark (run false) (run true) miss
  intro a other
  obtain ⟨c,hc⟩ := factor a other
  simp_rw [hc]
  cases c with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    exact idealIndexedChallenge_eq F (nonces a) c

end PPSLattice.GarbRows

end FILE_GarbIdealIndexedLaw

section FILE_GarbIdealRowTape

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace PPSLattice.GarbRows

def encodeIdealRows {n g : ℕ} (R : Fin g × Row → Label n) : Str :=
  (List.ofFn (fun (i : Fin g) r => R (i,r))).flatMap tableWord

private theorem readTables_take_count (n : ℕ) {a b : ℕ} (h : a ≤ b) (s : Str) :
    readTables n a s = (readTables n b s).take a := by
  induction a generalizing b s with
  | zero => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [readTables,List.take_succ_cons,ih (Nat.le_of_succ_le_succ h)]

theorem readTables_encodeIdealRows {n g a : ℕ} (R : Fin g × Row → Label n)
    (h : a ≤ g) :
    readTables n a (encodeIdealRows R) = List.ofFn (fun (i : Fin a) r => R (Fin.castLE h i,r)) := by
  rw [readTables_take_count n h]
  let L := List.ofFn (fun (i : Fin g) r => R (i,r))
  have hLen : L.length = g := List.length_ofFn
  have hr : readTables n g (encodeIdealRows R) = L := by
    change readTables n g (L.flatMap tableWord) = L
    simpa only [hLen,List.append_nil] using readTables_encoded L []
  rw [hr]
  apply List.ext_getElem
  · simp [hLen,Nat.min_eq_left h]
  · intro i hi hj
    simp only [L,List.getElem_take,List.getElem_ofFn]
    rfl

/-- Feeding a typed padded row table into the native bit tape gives precisely
the fair raw row tape used by the distinguisher. -/
theorem encodeIdealRows_law (n g : ℕ) :
    (PMF.uniformOfFintype (Fin g × Row → Label n)).map encodeIdealRows =
      AvgPHETH.uniformDist (4*n*g) := by
  change (PMF.uniformOfFintype (Fin g × Row → Label n)).map
      ((fun ts : List (Table n) => ts.flatMap tableWord) ∘
        fun (R : Fin g × Row → Label n) => List.ofFn (fun (i : Fin g) r => R (i,r))) = _
  rw [← PMF.map_comp,← readTables_padded_law,uniformTables_fromTape,uniformTables_word]

end PPSLattice.GarbRows

end FILE_GarbIdealRowTape

section FILE_GarbNativeIdealRender

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.GarbRows

open UniformPRF

/-- The native memo and row words at the challenge decode to the padded typed
tables used by the ideal circuit law. -/
theorem renderRequest_ideal_tables {n k g : ℕ} (F : PRFFamily) (p : ReplyRequest)
    (x : Str) (C : RestrictedDec.Circuit) (hC : RestrictedDec.decCircuit p.2.2.2 = some C)
    (he : BeyondDS.decNat (replayField p.1 3) ≤ (replayField p.1 13).length)
    (hs : BeyondDS.decNat (replayField p.1 2) ≤ (replayField p.1 13).length)
    (hc : (requestPlan p).1.length ≤ (replayField p.1 13).length)
    (hx : x.length = BeyondDS.decNat (replayField p.1 3)) (hu : 0 < x.length)
    (hX : x = replayField p.2.1 2)
    (hn : BeyondDS.decNat (replayField p.1 0) = n)
    (nonces : Fin k → Label n) (hNonce : Function.Injective nonces) (a : Fin k)
    (hCurrent : requestNonce p = List.ofFn (nonces a))
    (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (R : Fin g × Row → Label (n+1))
    (hMemo : decodeMemo (replayField p.1 12) = batchLog nonces T)
    (hRows : replayField p.1 9 = encodeIdealRows R)
    (hg : (FixedTopology.compile (BeyondDS.decNat (replayField p.1 3))
          (BeyondDS.decNat (replayField p.1 2)) C).1.length ≤ g) :
    let plan := FixedTopology.compile (BeyondDS.decNat (replayField p.1 3))
      (BeyondDS.decNat (replayField p.1 2)) C
    let K := fullKey n (BeyondDS.decNat (replayField p.1 3)) (replayField p.1 7) (replayField p.1 8)
    let wire := BeyondDS.decNat (replayField p.1 4)
    let side := (replayField p.1 5).head?.getD false
    renderRequest (prfWord F) p true =
      oracleChallengeWord (F n) (List.ofFn (nonces a)) K x plan.1 plan.2 wire side
        (oracleFromBlock (nonceLocalAddress (nonces a)) (T a))
        (requestCut p + ((replayField p.1 11).head?.getD false).toNat)
        (fun i r => R (Fin.castLE hg i,r)) := by
  let plan := FixedTopology.compile (BeyondDS.decNat (replayField p.1 3))
    (BeyondDS.decNat (replayField p.1 2)) C
  let ell := BeyondDS.decNat (replayField p.1 3)
  let wire := BeyondDS.decNat (replayField p.1 4)
  let side := (replayField p.1 5).head?.getD false
  let q := requestCut p
  let fresh := (replayField p.1 11).head?.getD false
  let K := fullKey n ell (replayField p.1 7) (replayField p.1 8)
  obtain hRender := renderRequest_exact F p true x C hC he hs hc hx hu hX
  change renderRequest (prfWord F) p true =
    renderOracleCircuit (F (BeyondDS.decNat (replayField p.1 0))) (requestNonce p)
      (fullKey _ ell (replayField p.1 7) (replayField p.1 8)) x plan.1 plan.2 wire side
      (fun addr => readLabel (_+1) (replayLookup addr (decodeMemo (replayField p.1 12))))
      (if fresh then q+1 else q) (readTables (_+1) plan.1.length (replayField p.1 9)) at hRender
  rw [hn,hCurrent,hMemo,hRows,readTables_encodeIdealRows R hg] at hRender
  rw [hRender]
  have hf : (if fresh then q+1 else q) = q+fresh.toNat := by cases fresh <;> rfl
  rw [hf]
  exact renderOracleCircuit_batchLog (F n) nonces hNonce T a K x plan.1 plan.2 wire side
    (q+fresh.toNat) (fun i r => R (Fin.castLE hg i,r)) hg

end PPSLattice.GarbRows

end FILE_GarbNativeIdealRender

section FILE_GarbMarkedCut

set_option autoImplicit false
set_option maxHeartbeats 1900000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

theorem rowNumber_roundtrip (cut : ℕ) :
    rowNumber (rowOfNumber cut) = cut%4 := by
  have hLen : cut%4 < 4 := Nat.mod_lt _ (by decide)
  have h₂ : cut%2 = (cut%4)%2 := by omega
  unfold rowOfNumber rowNumber
  rw [h₂]
  interval_cases cut%4 <;> decide

theorem cellNumber_roundtrip (cut : ℕ) :
    cellNumber (cut/4) (rowOfNumber cut) = cut := by
  unfold cellNumber
  rw [rowNumber_roundtrip]
  omega

/-- Return the hidden key for the one row changed at the current cut, if
there is such a row. Its choice reads only wire colours and clear values. -/
def electedKey {n : ℕ} (K : ℕ → WireKeys n) (x : Str) (gs : List FixedTopology.Gate)
    (cut : ℕ) : Option (ℕ × Bool) :=
  if h : cut/4 < gs.length then
    let i : Fin gs.length := ⟨cut/4,h⟩
    let r := rowOfNumber cut
    if r ≠ activeRowAt K x gs i then some (portKeyAt K gs i r (hiddenPortAt K x gs i r))
    else none
  else none

end PPSLattice.GarbRows

end FILE_GarbMarkedCut

section FILE_GarbLocalTargetExact

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice.GarbRows

/-- The executable guard selects the hidden key elected by the semantic hybrid. -/
theorem checkTarget_exact (p : ReplyRequest)
    (h : FixedTopology.WellScoped (replayField p.2.1 2).length
      ((requestPlan p).1.map FixedTopology.interpret)) :
    let base := requestBase p true
    let keys := fullKey (BeyondDS.decNat base.1) base.2.2.2.1 base.2.1 base.2.2.1
    let chosen := requestOracle p true
    checkTarget p = decide (electedKey keys (replayField p.2.1 2)
      ((requestPlan p).1.map FixedTopology.interpret) (requestCut p) = some (chosen.2.1,chosen.2.2.1)) := by
  let base := requestBase p true
  let keys := fullKey (BeyondDS.decNat base.1) base.2.2.2.1 base.2.1 base.2.2.1
  let chosen := requestOracle p true
  let gs := (requestPlan p).1
  let G := gs.map FixedTopology.interpret
  let cut := requestCut p
  let x := replayField p.2.1 2
  let r := rowOfNumber cut
  let i := cut/4
  have hClear : requestClear p true = FixedTopology.run x G := by
    unfold requestClear x G gs
    simp only [if_true,clearTape_exact]
  change (decide (i<gs.length) &&
      (nativeTarget base (requestClear p true) (gs.getD i (0,0,0)) r).1 &&
      decide ((nativeTarget base (requestClear p true) (gs.getD i (0,0,0)) r).2.2.1=chosen.2.1) &&
      decide ((nativeTarget base (requestClear p true) (gs.getD i (0,0,0)) r).2.2.2=chosen.2.2.1)) =
    decide (electedKey keys x G cut = some (chosen.2.1,chosen.2.2.1))
  have hLen : G.length = gs.length := List.length_map _
  by_cases hi : i<gs.length
  · have hI : i < G.length := hLen.symm ▸ hi
    let index : Fin gs.length := ⟨i,hi⟩
    let which : Fin G.length := ⟨i,hI⟩
    let port := hiddenPortAt keys x G which r
    let key := portKeyAt keys G which r port
    have hSel : nativeTarget base (requestClear p true) (gs.getD i (0,0,0)) r =
        (decide (r ≠ activeRowAt keys x G which),port,key.1,key.2) := by
      rw [hClear,List.getD_eq_getElem gs (0,0,0) hi]
      exact nativeTarget_exact base.1 base.2.1 base.2.2.1 base.2.2.2.2
        base.2.2.2.1 x gs index r h
    have hElection : electedKey keys x G cut =
        if r ≠ activeRowAt keys x G which then some key else none := by
      unfold electedKey
      exact dif_pos hI
    rw [hSel,hElection]
    apply Bool.eq_iff_iff.mpr
    by_cases hr : r ≠ activeRowAt keys x G which
    · rw [if_pos hr]
      simp [hi,hr,Prod.ext_iff]
    · rw [if_neg hr]
      simp [hr]
  · have hI : ¬ i < G.length := hLen.symm ▸ hi
    have hElection : electedKey keys x G cut = none := dif_neg hI
    simp [hi,hElection]

end PPSLattice.GarbRows

end FILE_GarbLocalTargetExact

section FILE_GarbReplayMemoRows

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

/-- Two cached transcripts agree at every address the specified nonce may use.
The statement allows arbitrary gate words, including malformed inputs. -/
def NonceMemoAgreement (nonce : Str) (left right : Memo) : Prop :=
  ∀ (gate : Str) (r : Row) (port : Bool),
    replayLookup (nativeAddress nonce gate r port) left =
      replayLookup (nativeAddress nonce gate r port) right

theorem nativeOraclePad_memo_congr (M : Str → Str) (p : RealContext) (slot : ℕ) (hidden : Bool)
    (left right : Memo) (h : NonceMemoAgreement p.2.2.2.2 left right)
    (gate : Str) (r : Row) (port : Bool) (wire : ℕ) (side : Bool) :
    nativeOraclePad M (p,slot,hidden,left) gate r port wire side =
      nativeOraclePad M (p,slot,hidden,right) gate r port wire side := by
  unfold nativeOraclePad
  dsimp only
  rw [h gate r port]

theorem nativeOracleRow_memo_congr (M : Str → Str) (p : RealContext) (slot : ℕ) (hidden : Bool)
    (left right : Memo) (h : NonceMemoAgreement p.2.2.2.2 left right)
    (gate : Str) (out : ℕ) (g : FixedTopology.GateCode) (r : Row) :
    nativeOracleRow M (p,slot,hidden,left) gate out g r =
      nativeOracleRow M (p,slot,hidden,right) gate out g r := by
  unfold nativeOracleRow
  dsimp only
  rw [nativeOraclePad_memo_congr M p slot hidden left right h gate r false,
    nativeOraclePad_memo_congr M p slot hidden left right h gate r true]

end PPSLattice.GarbRows

end FILE_GarbReplayMemoRows

section FILE_GarbBatchLocality

open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.GarbRows

open UniformPRF

private theorem lookup_map_agree {δ : Type} (l : List δ) (q : Str)
    (addr val₀ val₁ : δ → Str) (h : ∀ t ∈ l, q = addr t → val₀ t = val₁ t) :
    (l.map fun t => (addr t,val₀ t)).lookup q = (l.map fun t => (addr t,val₁ t)).lookup q := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons,List.lookup_cons]
    by_cases he : q = addr t
    · simp only [beq_iff_eq.mpr he,h t List.mem_cons_self he]
    · simp only [beq_eq_false_iff_ne.mpr he]
      exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- All arbitrary native queries for this nonce depend exclusively on its
own block in the indexed batch, even for an out-of-range gate word. -/
theorem batchLog_nonceAgreement {n k g : ℕ} (nonces : Fin k → Label n)
    (hNonce : Function.Injective nonces)
    (T₀ T₁ : Fin k → OracleBlock (Fin g × Row × Bool) (n+1)) (a : Fin k)
    (h : T₀ a = T₁ a) :
    NonceMemoAgreement (List.ofFn (nonces a)) (batchLog nonces T₀) (batchLog nonces T₁) := by
  intro gate r port
  rw [replayLookup_exact,replayLookup_exact]
  apply congrArg (fun b : Option Str => b.getD [])
  simp only [batchLog,← List.map_reverse]
  apply lookup_map_agree
  intro t _ he
  have hNonceWord : List.ofFn (nonces a) = List.ofFn (nonces t.1) := by
    have hh := congrArg (fun w => (BeyondDS.untup w).getD 0 []) he
    simpa only [indexedAddress,padAddress,nativeAddress,BeyondDS.untup_tup_checked,List.getD_cons_zero] using hh
  have ht : a = t.1 := hNonce (List.ofFn_injective hNonceWord)
  rw [← ht,h]

theorem batchLog_restore_nonceAgreement {n k g : ℕ} (nonces : Fin k → Label n)
    (hNonce : Function.Injective nonces) (a b : Fin k) (hab : b ≠ a)
    (other : {i : Fin k // i ≠ a} → OracleBlock (Fin g × Row × Bool) (n+1))
    (B₀ B₁ : OracleBlock (Fin g × Row × Bool) (n+1)) :
    NonceMemoAgreement (List.ofFn (nonces b))
      (batchLog nonces (restoreReplayBlock a other B₀)) (batchLog nonces (restoreReplayBlock a other B₁)) := by
  apply batchLog_nonceAgreement nonces hNonce _ _ b
  simp only [restoreReplayBlock_off hab]

end PPSLattice.GarbRows

end FILE_GarbBatchLocality

section FILE_GarbLocalReplayActions

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- The controller chooses a reply kind and its body before receiving that reply.
The resume function retains only the local state needed to build the next frame. -/
inductive LocalReplayAction
  | noReply (frame : ReactiveTape.Frame)
  | input (body : Str) (resume : Str → ReactiveTape.Frame)
  | aux (body : Str) (resume : Str → ReactiveTape.Frame)
  | challenge (body : Str) (resume : Bool × Str → ReactiveTape.Frame)

def LocalReplayAction.interpret (R : ReplayReplies) (ctx frame coins : Str) :
    LocalReplayAction → ReactiveTape.Frame
  | .noReply result => result
  | .input body resume => resume (R.input (ctx,frame,coins,body))
  | .aux body resume => resume (R.aux (ctx,frame,coins,body))
  | .challenge body resume => resume (R.challenge (ctx,frame,coins,body))

private def actionNext (phase index x st reply : Str) : ReactiveTape.Frame :=
  (false,false,replayFrame phase (true::index) x st reply)

private def actionFinish (hit bit : Bool) : ReactiveTape.Frame := (true,hit && bit,[])

private def actionCircuitOK (capField code : Str) : Bool :=
  circuitAdmissible code && decide ((nativeCircuit code).1.length ≤ BeyondDS.decNat capField)

/-- Only the six public controller fields, current frame, and current fair block
are used to make the decision. The reply policies are applied separately. -/
def classifyReplayFields (machine : Str → Str)
    (security limit cap width wireField sideField frame coins : Str) : LocalReplayAction :=
  let phaseWord := replayField frame 0
  let phase := BeyondDS.decNat phaseWord
  let index := replayField frame 1
  let x := replayField frame 2
  let budget := BeyondDS.decNat limit
  let out := machine (BeyondDS.tup [security,replayField frame 3,replayField frame 4,coins.take budget])
  let st := (replayField out 0).take budget
  let move := (replayField out 1).take budget
  let tag := moveTag (replayField move 0)
  let body := replayField move 1
  let hit := decide (phase=2)
  let fallback := (coins.drop budget).head?.getD false
  if budget ≤ BeyondDS.decNat index then .noReply (actionFinish hit fallback) else
  if tag=0 then
    if actionCircuitOK cap body then .aux body (actionNext phaseWord index x st)
    else .noReply (actionNext phaseWord index x st [])
  else if tag=1 then
    let ell := BeyondDS.decNat width
    let wire := BeyondDS.decNat wireField
    let side := sideField.head?.getD false
    if phase=0 ∧ body.length=ell then
      if wire < ell ∧ body.getD wire false=side then .noReply (actionFinish false false)
      else .input body (actionNext (encNat 1) index body st)
    else .noReply (actionFinish hit fallback)
  else if tag=2 then
    if phase=1 ∧ actionCircuitOK cap body = true then
      .challenge body (fun response =>
        if response.1 then actionNext (encNat 2) index x st response.2
        else actionFinish false false)
    else .noReply (actionFinish hit fallback)
  else
    if phase=2 then .noReply (actionFinish true (body.head?.getD false))
    else .noReply (actionFinish false fallback)

def classifyLocalReplay (machine : Str → Str) (ctx frame coins : Str) : LocalReplayAction :=
  classifyReplayFields machine (replayField ctx 0) (replayField ctx 1) (replayField ctx 2)
    (replayField ctx 3) (replayField ctx 4) (replayField ctx 5) frame coins

theorem classifyLocalReplay_congr_context (machine : Str → Str) (ctx ctx' frame coins : Str)
    (h : ∀ j < 6, replayField ctx j = replayField ctx' j) :
    classifyLocalReplay machine ctx frame coins = classifyLocalReplay machine ctx' frame coins := by
  unfold classifyLocalReplay
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]

private theorem interpret_ite (R : ReplayReplies) (ctx frame coins : Str)
    (p : Prop) [Decidable p] (a b : LocalReplayAction) :
    (if p then a else b).interpret R ctx frame coins =
      if p then a.interpret R ctx frame coins else b.interpret R ctx frame coins :=
  apply_ite (LocalReplayAction.interpret R ctx frame coins) p a b

theorem interpret_classifyLocalReplay (machine : Str → Str) (R : ReplayReplies)
    (ctx frame coins : Str) :
    (classifyLocalReplay machine ctx frame coins).interpret R ctx frame coins =
      localReplayStep machine R (ctx,frame,coins) := by
  simp only [classifyLocalReplay,classifyReplayFields,localReplayStep,interpret_ite]
  simp only [LocalReplayAction.interpret]
  refine if_congr Iff.rfl rfl ?_
  refine if_congr Iff.rfl ?_ rfl
  exact (apply_ite _ _ _ _).symm

/-- Every accepted nonterminal controller branch increments the unary cursor.
Once the challenge has been delivered, every further nonterminal branch is
auxiliary and retains phase two. -/
theorem localReplayStep_progress (machine : Str → Str) (R : ReplayReplies)
    (ctx frame coins : Str) :
    let result := localReplayStep machine R (ctx,frame,coins)
    result.1 = false →
      BeyondDS.decNat (replayField result.2.2 1) = BeyondDS.decNat (replayField frame 1)+1 ∧
      (BeyondDS.decNat (replayField frame 0) = 2 →
        BeyondDS.decNat (replayField result.2.2 0) = 2) := by
  let Progress (result : ReactiveTape.Frame) : Prop :=
    result.1 = false →
      BeyondDS.decNat (replayField result.2.2 1) = BeyondDS.decNat (replayField frame 1)+1 ∧
      (BeyondDS.decNat (replayField frame 0) = 2 →
        BeyondDS.decNat (replayField result.2.2 0) = 2)
  change Progress _
  have noProgress (hit bit : Bool) : Progress (actionFinish hit bit) := by
    simp [Progress,actionFinish]
  have nextProgress (phase x st reply : Str)
      (h : BeyondDS.decNat (replayField frame 0) = 2 → BeyondDS.decNat phase = 2) :
      Progress (actionNext phase (replayField frame 1) x st reply) := by
    intro _
    refine ⟨?_,?_⟩
    · simp [actionNext,replayFrame,replayField,BeyondDS.untup_tup_checked,BeyondDS.decNat]
    · simpa only [actionNext,replayFrame,replayField,BeyondDS.untup_tup_checked,List.getD_cons_zero]
        using h
  unfold localReplayStep
  dsimp only
  split
  · exact noProgress _ _
  split
  · exact nextProgress _ _ _ _ id
  split
  · split
    · rename_i hInput
      split
      · exact noProgress _ _
      · apply nextProgress
        intro hPhase
        exact False.elim (by omega)
    · exact noProgress _ _
  split
  · split
    · split
      · apply nextProgress
        intro _
        exact BeyondDS.decNat_encNat_checked 2
      · exact noProgress _ _
    · exact noProgress _ _
  split <;> exact noProgress _ _

theorem classifyLocalReplay_challenge_spec (machine : Str → Str) (ctx frame coins body : Str)
    (resume : Bool × Str → ReactiveTape.Frame)
    (h : classifyLocalReplay machine ctx frame coins = .challenge body resume) :
    BeyondDS.decNat (replayField frame 0) = 1 ∧ circuitAdmissible body = true ∧
    (nativeCircuit body).1.length ≤ BeyondDS.decNat (replayField ctx 2) ∧
    body.length ≤ BeyondDS.decNat (replayField ctx 1) ∧
    (∀ word, (resume (true,word)).1 = false ∧
      BeyondDS.decNat (replayField (resume (true,word)).2.2 0) = 2 ∧
      BeyondDS.decNat (replayField (resume (true,word)).2.2 1) =
        BeyondDS.decNat (replayField frame 1)+1) := by
  unfold classifyLocalReplay classifyReplayFields at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · split at h <;> contradiction
  split at h
  · split at h
    · split at h <;> contradiction
    · contradiction
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl,rfl⟩ := LocalReplayAction.challenge.inj h
      have hOK := hc.2
      unfold actionCircuitOK at hOK
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hOK
      refine ⟨hc.1,hOK.1,hOK.2,?_,?_⟩
      · unfold replayField
        exact (BeyondDS.untup_field_length_le _ _).trans (List.length_take_le _ _)
      · intro word
        simp only [if_true,actionNext,replayFrame,replayField,BeyondDS.untup_tup_checked,
          List.getD_cons_zero,List.getD_cons_succ,BeyondDS.decNat_encNat_checked]
        exact ⟨True.intro,True.intro,rfl⟩
    · contradiction
  split at h <;> contradiction

theorem classifyLocalReplay_challenge_phase (machine : Str → Str) (ctx frame coins body : Str)
    (resume : Bool × Str → ReactiveTape.Frame)
    (h : classifyLocalReplay machine ctx frame coins = .challenge body resume) :
    BeyondDS.decNat (replayField frame 0) = 1 :=
  (classifyLocalReplay_challenge_spec machine ctx frame coins body resume h).1

theorem classifyLocalReplay_challenge_cursor_lt (machine : Str → Str) (ctx frame coins body : Str)
    (resume : Bool × Str → ReactiveTape.Frame)
    (h : classifyLocalReplay machine ctx frame coins = .challenge body resume) :
    BeyondDS.decNat (replayField frame 1) < BeyondDS.decNat (replayField ctx 1) := by
  unfold classifyLocalReplay classifyReplayFields at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hLimit
    exact Nat.lt_of_not_ge hLimit

end PPSLattice.GarbRows

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity

end PPSLattice.GarbRows

end FILE_GarbLocalReplayActions

section FILE_GarbReplayMemoIndependence

set_option autoImplicit false
set_option maxHeartbeats 1600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

/-- Only the row tape, replacement switch, and oracle log may differ. -/
def ReplayContextAgreement (left right : Str) : Prop :=
  ∀ i : ℕ, i ≠ 9 → i ≠ 11 → i ≠ 12 → replayField left i = replayField right i

theorem ReplayContextAgreement.classification {left right : Str} (h : ReplayContextAgreement left right)
    (machine : Str → Str) (frame coins : Str) :
    classifyLocalReplay machine left frame coins = classifyLocalReplay machine right frame coins :=
  classifyLocalReplay_congr_context _ _ _ _ _ (fun i hi => h i (by omega) (by omega) (by omega))

theorem ReplayContextAgreement.nonce {left right : Str} (h : ReplayContextAgreement left right)
    (frame coins body : Str) :
    requestNonce (left,frame,coins,body) = requestNonce (right,frame,coins,body) := by
  unfold requestNonce
  rw [h 6 (by decide) (by decide) (by decide)]

theorem ReplayContextAgreement.plan {left right : Str} (h : ReplayContextAgreement left right)
    (frame coins body : Str) :
    requestPlan (left,frame,coins,body) = requestPlan (right,frame,coins,body) := by
  unfold requestPlan
  rw [h 13 (by decide) (by decide) (by decide),h 3 (by decide) (by decide) (by decide),h 2 (by decide) (by decide) (by decide)]

theorem ReplayContextAgreement.base {left right : Str} (h : ReplayContextAgreement left right)
    (frame coins body : Str) (challenge : Bool) :
    requestBase (left,frame,coins,body) challenge = requestBase (right,frame,coins,body) challenge := by
  unfold requestBase
  rw [h 1 (by decide) (by decide) (by decide),h 0 (by decide) (by decide) (by decide),h 7 (by decide) (by decide) (by decide),
    h 8 (by decide) (by decide) (by decide),h 3 (by decide) (by decide) (by decide),h.nonce frame coins body]

theorem ReplayContextAgreement.input {left right : Str} (h : ReplayContextAgreement left right)
    (frame coins body : Str) :
    requestInputWord (left,frame,coins,body) = requestInputWord (right,frame,coins,body) := by
  unfold requestInputWord
  rw [h 0 (by decide) (by decide) (by decide),h 2 (by decide) (by decide) (by decide),h 3 (by decide) (by decide) (by decide),
    h 7 (by decide) (by decide) (by decide)]

theorem ReplayContextAgreement.clear {left right : Str} (h : ReplayContextAgreement left right)
    (frame coins body : Str) (challenge : Bool) :
    requestClear (left,frame,coins,body) challenge =
      requestClear (right,frame,coins,body) challenge := by
  unfold requestClear
  rw [h 13 (by decide) (by decide) (by decide),h 3 (by decide) (by decide) (by decide),h.plan frame coins body]

theorem ReplayContextAgreement.target {left right : Str} (h : ReplayContextAgreement left right)
    (frame coins body : Str) :
    checkTarget (left,frame,coins,body) = checkTarget (right,frame,coins,body) := by
  unfold checkTarget requestOracle requestCut
  rw [h.plan frame coins body,h 10 (by decide) (by decide) (by decide),h.base frame coins body true,
    h.clear frame coins body true,h 4 (by decide) (by decide) (by decide),h 5 (by decide) (by decide) (by decide)]

theorem nativeHybridRow_memo_congr (M : Str → Str) (p : RealContext) (slot : ℕ) (hidden : Bool)
    (left right : Memo) (h : NonceMemoAgreement p.2.2.2.2 left right)
    (clear rowTape : Str) (cut : ℕ) (clock : Str) (i : ℕ) (g : FixedTopology.GateCode) (r : Row) :
    nativeHybridRow M ((p,slot,hidden,left),clear,rowTape,cut,clock) i g r =
      nativeHybridRow M ((p,slot,hidden,right),clear,rowTape,cut,clock) i g r := by
  unfold nativeHybridRow
  dsimp only
  rw [nativeOracleRow_memo_congr M p slot hidden left right h]

theorem nativeHybridBits_memo_congr (M : Str → Str) (p : RealContext) (slot : ℕ) (hidden : Bool)
    (left right : Memo) (h : NonceMemoAgreement p.2.2.2.2 left right)
    (clear rowTape : Str) (cut : ℕ) (clock : Str) (gates : List FixedTopology.GateCode)
    (outs : List ℕ) :
    nativeHybridBits M ((p,slot,hidden,left),clear,rowTape,cut,clock) gates outs =
      nativeHybridBits M ((p,slot,hidden,right),clear,rowTape,cut,clock) gates outs := by
  have hRows (i : ℕ) (g : FixedTopology.GateCode) :
      nativeHybridTableWord M ((p,slot,hidden,left),clear,rowTape,cut,clock) i g =
        nativeHybridTableWord M ((p,slot,hidden,right),clear,rowTape,cut,clock) i g := by
    unfold nativeHybridTableWord
    congr 1
    funext r
    exact nativeHybridRow_memo_congr M p slot hidden left right h clear rowTape cut clock i g r
  unfold nativeHybridBits nativeHybridPayload
  dsimp only
  rw [show nativeHybridTableWord M ((p,slot,hidden,left),clear,rowTape,cut,clock) =
      nativeHybridTableWord M ((p,slot,hidden,right),clear,rowTape,cut,clock) from
    funext fun i => funext (hRows i)]

theorem nativeHybridBits_zero_tape (M : Str → Str) (ctx : OracleContext)
    (clear left right clock : Str) (gates : List FixedTopology.GateCode) (outs : List ℕ) :
    nativeHybridBits M (ctx,clear,left,0,clock) gates outs =
      nativeHybridBits M (ctx,clear,right,0,clock) gates outs := by rfl

/-- The renderer depends only on the values at its own nonce. The replacement
switch affects challenge rendering. -/
theorem renderRequest_congr_memo (M : Str → Str) {left right : Str}
    (h : ReplayContextAgreement left right) (frame coins body : Str) (challenge : Bool)
    (hFresh : challenge = false ∨
      (replayField left 11 = replayField right 11 ∧ replayField left 9 = replayField right 9))
    (hMemo : NonceMemoAgreement (requestNonce (left,frame,coins,body))
      (decodeMemo (replayField left 12)) (decodeMemo (replayField right 12))) :
    renderRequest M (left,frame,coins,body) challenge =
      renderRequest M (right,frame,coins,body) challenge := by
  unfold renderRequest requestJob requestOracle requestCut
  rw [h.plan frame coins body, h.base frame coins body challenge, h.clear frame coins body challenge,
    h 4 (by decide) (by decide) (by decide), h 5 (by decide) (by decide) (by decide),
    h 10 (by decide) (by decide) (by decide), h 13 (by decide) (by decide) (by decide)]
  have hMemo' : NonceMemoAgreement (requestNonce (right,frame,coins,body))
      (decodeMemo (replayField left 12)) (decodeMemo (replayField right 12)) :=
    h.nonce frame coins body ▸ hMemo
  rcases hFresh with hAux | hChal
  · subst challenge
    trans nativeHybridBits M
      ((requestBase (right,frame,coins,body) false,
        if false || decide (BeyondDS.decNat (replayField right 4) <
            (requestBase (right,frame,coins,body) false).2.2.2.1) then
          BeyondDS.decNat (replayField right 4) else
          (requestBase (right,frame,coins,body) false).2.2.2.1 + (requestPlan (right,frame,coins,body)).1.length,
        (replayField right 5).head?.getD false,decodeMemo (replayField right 12)),
        requestClear (right,frame,coins,body) false,replayField left 9,0,replayField right 13)
      (requestPlan (right,frame,coins,body)).1 (requestPlan (right,frame,coins,body)).2
    · exact nativeHybridBits_memo_congr _ _ _ _ _ _ hMemo' _ _ _ _ _ _
    · apply nativeHybridBits_zero_tape
  · rw [hChal.1,hChal.2]
    exact nativeHybridBits_memo_congr _ _ _ _ _ _ hMemo' _ _ _ _ _ _

/-- A change of the replacement switch preserves every step before the
challenge. For a challenge step itself, the switch must agree as well. -/
theorem localReplayStep_congr_memo (machine M : Str → Str) {left right : Str}
    (h : ReplayContextAgreement left right) (frame coins : Str)
    (hMemo : NonceMemoAgreement (requestNonce (left,frame,coins,[]))
      (decodeMemo (replayField left 12)) (decodeMemo (replayField right 12)))
    (hFresh : ∀ body resume,
      classifyLocalReplay machine left frame coins = .challenge body resume →
      checkTarget (left,frame,coins,body) = true →
      replayField left 11 = replayField right 11 ∧ replayField left 9 = replayField right 9) :
    localReplayStep machine (actualReplies M) (left,frame,coins) =
      localReplayStep machine (actualReplies M) (right,frame,coins) := by
  rw [← interpret_classifyLocalReplay, ← interpret_classifyLocalReplay,
    ← h.classification machine frame coins]
  cases hc : classifyLocalReplay machine left frame coins with
  | noReply result => rfl
  | input body resume =>
    exact congrArg resume (h.input frame coins body)
  | aux body resume =>
    exact congrArg resume (renderRequest_congr_memo M h frame coins body false (Or.inl rfl) hMemo)
  | challenge body resume =>
    change resume (if checkTarget (left,frame,coins,body) then
        (true,renderRequest M (left,frame,coins,body) true) else (false,[])) =
      resume (if checkTarget (right,frame,coins,body) then
        (true,renderRequest M (right,frame,coins,body) true) else (false,[]))
    by_cases ht : checkTarget (left,frame,coins,body) = true
    · rw [← h.target frame coins body,if_pos ht,if_pos ht]
      rw [renderRequest_congr_memo M h frame coins body true
        (Or.inr (hFresh body resume hc ht)) hMemo]
    · rw [← h.target frame coins body,if_neg ht,if_neg ht]

end PPSLattice.GarbRows

end FILE_GarbReplayMemoIndependence

section FILE_GarbReplaySplit

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.ReactiveTape

/-- Continue with exactly the frame cap and fair-tape consumption of one native
activation, using a supplied reply frame. -/
def advanceWith (s : State) (next : Frame) : State :=
  (s.1,(next.1,next.2.1,next.2.2.take s.1.2.1.length),s.2.2.drop s.1.2.2.length)

def currentCoins (s : State) : Str := s.2.2.take s.1.2.2.length

def withReplayContext (s : State) (ctx : Str) : State :=
  ((ctx,s.1.2),s.2)

end PPSLattice.ReactiveTape

namespace PPSLattice.GarbRows

open ReactiveTape UniformPRF

/-- An activation is marked only when the classifier selects a legal challenge
and the native target check accepts it. -/
def acceptedReplayChallenge (machine : Str → Str) (s : State) :
    Option (Str × (Bool × Str → Frame)) :=
  if s.2.1.1 then none else
    match classifyLocalReplay machine s.1.1 s.2.1.2.2 (currentCoins s) with
    | .challenge body resume =>
        if checkTarget (s.1.1,s.2.1.2.2,currentCoins s,body) then some (body,resume) else none
    | _ => none

theorem acceptedReplayChallenge_congr (machine : Str → Str) (s : State) (ctx : Str)
    (h : ReplayContextAgreement s.1.1 ctx) :
    acceptedReplayChallenge machine (withReplayContext s ctx) = acceptedReplayChallenge machine s := by
  unfold acceptedReplayChallenge withReplayContext
  dsimp only
  have hCoins : currentCoins ((ctx,s.1.2),s.2) = currentCoins s := rfl
  rw [hCoins,← h.classification machine s.2.1.2.2 (currentCoins s)]
  cases classifyLocalReplay machine s.1.1 s.2.1.2.2 (currentCoins s) with
  | noReply t => rfl
  | input body resume => rfl
  | aux body resume => rfl
  | challenge body resume => dsimp only; rw [h.target s.2.1.2.2 (currentCoins s) body]

theorem replayStep_unmarked_context (machine M : Str → Str) (s : State) (ctx : Str) (tick : Bool)
    (h : ReplayContextAgreement s.1.1 ctx)
    (hMemo : NonceMemoAgreement (requestNonce (s.1.1,s.2.1.2.2,currentCoins s,[]))
      (decodeMemo (replayField s.1.1 12)) (decodeMemo (replayField ctx 12)))
    (hUnmarked : acceptedReplayChallenge machine s = none) :
    step (localReplayStep machine (actualReplies M)) (withReplayContext s ctx,tick) =
      withReplayContext (step (localReplayStep machine (actualReplies M)) (s,tick)) ctx := by
  by_cases hDone : s.2.1.1 = true
  · simp only [step,withReplayContext,hDone,if_true]
  · have hFresh body resume
        (ha : classifyLocalReplay machine s.1.1 s.2.1.2.2 (currentCoins s) = .challenge body resume)
        (ht : checkTarget (s.1.1,s.2.1.2.2,currentCoins s,body) = true) :

        replayField s.1.1 11 = replayField ctx 11 ∧ replayField s.1.1 9 = replayField ctx 9 := by
      simp only [acceptedReplayChallenge,hDone,ha,ht,if_true] at hUnmarked
      contradiction
    have hStep := localReplayStep_congr_memo machine M h s.2.1.2.2 (currentCoins s) hMemo hFresh
    simp only [step,withReplayContext,hDone]
    change advanceWith (withReplayContext s ctx)
        (localReplayStep machine (actualReplies M) (ctx,s.2.1.2.2,currentCoins s)) =
      withReplayContext (advanceWith s
        (localReplayStep machine (actualReplies M) (s.1.1,s.2.1.2.2,currentCoins s))) ctx
    rw [← hStep]
    rfl

theorem step_at_acceptedReplayChallenge (machine M : Str → Str) (s : State)
    (tick : Bool) (body : Str) (resume : Bool × Str → Frame)
    (h : acceptedReplayChallenge machine s = some (body,resume)) :
    step (localReplayStep machine (actualReplies M)) (s,tick) =
      advanceWith s (resume (true,renderRequest M (s.1.1,s.2.1.2.2,currentCoins s,body) true)) := by
  unfold acceptedReplayChallenge at h
  split at h
  · contradiction
  · rename_i hDone
    split at h
    all_goals try contradiction
    rename_i b continuation hAction
    split at h
    · rename_i hTarget
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold step
      dsimp only
      rw [if_neg hDone]
      rw [← interpret_classifyLocalReplay]
      change advanceWith s
        ((classifyLocalReplay machine s.1.1 s.2.1.2.2 (currentCoins s)).interpret (actualReplies M)
          s.1.1 s.2.1.2.2 (currentCoins s)) = _
      rw [hAction]
      simp only [LocalReplayAction.interpret,actualReplies,if_pos hTarget]
    · contradiction

end PPSLattice.GarbRows

end FILE_GarbReplaySplit

section FILE_GarbReplayIndexed

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.ReactiveTape

/-- State immediately before activation number i. -/
def replayPrefix (f : Step) (fuel : Str) (s : State) (i : ℕ) : State :=
  (fuel.take i).foldl (fun t tick => step f (t,tick)) s

theorem replayPrefix_succ (f : Step) (fuel : Str) (s : State) (i : ℕ) (hi : i < fuel.length) :
    replayPrefix f fuel s (i+1) = step f (replayPrefix f fuel s i,fuel[i]) := by
  unfold replayPrefix
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append]
  rfl

@[simp] theorem replayPrefix_context (f : Step) (fuel : Str) (s : State) (i : ℕ) :
    (replayPrefix f fuel s i).1 = s.1 := by
  unfold replayPrefix
  induction fuel.take i generalizing s with
  | nil => rfl
  | cons x xs ih =>
    exact ih (step f (s,x))

theorem run_replayPrefix (f : Step) (fuel : Str) (s : State) (i : ℕ) :
    run f (fuel,s) = run f (fuel.drop i,replayPrefix f fuel s i) := by
  unfold run replayPrefix
  rw [← List.foldl_append,List.take_append_drop]

theorem replayPrefix_congr_reachable (f f' : Step) (ctx : Str) (fuel : Str) (s : State)
    (i : ℕ) (hi : i ≤ fuel.length)
    (hStep : ∀ a : ℕ, ∀ ha : a < i,
      let t := replayPrefix f fuel s a
      let tick := fuel[a]'(ha.trans_le hi)
      step f' (withReplayContext t ctx,tick) = withReplayContext (step f (t,tick)) ctx) :
    replayPrefix f' fuel (withReplayContext s ctx) i =
      withReplayContext (replayPrefix f fuel s i) ctx := by
  induction i with
  | zero => rfl
  | succ a ih =>
    have ha : a < fuel.length := by omega
    rw [replayPrefix_succ _ _ _ _ ha,replayPrefix_succ _ _ _ _ ha]
    rw [ih (by omega) (fun b hb => hStep b (by omega))]
    exact hStep a (by omega)

/-- Suppress the branch unless the named activation is an accepted challenge.
The fixed-step mask makes no assertion about outputs in a nonmatching branch. -/
def maskMarkedAt {κ : Type} (mark : State → Option κ) (f : Step)
    (fuel : Str) (s : State) (i : ℕ) : Option Bool :=
  if i < fuel.length then
    let t := replayPrefix f fuel s i
    match mark t with
    | none => none
    | some _ => some (run f (fuel.drop i,t))
  else none

theorem maskMarkedAt_none {κ : Type} (mark : State → Option κ) (f : Step)
    (fuel : Str) (s : State) (i : ℕ)
    (h : mark (replayPrefix f fuel s i) = none) :
    maskMarkedAt mark f fuel s i = none := by
  simp only [maskMarkedAt,h,ite_self]

theorem maskMarkedAt_some {κ : Type} (mark : State → Option κ) (f : Step)
    (fuel : Str) (s : State) (i : ℕ) (hi : i < fuel.length) (k : κ)
    (h : mark (replayPrefix f fuel s i) = some k) :
    maskMarkedAt mark f fuel s i = some (run f (fuel,s)) := by
  rw [maskMarkedAt,if_pos hi]
  dsimp only
  rw [h]
  exact congrArg some (run_replayPrefix f fuel s i).symm

end PPSLattice.ReactiveTape

namespace PPSLattice.GarbRows

open ReactiveTape UniformPRF

def nativeCursor (s : State) : ℕ := BeyondDS.decNat (replayField s.2.1.2.2 1)
def nativePhase (s : State) : ℕ := BeyondDS.decNat (replayField s.2.1.2.2 0)

/-- A supported step fits if truncation leaves its nonterminal response frame
intact. Terminal frame words need no fit hypothesis. -/
def ReplayFrameFits (f : Step) (s : State) : Prop :=
  let out := f (s.1.1,s.2.1.2.2,currentCoins s)
  s.2.1.1 = false → out.1 = false → out.2.2.length ≤ s.1.2.1.length

theorem replayStep_active_progress (machine : Str → Str) (R : ReplayReplies) (s : State)
    (tick : Bool) (hFit : ReplayFrameFits (localReplayStep machine R) s)
    (hActive : (step (localReplayStep machine R) (s,tick)).2.1.1 = false) :
    nativeCursor (step (localReplayStep machine R) (s,tick)) = nativeCursor s+1 ∧
    (nativePhase s = 2 → nativePhase (step (localReplayStep machine R) (s,tick)) = 2) := by
  have hs : s.2.1.1 = false := by
    cases he : s.2.1.1
    · rfl
    · simp [step,he] at hActive
  have hn : (localReplayStep machine R (s.1.1,s.2.1.2.2,currentCoins s)).1 = false := by
    simpa [step,hs,currentCoins] using hActive
  have hf := hFit hs hn
  have hp := localReplayStep_progress machine R s.1.1 s.2.1.2.2 (currentCoins s) hn
  let out := localReplayStep machine R (s.1.1,s.2.1.2.2,currentCoins s)
  simp only [nativeCursor,nativePhase,step,hs,Bool.false_eq_true,if_false]
  change BeyondDS.decNat (replayField (out.2.2.take s.1.2.1.length) 1) =
    BeyondDS.decNat (replayField s.2.1.2.2 1)+1 ∧
    (BeyondDS.decNat (replayField s.2.1.2.2 0) = 2 →
      BeyondDS.decNat (replayField (out.2.2.take s.1.2.1.length) 0) = 2)
  rw [List.take_of_length_le hf]
  exact hp

theorem replayPrefix_active_cursor (machine : Str → Str) (R : ReplayReplies)
    (fuel : Str) (s : State) (i : ℕ) (hi : i ≤ fuel.length)
    (hFit : ∀ a < i, ReplayFrameFits (localReplayStep machine R)
      (replayPrefix (localReplayStep machine R) fuel s a))
    (hActive : (replayPrefix (localReplayStep machine R) fuel s i).2.1.1 = false) :
    nativeCursor (replayPrefix (localReplayStep machine R) fuel s i) = nativeCursor s+i ∧
    (nativePhase s = 2 → nativePhase (replayPrefix (localReplayStep machine R) fuel s i) = 2) := by
  induction i with
  | zero => exact ⟨Nat.add_zero _, id⟩
  | succ a ih =>
    let f := localReplayStep machine R
    let t := replayPrefix f fuel s a
    have ha : a < fuel.length := by omega
    have hNext := replayPrefix_succ f fuel s a ha
    rw [hNext] at hActive ⊢
    have hPrior : t.2.1.1 = false := by
      cases he : t.2.1.1
      · rfl
      · change (step f (t,fuel[a])).2.1.1 = false at hActive
        simp [step,he] at hActive
    obtain ⟨hCur,hPhase⟩ := ih (by omega) (fun b hb => hFit b (by omega)) hPrior
    obtain ⟨hc,hp⟩ := replayStep_active_progress machine R t fuel[a] (hFit a (by omega)) hActive
    exact ⟨by rw [hc,hCur]; rfl,hp ∘ hPhase⟩

theorem acceptedReplayChallenge_none_of_phase2 (machine : Str → Str) (s : State)
    (phase : nativePhase s = 2) : acceptedReplayChallenge machine s = none := by
  unfold acceptedReplayChallenge
  split
  · rfl
  · split
    · rename_i body resume he
      have hp := classifyLocalReplay_challenge_phase machine s.1.1 s.2.1.2.2 (currentCoins s) body resume he
      change BeyondDS.decNat (replayField s.2.1.2.2 0) = 2 at phase
      omega
    · rfl

theorem replayPrefix_unmarked_congr (machine M : Str → Str) (fuel : Str) (s : State) (ctx : Str)
    (i : ℕ) (hi : i ≤ fuel.length) (h : ReplayContextAgreement s.1.1 ctx)
    (hBefore : ∀ a < i,
      let t := replayPrefix (localReplayStep machine (actualReplies M)) fuel s a
      acceptedReplayChallenge machine t = none ∧
      NonceMemoAgreement (requestNonce (t.1.1,t.2.1.2.2,currentCoins t,[]))
        (decodeMemo (replayField t.1.1 12)) (decodeMemo (replayField ctx 12))) :
    let f := localReplayStep machine (actualReplies M)
    replayPrefix f fuel (withReplayContext s ctx) i =
      withReplayContext (replayPrefix f fuel s i) ctx := by
  dsimp only
  apply replayPrefix_congr_reachable _ _ _ _ _ _ hi
  intro a ha
  let t := replayPrefix (localReplayStep machine (actualReplies M)) fuel s a
  obtain ⟨hn,hMemo⟩ := hBefore a ha
  have hCtx : t.1.1 = s.1.1 := congrArg Prod.fst (replayPrefix_context _ _ _ _)
  exact replayStep_unmarked_context machine M t ctx _ (hCtx.symm ▸ h) hMemo hn

/-- A miss at this activation contributes nothing to this branch.
On acceptance splice its native challenge response into the exact suffix. -/
theorem maskAcceptedAt_splice (machine M : Str → Str) (fuel : Str) (s : State)
    (i : ℕ) (hi : i < fuel.length) (body : Str) (resume : Bool × Str → Frame)
    (h : acceptedReplayChallenge machine (replayPrefix (localReplayStep machine (actualReplies M)) fuel s i) =
      some (body,resume)) :
    let f := localReplayStep machine (actualReplies M)
    let t := replayPrefix f fuel s i
    maskMarkedAt (acceptedReplayChallenge machine) f fuel s i =
      some (run f (fuel.drop (i+1),
        advanceWith t (resume (true,renderRequest M (t.1.1,t.2.1.2.2,currentCoins t,body) true)))) := by
  dsimp only
  rw [maskMarkedAt_some _ _ _ _ _ hi _ h,run_replayPrefix (i := i+1),
    replayPrefix_succ _ _ _ _ hi,step_at_acceptedReplayChallenge _ _ _ _ _ _ h]

end PPSLattice.GarbRows

end FILE_GarbReplayIndexed

section FILE_GarbLocalInputWidth

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PPSLattice.GarbRows

/-- On entry to phase one, the stored input passed the original width check.
Auxiliary moves preserve it until the accepted challenge. -/
theorem localReplayStep_preserves_input_width (machine : Str → Str) (R : ReplayReplies)
    (ctx frame coins : Str)
    (hWidth : BeyondDS.decNat (replayField frame 0) = 1 →
      (replayField frame 2).length = BeyondDS.decNat (replayField ctx 3)) :
    let result := localReplayStep machine R (ctx,frame,coins)
    result.1 = false →
    BeyondDS.decNat (replayField result.2.2 0) = 1 →
    (replayField result.2.2 2).length = BeyondDS.decNat (replayField ctx 3) := by
  let Good (result : ReactiveTape.Frame) : Prop :=
    result.1 = false → BeyondDS.decNat (replayField result.2.2 0) = 1 →
      (replayField result.2.2 2).length = BeyondDS.decNat (replayField ctx 3)
  change Good _
  have stopped (hit bit : Bool) : Good (true,hit && bit,[]) := by simp [Good]
  have stepOK (phase input st reply : Str)
      (h : BeyondDS.decNat phase = 1 → input.length = BeyondDS.decNat (replayField ctx 3)) :
      Good (false,false,replayFrame phase (true::replayField frame 1) input st reply) := by
    simpa only [Good,replayFrame,replayField,BeyondDS.untup_tup_checked,List.getD_cons_zero,
      List.getD_cons_succ] using (fun (_ : false = false) => h)
  unfold localReplayStep
  dsimp only
  split
  · exact stopped _ _
  split
  · exact stepOK _ _ _ _ hWidth
  split
  · split
    · rename_i hInput
      split
      · exact stopped _ _
      · exact stepOK _ _ _ _ (fun _ => hInput.2)
    · exact stopped _ _
  split
  · split
    · split
      · apply stepOK
        intro he
        simp only [BeyondDS.decNat_encNat_checked] at he
        omega
      · exact stopped _ _
    · exact stopped _ _
  split <;> exact stopped _ _

end PPSLattice.GarbRows

end FILE_GarbLocalInputWidth

section FILE_GarbPrefixInputWidth

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.GarbRows

open ReactiveTape

/-- The stored input on the exact reachable prefix has the announced width. -/
theorem replayPrefix_input_width (machine : Str → Str) (R : ReplayReplies)
    (fuel : Str) (s : State) (i : ℕ) (hi : i ≤ fuel.length)
    (hFit : ∀ a < i, ReplayFrameFits (localReplayStep machine R)
      (replayPrefix (localReplayStep machine R) fuel s a))
    (hInit : nativePhase s = 1 →
      (replayField s.2.1.2.2 2).length = BeyondDS.decNat (replayField s.1.1 3))
    (hActive : (replayPrefix (localReplayStep machine R) fuel s i).2.1.1 = false)
    (hPhase : nativePhase (replayPrefix (localReplayStep machine R) fuel s i) = 1) :
    (replayField (replayPrefix (localReplayStep machine R) fuel s i).2.1.2.2 2).length =
      BeyondDS.decNat (replayField s.1.1 3) := by
  induction i with
  | zero => exact hInit hPhase
  | succ a ih =>
    let f := localReplayStep machine R
    let t := replayPrefix f fuel s a
    let out := f (t.1.1,t.2.1.2.2,currentCoins t)
    have ha : a < fuel.length := by omega
    have hNext := replayPrefix_succ f fuel s a ha
    rw [hNext] at hActive hPhase ⊢
    have hPrior : t.2.1.1 = false := by
      cases he : t.2.1.1
      · rfl
      · change (step f (t,fuel[a])).2.1.1 = false at hActive
        simp [step,he] at hActive
    have hOut : out.1 = false := by
      change (step f (t,fuel[a])).2.1.1 = false at hActive
      simpa [step,hPrior,out,currentCoins] using hActive
    have hf := hFit a (by omega) hPrior hOut
    have ht : t.1.1 = s.1.1 := congrArg Prod.fst (replayPrefix_context _ _ _ _)
    have hBefore (hp : nativePhase t = 1) :
        (replayField t.2.1.2.2 2).length = BeyondDS.decNat (replayField t.1.1 3) := by
      rw [ht]
      exact ih (by omega) (fun b hb => hFit b (by omega)) hPrior hp
    have hWidth := localReplayStep_preserves_input_width machine R _ _ _ hBefore hOut
    change nativePhase (step f (t,fuel[a])) = 1 at hPhase
    change (replayField (step f (t,fuel[a])).2.1.2.2 2).length = _
    simp only [nativePhase,step,hPrior,Bool.false_eq_true,if_false] at hPhase
    simp only [step,hPrior,Bool.false_eq_true,if_false]
    change BeyondDS.decNat (replayField (out.2.2.take t.1.2.1.length) 0) = 1 at hPhase
    rw [List.take_of_length_le hf] at hPhase
    change (replayField (out.2.2.take t.1.2.1.length) 2).length = _
    rw [List.take_of_length_le hf,← ht]
    exact hWidth hPhase

end PPSLattice.GarbRows

end FILE_GarbPrefixInputWidth

section FILE_GarbIdealContext

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice.GarbRows

open UniformPRF ReactiveTape

def idealReplayContext {n k g : ℕ} (fixed : List Str) (nonces : Fin k → Label n)
    (fresh : Bool) (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (R : Fin g × Row → Label (n+1)) : Str :=
  BeyondDS.tup (((fixed.set 9 (encodeIdealRows R)).set 11 [fresh]).set 12 (memoWord (batchLog nonces T)))

theorem idealReplayContext_field {n k g : ℕ} (fixed : List Str) (nonces : Fin k → Label n)
    (fresh : Bool) (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (R : Fin g × Row → Label (n+1)) (i : ℕ) (h9 : i ≠ 9) (h11 : i ≠ 11) (h12 : i ≠ 12) :
    replayField (idealReplayContext fixed nonces fresh T R) i = fixed.getD i [] := by
  simp only [idealReplayContext,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne h12.symm,List.getElem?_set_ne h11.symm,List.getElem?_set_ne h9.symm]

theorem idealReplayContext_agree {n k g : ℕ} (fixed : List Str) (nonces : Fin k → Label n)
    (f₀ f₁ : Bool) (T₀ T₁ : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (R₀ R₁ : Fin g × Row → Label (n+1)) :
    ReplayContextAgreement (idealReplayContext fixed nonces f₀ T₀ R₀)
      (idealReplayContext fixed nonces f₁ T₁ R₁) := by
  intro i h9 h11 h12
  rw [idealReplayContext_field _ _ _ _ _ _ h9 h11 h12,
    idealReplayContext_field _ _ _ _ _ _ h9 h11 h12]

theorem idealReplayContext_rows {n k g : ℕ} (fixed : List Str) (nonces : Fin k → Label n)
    (fresh : Bool) (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (R : Fin g × Row → Label (n+1)) (h : 12 < fixed.length) :
    replayField (idealReplayContext fixed nonces fresh T R) 9 = encodeIdealRows R := by
  simp only [idealReplayContext,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by decide),List.getElem?_set_ne (by decide)]
  exact congrArg (fun q : Option Str => q.getD []) (List.getElem?_set_self (by omega))

theorem idealReplayContext_switch {n k g : ℕ} (fixed : List Str) (nonces : Fin k → Label n)
    (fresh : Bool) (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (R : Fin g × Row → Label (n+1)) (h : 12 < fixed.length) :
    (replayField (idealReplayContext fixed nonces fresh T R) 11).head?.getD false = fresh := by
  simp only [idealReplayContext,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by decide),List.getElem?_set_self (by simpa only [List.length_set] using Nat.lt_of_succ_lt h)]
  rfl

theorem idealReplayContext_memo {n k g : ℕ} (fixed : List Str) (nonces : Fin k → Label n)
    (fresh : Bool) (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (R : Fin g × Row → Label (n+1)) (h : 12 < fixed.length) :
    decodeMemo (replayField (idealReplayContext fixed nonces fresh T R) 12) = batchLog nonces T := by
  simp only [idealReplayContext,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self (by simpa only [List.length_set] using h)]
  exact decodeMemo_word _

theorem idealReplayContext_nonce {n k g : ℕ} (fixed : List Str) (nonces : Fin k → Label n)
    (fresh : Bool) (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (R : Fin g × Row → Label (n+1)) (frame coins body : Str) (a : Fin k)
    (hPool : fixed.getD 6 [] = BeyondDS.tup (List.ofFn (fun i => List.ofFn (nonces i))))
    (ha : BeyondDS.decNat (replayField frame 1) = a.val) :
    requestNonce (idealReplayContext fixed nonces fresh T R,frame,coins,body) =
      List.ofFn (nonces a) := by
  unfold requestNonce
  dsimp only
  rw [idealReplayContext_field _ _ _ _ _ _ (by decide) (by decide) (by decide),hPool,ha,
    BeyondDS.untup_tup_checked,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using a.isLt)]
  simp only [List.getElem_ofFn,Fin.eta]

end PPSLattice.GarbRows

end FILE_GarbIdealContext

section FILE_GarbIdealNativeHit

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace PPSLattice.GarbRows

open UniformPRF

theorem checkTarget_elected_compiled (p : ReplyRequest) (C : RestrictedDec.Circuit)
    (hC : RestrictedDec.decCircuit p.2.2.2 = some C)
    (he : BeyondDS.decNat (replayField p.1 3) ≤ (replayField p.1 13).length)
    (hs : BeyondDS.decNat (replayField p.1 2) ≤ (replayField p.1 13).length)
    (hx : (replayField p.2.1 2).length = BeyondDS.decNat (replayField p.1 3))
    (hu : 0 < BeyondDS.decNat (replayField p.1 3))
    (h : checkTarget p = true) :
    let ell := BeyondDS.decNat (replayField p.1 3)
    let plan := FixedTopology.compile ell (BeyondDS.decNat (replayField p.1 2)) C
    let K := fullKey (BeyondDS.decNat (replayField p.1 0)) ell (replayField p.1 7) (replayField p.1 8)
    let w := BeyondDS.decNat (replayField p.1 4)
    let b := (replayField p.1 5).head?.getD false
    electedKey K (replayField p.2.1 2) plan.1 (requestCut p) = some (w,b) := by
  let ell := BeyondDS.decNat (replayField p.1 3)
  let plan := FixedTopology.compile ell (BeyondDS.decNat (replayField p.1 2)) C
  have hPlan : (requestPlan p).1.map FixedTopology.interpret = plan.1 :=
    congrArg Prod.fst (requestPlan_exact p C hC he hs)
  have hScope : FixedTopology.WellScoped (replayField p.2.1 2).length
      ((requestPlan p).1.map FixedTopology.interpret) := by
    rw [hPlan,hx]
    exact (FixedTopology.compile_wellScoped _ _ C hu).1
  have hNative := checkTarget_exact p hScope
  rw [h] at hNative
  have hElection := of_decide_eq_true hNative.symm
  rw [hPlan] at hElection
  exact hElection

theorem electedKey_has_inactive_port {n : ℕ} (K : ℕ → WireKeys n) (x : Str)
    (gs : List FixedTopology.Gate) (cut wire : ℕ) (side : Bool)
    (h : electedKey K x gs cut = some (wire,side)) :
    ∃ i : Fin gs.length, ∃ r : Row, ∃ p : Bool,
      cellNumber i.val r = cut ∧ portKeyAt K gs i r p = (wire,side) ∧ r ≠ activeRowAt K x gs i := by
  unfold electedKey at h
  split at h
  · rename_i hi
    let i : Fin gs.length := ⟨cut/4,hi⟩
    let r := rowOfNumber cut
    let p := hiddenPortAt K x gs i r
    change (if r ≠ activeRowAt K x gs i then some (portKeyAt K gs i r p) else none) =
      some (wire,side) at h
    split at h
    · rename_i hr
      exact ⟨i,r,p,cellNumber_roundtrip cut,Option.some.inj h,hr⟩
    · contradiction
  · contradiction

end PPSLattice.GarbRows

end FILE_GarbIdealNativeHit

section FILE_GarbIdealNativeChallenge

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PPSLattice.GarbRows

open UniformPRF

private theorem renderIdeal_fixed_plan {n g : ℕ} (F : PRFFunction n) (nonce : Label n)
    (K : ℕ → WireKeys n) (x : Str) (P Q : List FixedTopology.Gate × List ℕ)
    (w : ℕ) (b : Bool) (O : Str → Label (n+1)) (cut : ℕ) (R : Fin g × Row → Label (n+1))
    (hP : P.1.length ≤ g) (hQ : Q.1.length ≤ g) (he : P = Q) :
    oracleChallengeWord F (List.ofFn nonce) K x P.1 P.2 w b O cut
        (fun i r => R (Fin.castLE hP i,r)) =
      oracleChallengeWord F (List.ofFn nonce) K x Q.1 Q.2 w b O cut
        (fun i r => R (Fin.castLE hQ i,r)) := by
  subst Q
  rfl

/-- The accepted native call chooses one fixed marked challenge when all
prior nonce blocks and all non-oracle choices are fixed. -/
theorem idealNativeChallenge_factor {n k g : ℕ} (F : PRFFamily) (fixed : List Str)
    (nonces : Fin k → Label n) (hNonce : Function.Injective nonces) (a : Fin k)
    (frame coins body : Str) (resume : Str → Bool)
    (T₀ : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    (R₀ : Fin g × Row → Label (n+1))
    (hAccept : checkTarget (idealReplayContext fixed nonces false T₀ R₀,frame,coins,body) = true)
    (hLen : 12 < fixed.length) (hSec : BeyondDS.decNat (fixed.getD 0 []) = n)
    (hPool : fixed.getD 6 [] = BeyondDS.tup (List.ofFn (fun i => List.ofFn (nonces i))))
    (hCursor : BeyondDS.decNat (replayField frame 1) = a.val)
    (C : RestrictedDec.Circuit) (hC : RestrictedDec.decCircuit body = some C)
    (hE : BeyondDS.decNat (fixed.getD 3 []) ≤ (fixed.getD 13 []).length)
    (hS : BeyondDS.decNat (fixed.getD 2 []) ≤ (fixed.getD 13 []).length)
    (hx : (replayField frame 2).length = BeyondDS.decNat (fixed.getD 3 []))
    (hu : 0 < (replayField frame 2).length)
    (hGate : (FixedTopology.compile (BeyondDS.decNat (fixed.getD 3 []))
      (BeyondDS.decNat (fixed.getD 2 [])) C).1.length ≤ g)
    (hClock : g ≤ (fixed.getD 13 []).length) :
    ∃ c : IdealIndexedChallenge n g Bool, c.resume = resume ∧
      ∀ fresh T R, renderRequest (prfWord F)
        (idealReplayContext fixed nonces fresh T R,frame,coins,body) true =
          c.word (F n) (nonces a) fresh (T a) R := by
  let ell := BeyondDS.decNat (fixed.getD 3 [])
  let plan := FixedTopology.compile ell (BeyondDS.decNat (fixed.getD 2 [])) C
  let K := fullKey n ell (fixed.getD 7 []) (fixed.getD 8 [])
  let x := replayField frame 2
  let cut := decBin (fixed.getD 10 [])
  let w := BeyondDS.decNat (fixed.getD 4 [])
  let b := (fixed.getD 5 []).head?.getD false
  let call (fresh : Bool) (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
      (R : Fin g × Row → Label (n+1)) : ReplyRequest :=
    (idealReplayContext fixed nonces fresh T R,frame,coins,body)
  have hField (fresh T R) (j : ℕ) (h9 : j ≠ 9) (h11 : j ≠ 11) (h12 : j ≠ 12) :
      replayField (call fresh T R).1 j = fixed.getD j [] :=
    idealReplayContext_field fixed nonces fresh T R j h9 h11 h12
  have hpE (fresh T R) : BeyondDS.decNat (replayField (call fresh T R).1 3) ≤
      (replayField (call fresh T R).1 13).length := by
    simpa (disch := decide) only [hField] using hE
  have hpS (fresh T R) : BeyondDS.decNat (replayField (call fresh T R).1 2) ≤
      (replayField (call fresh T R).1 13).length := by
    simpa (disch := decide) only [hField] using hS
  have hpX (fresh T R) : x.length = BeyondDS.decNat (replayField (call fresh T R).1 3) := by
    simpa (disch := decide) only [x,hField] using hx
  have hpU (fresh T R) : 0 < BeyondDS.decNat (replayField (call fresh T R).1 3) :=
    hpX fresh T R ▸ hu
  have hElection := checkTarget_elected_compiled (call false T₀ R₀) C hC
    (hpE false T₀ R₀) (hpS false T₀ R₀) (hpX false T₀ R₀) (hpU false T₀ R₀) hAccept
  dsimp only at hElection
  rw [hField false T₀ R₀ 0 (by decide) (by decide) (by decide),hSec] at hElection
  have hElected : electedKey K x plan.1 cut = some (w,b) := by
    simpa (disch := decide) only [K,x,plan,ell,w,b,cut,requestCut,hField] using hElection
  obtain ⟨i,r,p,hCut,hPort,hInactive⟩ := electedKey_has_inactive_port K x plan.1 cut w b hElected
  let c : IdealIndexedChallenge n g Bool :=
    ⟨K,x,plan.1,plan.2,hGate,w,b,i,r,p,hPort,hInactive,resume⟩
  refine ⟨c,rfl,?_⟩
  intro fresh T R
  let q := call fresh T R
  have hqGate : (FixedTopology.compile (BeyondDS.decNat (replayField q.1 3))
      (BeyondDS.decNat (replayField q.1 2)) C).1.length ≤ g := by
    simpa (disch := decide) only [q,hField] using hGate
  have hPlan := requestPlan_exact q C hC (hpE fresh T R) (hpS fresh T R)
  have hl := congrArg (fun z : List FixedTopology.Gate × List ℕ => z.1.length) hPlan
  dsimp only at hl
  rw [List.length_map] at hl
  have hc : (requestPlan q).1.length ≤ (replayField q.1 13).length := by
    rw [hl]
    exact hqGate.trans (by simpa (disch := decide) only [q,hField] using hClock)
  have hn : BeyondDS.decNat (replayField q.1 0) = n := by
    simpa (disch := decide) only [q,hField] using hSec
  have hnce := idealReplayContext_nonce fixed nonces fresh T R frame coins body a hPool hCursor
  have hm := idealReplayContext_memo fixed nonces fresh T R hLen
  have hr := idealReplayContext_rows fixed nonces fresh T R hLen
  have hSwitch := idealReplayContext_switch fixed nonces fresh T R hLen
  have hExact := renderRequest_ideal_tables F q x C hC (hpE fresh T R) (hpS fresh T R)
    hc (hpX fresh T R) hu rfl hn nonces hNonce a hnce T R hm hr hqGate
  dsimp only at hExact
  change (replayField q.1 11).head?.getD false = fresh at hSwitch
  rw [hSwitch] at hExact
  let P := FixedTopology.compile (BeyondDS.decNat (replayField q.1 3))
    (BeyondDS.decNat (replayField q.1 2)) C
  have hPQ : P = plan := by
    unfold P q plan ell
    rw [hField fresh T R 3 (by decide) (by decide) (by decide),
      hField fresh T R 2 (by decide) (by decide) (by decide)]
  have hK : fullKey n (BeyondDS.decNat (replayField q.1 3)) (replayField q.1 7) (replayField q.1 8) = K := by
    simp (disch := decide) only [q,K,ell,hField]
  rw [hK] at hExact
  have hCut' : requestCut q = cut := by
    simp (disch := decide) only [q,requestCut,cut,hField]
  have hW : BeyondDS.decNat (replayField q.1 4) = w := by
    simp (disch := decide) only [q,w,hField]
  have hB : (replayField q.1 5).head?.getD false = b := by
    simp (disch := decide) only [q,b,hField]
  rw [hCut',hW,hB] at hExact
  dsimp only [IdealIndexedChallenge.word,c]
  rw [hCut]
  exact hExact.trans (renderIdeal_fixed_plan (F n) (nonces a) K x P plan w b
    (oracleFromBlock (nonceLocalAddress (nonces a)) (T a)) (cut+fresh.toNat) R hqGate hGate hPQ)

end PPSLattice.GarbRows

end FILE_GarbIdealNativeChallenge

section FILE_GarbReplayUnique

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

namespace ReactiveTape

theorem replayPrefix_add (f : Step) (fuel : Str) (s : State) (a b : ℕ) :
    replayPrefix f fuel s (a+b) =
      replayPrefix f (fuel.drop a) (replayPrefix f fuel s a) b := by
  unfold replayPrefix
  rw [List.take_add,List.foldl_append]

end ReactiveTape

namespace GarbRows

open ReactiveTape UniformPRF

theorem acceptedReplayChallenge_spec (machine : Str → Str) (s : State)
    (body : Str) (resume : Bool × Str → Frame)
    (h : acceptedReplayChallenge machine s = some (body,resume)) :
    s.2.1.1 = false ∧
    classifyLocalReplay machine s.1.1 s.2.1.2.2 (currentCoins s) = .challenge body resume ∧
    checkTarget (s.1.1,s.2.1.2.2,currentCoins s,body) = true := by
  unfold acceptedReplayChallenge at h
  split at h
  · contradiction
  · rename_i hDone
    split at h
    all_goals try contradiction
    rename_i b k hAction
    split at h
    · rename_i hTarget
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨Bool.eq_false_iff.mpr hDone,hAction,hTarget⟩
    · contradiction

theorem replayStep_accepted_phase2 (machine M : Str → Str) (s : State) (tick : Bool)
    (body : Str) (resume : Bool × Str → Frame)
    (h : acceptedReplayChallenge machine s = some (body,resume))
    (hFit : ReplayFrameFits (localReplayStep machine (actualReplies M)) s) :
    (step (localReplayStep machine (actualReplies M)) (s,tick)).2.1.1 = false ∧
    nativePhase (step (localReplayStep machine (actualReplies M)) (s,tick)) = 2 := by
  obtain ⟨hDone,hClass,_⟩ := acceptedReplayChallenge_spec machine s body resume h
  let word := renderRequest M (s.1.1,s.2.1.2.2,currentCoins s,body) true
  obtain ⟨hContinues,hPhase,_⟩ :=
    (classifyLocalReplay_challenge_spec machine s.1.1 s.2.1.2.2 (currentCoins s)
      body resume hClass).2.2.2.2 word
  have hOut : localReplayStep machine (actualReplies M) (s.1.1,s.2.1.2.2,currentCoins s) =
      resume (true,word) := by
    rw [← interpret_classifyLocalReplay,hClass]
    simp only [LocalReplayAction.interpret,actualReplies,
      (acceptedReplayChallenge_spec machine s body resume h).2.2,if_true,word]
  have hf := hFit hDone (hOut ▸ hContinues)
  have hf' : (resume (true,word)).2.2.length ≤ s.1.2.1.length := hOut ▸ hf
  rw [step_at_acceptedReplayChallenge _ _ _ _ _ _ h]
  exact ⟨hContinues,by
    change BeyondDS.decNat (replayField ((resume (true,word)).2.2.take s.1.2.1.length) 0) = 2
    rw [List.take_of_length_le hf']
    exact hPhase⟩

/-- With the supported frame cap, an accepted challenge can occur at most once.
Later active states have phase two, and terminal states cannot issue requests. -/
theorem acceptedReplayChallenge_after_none (machine M : Str → Str) (fuel : Str)
    (s : State) (a b : ℕ) (hab : a < b) (hb : b ≤ fuel.length)
    (body : Str) (resume : Bool × Str → Frame)
    (hFit : ∀ i < b, ReplayFrameFits (localReplayStep machine (actualReplies M))
      (replayPrefix (localReplayStep machine (actualReplies M)) fuel s i))
    (ha : acceptedReplayChallenge machine (replayPrefix (localReplayStep machine (actualReplies M)) fuel s a) =
      some (body,resume)) :
    acceptedReplayChallenge machine (replayPrefix (localReplayStep machine (actualReplies M)) fuel s b) =
      none := by
  let f := localReplayStep machine (actualReplies M)
  have haFuel : a < fuel.length := hab.trans_le hb
  let next := replayPrefix f fuel s (a+1)
  have hPhase : nativePhase next = 2 := by
    unfold next
    rw [replayPrefix_succ _ _ _ _ haFuel]
    exact (replayStep_accepted_phase2 machine M _ fuel[a] body resume ha (hFit a hab)).2
  let span := b-(a+1)
  have hSpan : (a+1)+span = b := by dsimp only [span]; omega
  have hLength : span ≤ (fuel.drop (a+1)).length := by simp [span]; omega
  have hState : replayPrefix f fuel s b = replayPrefix f (fuel.drop (a+1)) next span := by
    rw [← replayPrefix_add, hSpan]
  have hAfterFit (i : ℕ) (hi : i < span) :
      ReplayFrameFits f (replayPrefix f (fuel.drop (a+1)) next i) := by
    rw [← replayPrefix_add]
    exact hFit ((a+1)+i) (by dsimp only [span] at hi; omega)
  by_cases hd : (replayPrefix f (fuel.drop (a+1)) next span).2.1.1 = true
  · rw [hState]
    simp only [acceptedReplayChallenge,hd,if_true]
  · have hActive : (replayPrefix f (fuel.drop (a+1)) next span).2.1.1 = false :=
      Bool.eq_false_iff.mpr hd
    have hp := (replayPrefix_active_cursor machine (actualReplies M) (fuel.drop (a+1))
      next span hLength hAfterFit hActive).2 hPhase
    rw [hState]
    exact acceptedReplayChallenge_none_of_phase2 machine _ hp

/-- Replay output after the marked activation is insensitive to the retired
nonce's memo block and replacement tape as long as every remaining query
uses a nonce on which the two logs agree. -/
theorem run_unmarked_congr (machine M : Str → Str) (fuel : Str) (s : State) (ctx : Str)
    (h : ReplayContextAgreement s.1.1 ctx)
    (hBefore : ∀ a < fuel.length,
      let t := replayPrefix (localReplayStep machine (actualReplies M)) fuel s a
      acceptedReplayChallenge machine t = none ∧
      NonceMemoAgreement (requestNonce (t.1.1,t.2.1.2.2,currentCoins t,[]))
        (decodeMemo (replayField t.1.1 12)) (decodeMemo (replayField ctx 12))) :
    let f := localReplayStep machine (actualReplies M)
    run f (fuel,withReplayContext s ctx) = run f (fuel,s) := by
  dsimp only
  let f := localReplayStep machine (actualReplies M)
  have hP := replayPrefix_unmarked_congr machine M fuel s ctx fuel.length le_rfl h hBefore
  rw [run_replayPrefix f fuel (withReplayContext s ctx) fuel.length,
    run_replayPrefix f fuel s fuel.length,hP,List.drop_length]
  rfl

end GarbRows
end PPSLattice

end FILE_GarbReplayUnique

section FILE_GarbReplayIndexedLocality

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open ReactiveTape

/-- An active native frame names exactly the indexed nonce at its unary cursor. -/
theorem requestNonce_of_cursor {n k : ℕ} (nonces : Fin k → Label n) (a : Fin k) (s : State)
    (hPool : replayField s.1.1 6 = BeyondDS.tup (List.ofFn (fun j => List.ofFn (nonces j))))
    (hCursor : nativeCursor s = a.val) (body : Str) :
    requestNonce (s.1.1,s.2.1.2.2,currentCoins s,body) = List.ofFn (nonces a) := by
  unfold requestNonce
  change (BeyondDS.untup (replayField s.1.1 6)).getD (nativeCursor s) [] = _
  rw [hPool,BeyondDS.untup_tup_checked,hCursor]
  have ha : a.val < (List.ofFn (fun j => List.ofFn (nonces j))).length := by simp
  rw [List.getD_eq_getElem _ _ ha,List.getElem_ofFn]

/-- Every other active prefix uses an unchanged memo block, even when the
currently tested gate word is malformed. -/
theorem prefix_replacedBlock_nonceAgreement {n k g : ℕ} (nonces : Fin k → Label n)
    (hNonce : Function.Injective nonces) (a : Fin k)
    (other : {i : Fin k // i ≠ a} → OracleBlock (Fin g × Row × Bool) (n+1))
    (B₀ B₁ : OracleBlock (Fin g × Row × Bool) (n+1))
    (machine : Str → Str) (R : ReplayReplies) (fuel : Str) (s : State)
    (i : ℕ) (hi : i ≤ fuel.length)
    (hFit : ∀ j < i, ReplayFrameFits (localReplayStep machine R)
      (replayPrefix (localReplayStep machine R) fuel s j))
    (hPool : replayField s.1.1 6 = BeyondDS.tup (List.ofFn (fun j => List.ofFn (nonces j))))
    (hSlot : nativeCursor s + i < k) (hOther : nativeCursor s + i ≠ a.val)
    (hActive : (replayPrefix (localReplayStep machine R) fuel s i).2.1.1 = false)
    (body : Str) :
    let t := replayPrefix (localReplayStep machine R) fuel s i
    NonceMemoAgreement (requestNonce (t.1.1,t.2.1.2.2,currentCoins t,body))
      (batchLog nonces (restoreReplayBlock a other B₀))
      (batchLog nonces (restoreReplayBlock a other B₁)) := by
  let t := replayPrefix (localReplayStep machine R) fuel s i
  let b : Fin k := ⟨nativeCursor s+i,hSlot⟩
  have hCtx : t.1.1 = s.1.1 := congrArg Prod.fst (replayPrefix_context _ _ _ _)
  have hCursor : nativeCursor t = b.val :=
    (replayPrefix_active_cursor machine R fuel s i hi hFit hActive).1
  have hAddress := requestNonce_of_cursor nonces b t (hCtx.symm ▸ hPool) hCursor body
  change NonceMemoAgreement (requestNonce (t.1.1,t.2.1.2.2,currentCoins t,body)) _ _
  rw [hAddress]
  exact batchLog_restore_nonceAgreement nonces hNonce a b (fun he => hOther (congrArg Fin.val he))
    other B₀ B₁

end PPSLattice.GarbRows

end FILE_GarbReplayIndexedLocality

section FILE_GarbReplayFirstMarker

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.ReactiveTape

/-- Only the actual unmarked prefix needs transition agreement. Either the runs
share an earlier mark, or they reach the requested activation in the same frame. -/
theorem firstAcceptedOrPrefix_agree {κ : Type}
    (mark mark' : State → Option κ) (f f' : Step) (fuel : Str) (s : State) (ctx : Str)
    (a : ℕ) (ha : a ≤ fuel.length)
    (hMark : ∀ b ≤ a, let t := replayPrefix f fuel s b
      mark' (withReplayContext t ctx) = mark t)
    (hStep : ∀ b : ℕ, ∀ hb : b < a, let t := replayPrefix f fuel s b
      mark t = none →
        step f' (withReplayContext t ctx,fuel[b]'(hb.trans_le ha)) =
        withReplayContext (step f (t,fuel[b]'(hb.trans_le ha))) ctx) :
    let left := replayPrefix f fuel s
    let right := replayPrefix f' fuel (withReplayContext s ctx)
    (∃ b < a, ∃ tag : κ, mark (left b) = some tag ∧ mark' (right b) = some tag) ∨
    (right a = withReplayContext (left a) ctx ∧
      ∀ b < a, mark (left b) = none ∧ mark' (right b) = none) := by
  dsimp only
  classical
  let left := replayPrefix f fuel s
  let right := replayPrefix f' fuel (withReplayContext s ctx)
  have transport (b : ℕ) (hb : b ≤ a) (hNone : ∀ j < b, mark (left j) = none) :
      right b = withReplayContext (left b) ctx :=
    replayPrefix_congr_reachable f f' ctx fuel s b (hb.trans ha)
      (fun j hj => hStep j (hj.trans_le hb) (hNone j hj))
  let early (b : ℕ) := b < a ∧ (mark (left b)).isSome = true
  by_cases hw : ∃ b, early b
  · let b := Nat.find hw
    have hb : early b := Nat.find_spec hw
    change b < a ∧ (mark (left b)).isSome = true at hb
    have hbNone (j : ℕ) (hj : j < b) : mark (left j) = none := by
      cases he : mark (left j) with
      | none => rfl
      | some tag =>
          exact False.elim (Nat.find_min hw hj ⟨hj.trans hb.1,by rw [he]; rfl⟩)
    have hRight := transport b hb.1.le hbNone
    cases he : mark (left b) with
    | none =>
      have hn := hb.2
      rw [he] at hn
      contradiction
    | some tag =>
      refine Or.inl ⟨b,hb.1,tag,he,?_⟩
      change mark' (right b) = _
      rw [hRight]
      exact (hMark b hb.1.le).trans he
  · have hNone (b : ℕ) (hb : b < a) : mark (left b) = none := by
      cases he : mark (left b) with
      | none => rfl
      | some tag => exact False.elim (hw ⟨b,hb,by rw [he]; rfl⟩)
    refine Or.inr ⟨transport a le_rfl hNone,?_⟩
    intro b hb
    refine ⟨hNone b hb,?_⟩
    change mark' (right b) = _
    rw [transport b hb.le (fun j hj => hNone j (hj.trans hb))]
    exact (hMark b hb.le).trans (hNone b hb)

end PPSLattice.ReactiveTape

namespace PPSLattice.GarbRows

open ReactiveTape UniformPRF

theorem firstAcceptedReplayOrPrefix_agree (machine M : Str → Str) (fuel : Str) (s : State)
    (ctx : Str) (a : ℕ) (ha : a ≤ fuel.length) (h : ReplayContextAgreement s.1.1 ctx)
    (hMemo : ∀ b < a,
      let t := replayPrefix (localReplayStep machine (actualReplies M)) fuel s b
      t.2.1.1 = false → acceptedReplayChallenge machine t = none →
      NonceMemoAgreement (requestNonce (t.1.1,t.2.1.2.2,currentCoins t,[]))
        (decodeMemo (replayField t.1.1 12)) (decodeMemo (replayField ctx 12))) :
    let f := localReplayStep machine (actualReplies M)
    let left := replayPrefix f fuel s
    let right := replayPrefix f fuel (withReplayContext s ctx)
    (∃ b < a, ∃ tag, acceptedReplayChallenge machine (left b) = some tag ∧
      acceptedReplayChallenge machine (right b) = some tag) ∨
    (right a = withReplayContext (left a) ctx ∧
      ∀ b < a, acceptedReplayChallenge machine (left b) = none ∧
        acceptedReplayChallenge machine (right b) = none) := by
  let f := localReplayStep machine (actualReplies M)
  let mark := acceptedReplayChallenge machine
  refine firstAcceptedOrPrefix_agree mark mark f f fuel s ctx a ha ?_ ?_
  · intro b _
    let t := replayPrefix f fuel s b
    have hCtx : t.1.1 = s.1.1 := congrArg Prod.fst (replayPrefix_context _ _ _ _)
    exact acceptedReplayChallenge_congr machine t ctx (hCtx.symm ▸ h)
  · intro b hb t hn
    have hCtx : t.1.1 = s.1.1 := congrArg Prod.fst (replayPrefix_context _ _ _ _)
    cases hTerminal : t.2.1.1
    · exact replayStep_unmarked_context machine M t ctx _ (hCtx.symm ▸ h)
        (hMemo b hb hTerminal hn) hn
    · simp only [step,withReplayContext,hTerminal,if_true]

end PPSLattice.GarbRows

end FILE_GarbReplayFirstMarker

section FILE_GarbReplayBudgetTransport

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open ReactiveTape UniformPRF

theorem classifyLocalReplay_exhausted (machine : Str → Str) (ctx frame coins : Str)
    (h : BeyondDS.decNat (replayField ctx 1) ≤ BeyondDS.decNat (replayField frame 1)) :
    ∃ result, classifyLocalReplay machine ctx frame coins = .noReply result := by
  unfold classifyLocalReplay classifyReplayFields
  dsimp only
  rw [if_pos h]
  exact ⟨_,rfl⟩

theorem replayStep_exhausted_context (machine M : Str → Str) (s : State) (ctx : Str) (tick : Bool)
    (h : ReplayContextAgreement s.1.1 ctx)
    (hBudget : BeyondDS.decNat (replayField s.1.1 1) ≤ nativeCursor s) :
    step (localReplayStep machine (actualReplies M)) (withReplayContext s ctx,tick) =
      withReplayContext (step (localReplayStep machine (actualReplies M)) (s,tick)) ctx := by
  by_cases hDone : s.2.1.1 = true
  · simp only [step,withReplayContext,hDone,if_true]
  · obtain ⟨result,hClass⟩ :=
      classifyLocalReplay_exhausted machine s.1.1 s.2.1.2.2 (currentCoins s) hBudget
    have hClass' := (h.classification machine s.2.1.2.2 (currentCoins s)).symm.trans hClass
    have hRun : localReplayStep machine (actualReplies M) (s.1.1,s.2.1.2.2,currentCoins s) = result := by
      rw [← interpret_classifyLocalReplay,hClass]
      rfl
    have hRun' : localReplayStep machine (actualReplies M) (ctx,s.2.1.2.2,currentCoins s) = result := by
      rw [← interpret_classifyLocalReplay,hClass']
      rfl
    simp only [step,withReplayContext,hDone]
    change advanceWith (withReplayContext s ctx)
        (localReplayStep machine (actualReplies M) (ctx,s.2.1.2.2,currentCoins s)) =
      withReplayContext (advanceWith s
        (localReplayStep machine (actualReplies M) (s.1.1,s.2.1.2.2,currentCoins s))) ctx
    rw [hRun,hRun']
    rfl

/-- The final Boolean has no context component. Changing context along the
actual path preserves the result if all of its transitions transport. -/
theorem run_reachable_congr (f : Step) (fuel : Str) (s : State) (ctx : Str)
    (hStep : ∀ b : ℕ, ∀ hb : b < fuel.length,
      let t := replayPrefix f fuel s b
      step f (withReplayContext t ctx,fuel[b]) = withReplayContext (step f (t,fuel[b])) ctx) :
    run f (fuel,withReplayContext s ctx) = run f (fuel,s) := by
  have hP := replayPrefix_congr_reachable f f ctx fuel s fuel.length le_rfl hStep
  rw [run_replayPrefix f fuel (withReplayContext s ctx) fuel.length,
    run_replayPrefix f fuel s fuel.length,hP,List.drop_length]
  rfl

end PPSLattice.GarbRows

end FILE_GarbReplayBudgetTransport

section FILE_GarbNativeIndexedFactor

set_option autoImplicit false
set_option maxHeartbeats 2600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open ReactiveTape UniformPRF

def idealReplayBlockContext {n k g : ℕ} (fixed : List Str) (nonces : Fin k → Label n)
    (a : Fin k) (other : {i : Fin k // i ≠ a} → OracleBlock (Fin g × Row × Bool) (n+1))
    (fresh : Bool) (block : OracleBlock (Fin g × Row × Bool) (n+1))
    (rows : Fin g × Row → Label (n+1)) : Str :=
  idealReplayContext fixed nonces fresh (restoreReplayBlock a other block) rows

theorem nativeIdealIndexedFactor {n k g : ℕ} (machine M : Str → Str)
    (fuel : Str) (initial : State) (fixed : List Str) (nonces : Fin k → Label n)
    (hNonce : Function.Injective nonces) (a : Fin k) (haFuel : a.val < fuel.length)
    (other : {i : Fin k // i ≠ a} → OracleBlock (Fin g × Row × Bool) (n+1))
    (hFields : 12 < fixed.length) (hBudget : BeyondDS.decNat (fixed.getD 1 []) = k)
    (hPool : fixed.getD 6 [] = BeyondDS.tup (List.ofFn (fun j => List.ofFn (nonces j))))
    (hStart : nativeCursor initial = 0)
    (hFits : ∀ fresh B R, ∀ j < fuel.length,
      let ctx := idealReplayBlockContext fixed nonces a other fresh B R
      ReplayFrameFits (localReplayStep machine (actualReplies M))
        (replayPrefix (localReplayStep machine (actualReplies M)) fuel
          (withReplayContext initial ctx) j)) :
    let ctx := idealReplayBlockContext fixed nonces a other
    let f := localReplayStep machine (actualReplies M)
    let mark := acceptedReplayChallenge machine
    let start := fun fresh B R => withReplayContext initial (ctx fresh B R)
    let masked := fun fresh B R => maskMarkedAt mark f fuel (start fresh B R) a.val
    (∀ fresh B R, masked fresh B R = none) ∨
    (∃ frame : State, ∃ body : Str, ∃ resume : Bool × Str → Frame, ∃ finish : Str → Bool,
      ∀ fresh B R,
        replayPrefix f fuel (start fresh B R) a.val = withReplayContext frame (ctx fresh B R) ∧
        mark (withReplayContext frame (ctx fresh B R)) = some (body,resume) ∧
        masked fresh B R = some (finish (renderRequest M
          (ctx fresh B R,frame.2.1.2.2,currentCoins frame,body) true))) := by
  dsimp only
  let ctx := idealReplayBlockContext fixed nonces a other
  let f := localReplayStep machine (actualReplies M)
  let mark := acceptedReplayChallenge machine
  let start := fun fresh B R => withReplayContext initial (ctx fresh B R)
  let B₀ : OracleBlock (Fin g × Row × Bool) (n+1) := fun _ _ => false
  let R₀ : Fin g × Row → Label (n+1) := fun _ _ => false
  let reference := start false B₀ R₀
  let base := ctx false B₀ R₀
  let frame := replayPrefix f fuel reference a.val
  have hCtx f₁ B₁ R₁ f₂ B₂ R₂ :
      ReplayContextAgreement (ctx f₁ B₁ R₁) (ctx f₂ B₂ R₂) :=
    idealReplayContext_agree fixed nonces f₁ f₂ _ _ R₁ R₂
  have hPrefixCtx fresh B R i : (replayPrefix f fuel (start fresh B R) i).1.1 = ctx fresh B R :=
    congrArg Prod.fst (replayPrefix_context f fuel (start fresh B R) i)
  have hMemo f₁ B₁ R₁ f₂ B₂ R₂ (i : ℕ) (hi : i ≤ fuel.length)
      (hK : i < k) (hOther : i ≠ a.val)
      (hLive : (replayPrefix f fuel (start f₁ B₁ R₁) i).2.1.1 = false) :
      let t := replayPrefix f fuel (start f₁ B₁ R₁) i
      NonceMemoAgreement (requestNonce (t.1.1,t.2.1.2.2,currentCoins t,[]))
        (decodeMemo (replayField t.1.1 12)) (decodeMemo (replayField (ctx f₂ B₂ R₂) 12)) := by
    let t := replayPrefix f fuel (start f₁ B₁ R₁) i
    have ht := hPrefixCtx f₁ B₁ R₁ i
    have hStart' : nativeCursor (start f₁ B₁ R₁) = 0 := hStart
    have hPool' : replayField (start f₁ B₁ R₁).1.1 6 =
        BeyondDS.tup (List.ofFn (fun j => List.ofFn (nonces j))) :=
      (idealReplayContext_field fixed nonces f₁ _ R₁ 6 (by decide) (by decide) (by decide)).trans hPool
    have hA := prefix_replacedBlock_nonceAgreement nonces hNonce a other B₁ B₂ machine
      (actualReplies M) fuel (start f₁ B₁ R₁) i hi
      (fun b hb => hFits f₁ B₁ R₁ b (hb.trans_le hi)) hPool'
      (by rw [hStart',Nat.zero_add]; exact hK)
      (by rw [hStart',Nat.zero_add]; exact hOther) hLive []
    change NonceMemoAgreement (requestNonce (t.1.1,t.2.1.2.2,currentCoins t,[]))
      (decodeMemo (replayField t.1.1 12)) (decodeMemo (replayField (ctx f₂ B₂ R₂) 12))
    have hm₁ : decodeMemo (replayField t.1.1 12) = batchLog nonces (restoreReplayBlock a other B₁) := by
      rw [ht]; exact idealReplayContext_memo fixed nonces f₁ _ R₁ hFields
    have hm₂ : decodeMemo (replayField (ctx f₂ B₂ R₂) 12) =
        batchLog nonces (restoreReplayBlock a other B₂) :=
      idealReplayContext_memo fixed nonces f₂ _ R₂ hFields
    rw [hm₁,hm₂]
    exact hA
  have hCompare fresh B R :=
    firstAcceptedReplayOrPrefix_agree machine M fuel reference (ctx fresh B R) a.val haFuel.le
      (hCtx false B₀ R₀ fresh B R) (fun i hi hLive _ =>
        hMemo false B₀ R₀ fresh B R i (hi.trans haFuel).le (hi.trans a.isLt) hi.ne hLive)
  have hNoneAt fresh B R (i : ℕ) (hi : i < a.val) tag
      (hM : mark (replayPrefix f fuel (start fresh B R) i) = some tag) :
      mark (replayPrefix f fuel (start fresh B R) a.val) = none :=
    acceptedReplayChallenge_after_none machine M fuel (start fresh B R) i a.val hi haFuel.le
      tag.1 tag.2 (fun j hj => hFits fresh B R j (hj.trans haFuel)) hM
  have hMark fresh B R := acceptedReplayChallenge_congr machine frame (ctx fresh B R)
    ((hPrefixCtx false B₀ R₀ a.val).symm ▸ hCtx false B₀ R₀ fresh B R)
  cases hReference : mark frame with
  | none =>
    apply Or.inl
    intro fresh B R
    apply maskMarkedAt_none
    rcases hCompare fresh B R with ⟨i,hi,tag,_,hr⟩ | ⟨hp,_⟩
    · exact hNoneAt fresh B R i hi tag hr
    · change mark (replayPrefix f fuel (start fresh B R) a.val) = none
      have hp' : replayPrefix f fuel (start fresh B R) a.val = withReplayContext frame (ctx fresh B R) := hp
      rw [hp']
      exact (hMark fresh B R).trans hReference
  | some tag =>
    obtain ⟨body,resume⟩ := tag
    let finish (word : Str) := run f (fuel.drop (a.val+1),
      withReplayContext (advanceWith frame (resume (true,word))) base)
    refine Or.inr ⟨frame,body,resume,finish,?_⟩
    intro fresh B R
    have hp : replayPrefix f fuel (start fresh B R) a.val = withReplayContext frame (ctx fresh B R) := by
      rcases hCompare fresh B R with ⟨i,hi,tag,hl,_⟩ | ⟨hp,_⟩
      · have hn := hNoneAt false B₀ R₀ i hi tag hl
        rw [hReference] at hn
        contradiction
      · exact hp
    have hm : mark (withReplayContext frame (ctx fresh B R)) = some (body,resume) :=
      (hMark fresh B R).trans hReference
    refine ⟨hp,hm,?_⟩
    change maskMarkedAt mark f fuel (start fresh B R) a.val = _
    let word := renderRequest M (ctx fresh B R,frame.2.1.2.2,currentCoins frame,body) true
    let next := replayPrefix f fuel (start fresh B R) (a.val+1)
    have hNext : next = withReplayContext (advanceWith frame (resume (true,word))) (ctx fresh B R) := by
      unfold next
      rw [replayPrefix_succ _ _ _ _ haFuel,hp,step_at_acceptedReplayChallenge _ _ _ _ _ _ hm]
      rfl
    have hAt : mark (replayPrefix f fuel (start fresh B R) a.val) = some (body,resume) := hp.symm ▸ hm
    have hSplice := maskAcceptedAt_splice machine M fuel (start fresh B R) a.val haFuel body resume hAt
    have hWord : advanceWith (replayPrefix f fuel (start fresh B R) a.val)
        (resume (true,renderRequest M
          ((replayPrefix f fuel (start fresh B R) a.val).1.1,
            (replayPrefix f fuel (start fresh B R) a.val).2.1.2.2,
            currentCoins (replayPrefix f fuel (start fresh B R) a.val),body) true)) = next := by
      rw [hp,hNext]
      rfl
    dsimp only at hSplice
    rw [hWord] at hSplice
    rw [hSplice]
    apply congrArg some
    change run f (fuel.drop (a.val+1),next) = finish word
    have hSuffix : run f (fuel.drop (a.val+1),withReplayContext next base) =
        run f (fuel.drop (a.val+1),next) := by
      apply run_reachable_congr
      intro j hj t
      let i := (a.val+1)+j
      have ht : t = replayPrefix f fuel (start fresh B R) i :=
        (replayPrefix_add f fuel (start fresh B R) (a.val+1) j).symm
      have hI : i < fuel.length := by simp only [List.length_drop] at hj; dsimp only [i]; omega
      have hCtx' : t.1.1 = ctx fresh B R := by rw [ht]; exact hPrefixCtx fresh B R i
      have hCtxT : ReplayContextAgreement t.1.1 base := hCtx'.symm ▸ hCtx fresh B R false B₀ R₀
      cases hLive : t.2.1.1
      · by_cases hK : i < k
        · have hNoMark : mark t = none := by
            rw [ht]
            apply acceptedReplayChallenge_after_none machine M fuel (start fresh B R) a.val i
              (by dsimp only [i]; omega) hI.le body resume _ hAt
            exact fun b hb => hFits fresh B R b (hb.trans hI)
          have hMemo' := hMemo fresh B R false B₀ R₀ i hI.le hK
            (by dsimp only [i]; omega) (ht ▸ hLive)
          exact replayStep_unmarked_context machine M t base _ hCtxT (ht.symm ▸ hMemo') hNoMark
        · have hCursor : nativeCursor t = i := by
            rw [ht,(replayPrefix_active_cursor machine (actualReplies M) fuel (start fresh B R)
              i hI.le (fun b hb => hFits fresh B R b (hb.trans hI)) (ht ▸ hLive)).1]
            change nativeCursor initial+i = i
            rw [hStart,Nat.zero_add]
          apply replayStep_exhausted_context machine M t base _ hCtxT
          rw [hCtx',hCursor]
          change BeyondDS.decNat (replayField (idealReplayContext fixed nonces fresh
            (restoreReplayBlock a other B) R) 1) ≤ i
          rw [idealReplayContext_field _ _ _ _ _ _ (by decide) (by decide) (by decide),hBudget]
          exact Nat.le_of_not_gt hK
      · simp only [step,withReplayContext,hLive,if_true]
    rw [← hSuffix,hNext]
    rfl

end PPSLattice.GarbRows

end FILE_GarbNativeIndexedFactor

section FILE_GarbNativeMarkerFallback

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open ReactiveTape UniformPRF

/-- Changing freshness or the replacement rows while keeping the same oracle
log leaves the first accepted marker unchanged. If every activation misses,
the two deterministic fallback runs have the same output. -/
theorem idealReplay_sameMemo_mark_or_fallback {n k g : ℕ} (machine M : Str → Str)
    (fuel : Str) (initial : State) (fixed : List Str) (nonces : Fin k → Label n)
    (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1)) (hFields : 12 < fixed.length)
    (fresh₀ fresh₁ : Bool) (R₀ R₁ : Fin g × Row → Label (n+1)) :
    let f := localReplayStep machine (actualReplies M)
    let mark := acceptedReplayChallenge machine
    let ctx₀ := idealReplayContext fixed nonces fresh₀ T R₀
    let ctx₁ := idealReplayContext fixed nonces fresh₁ T R₁
    let s₀ := withReplayContext initial ctx₀
    let s₁ := withReplayContext initial ctx₁
    let left := replayPrefix f fuel s₀
    let right := replayPrefix f fuel s₁
    (∃ i < fuel.length, ∃ tag, mark (left i) = some tag ∧ mark (right i) = some tag) ∨
    ((∀ i < fuel.length, mark (left i) = none ∧ mark (right i) = none) ∧
      run f (fuel,s₀) = run f (fuel,s₁)) := by
  dsimp only
  let f := localReplayStep machine (actualReplies M)
  let mark := acceptedReplayChallenge machine
  let ctx₀ := idealReplayContext fixed nonces fresh₀ T R₀
  let ctx₁ := idealReplayContext fixed nonces fresh₁ T R₁
  let s₀ := withReplayContext initial ctx₀
  let s₁ := withReplayContext initial ctx₁
  have hCtx : ReplayContextAgreement s₀.1.1 ctx₁ :=
    idealReplayContext_agree fixed nonces fresh₀ fresh₁ T T R₀ R₁
  have hM (i : ℕ) :
      let t := replayPrefix f fuel s₀ i
      NonceMemoAgreement (requestNonce (t.1.1,t.2.1.2.2,currentCoins t,[]))
        (decodeMemo (replayField t.1.1 12)) (decodeMemo (replayField ctx₁ 12)) := by
    let t := replayPrefix f fuel s₀ i
    have ht : t.1.1 = ctx₀ := congrArg Prod.fst (replayPrefix_context f fuel s₀ i)
    change NonceMemoAgreement (requestNonce (t.1.1,t.2.1.2.2,currentCoins t,[]))
      (decodeMemo (replayField t.1.1 12)) (decodeMemo (replayField ctx₁ 12))
    rw [ht]
    have h₀ : decodeMemo (replayField ctx₀ 12) = batchLog nonces T :=
      idealReplayContext_memo fixed nonces fresh₀ T R₀ hFields
    have h₁ : decodeMemo (replayField ctx₁ 12) = batchLog nonces T :=
      idealReplayContext_memo fixed nonces fresh₁ T R₁ hFields
    rw [h₀,h₁]
    intro _ _ _
    rfl
  rcases firstAcceptedReplayOrPrefix_agree machine M fuel s₀ ctx₁ fuel.length le_rfl hCtx
    (fun i _ _ _ => hM i) with h | ⟨_,hn⟩
  · exact Or.inl h
  · refine Or.inr ⟨hn,?_⟩
    exact (run_unmarked_congr machine M fuel s₀ ctx₁ hCtx
      (fun i hi => ⟨(hn i hi).1,hM i⟩)).symm

end PPSLattice.GarbRows

end FILE_GarbNativeMarkerFallback

section FILE_GarbIdealNativeLaw

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace PPSLattice.GarbRows

open UniformPRF ReactiveTape

private noncomputable def selectedActivation (k : ℕ) (mark : ℕ → Option (Str × (Bool × Str → Frame))) :
    Option (Fin k) := by
  classical
  exact if h : ∃ a : Fin k, ∃ tag, mark a.val = some tag then some (Classical.choose h) else none

private theorem selectedActivation_eq_some (k : ℕ) (mark : ℕ → Option (Str × (Bool × Str → Frame)))
    (hUnique : ∀ a b : Fin k, (∃ t, mark a.val = some t) → (∃ t, mark b.val = some t) → a=b)
    (a : Fin k) :
    selectedActivation k mark = some a ↔ ∃ tag, mark a.val = some tag := by
  classical
  unfold selectedActivation
  split
  · rename_i h
    have hSel := Classical.choose_spec h
    constructor
    · intro e
      rw [← Option.some.inj e]
      exact hSel
    · intro ha
      exact congrArg some (hUnique _ _ hSel ha)
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun ha => h ⟨a,ha⟩

/-- Exact equality of both native replays with independently uniform typed
pad blocks and padded row words. The fixed public frame bounds are the ones
verified for prepareReplay. -/
theorem nativeIdealReplay_typed_eq {n k : ℕ} (F : PRFFamily) (machine : Str → Str)
    (fuel : Str) (initial : State) (fixed : List Str) (nonces : Fin k → Label n)
    (hNonce : Function.Injective nonces) (hLen : 12 < fixed.length)
    (hPool : fixed.getD 6 [] = BeyondDS.tup (List.ofFn (fun i => List.ofFn (nonces i))))
    (hSec : BeyondDS.decNat (fixed.getD 0 []) = n)
    (hBudget : BeyondDS.decNat (fixed.getD 1 []) = k)
    (hSize : BeyondDS.decNat (fixed.getD 2 []) ≤ k)
    (hWidth : BeyondDS.decNat (fixed.getD 3 []) ≤ k)
    (hWidthPos : 0 < BeyondDS.decNat (fixed.getD 3 []))
    (hClockK : k ≤ (fixed.getD 13 []).length)
    (hClockG : cellCap k/4 ≤ (fixed.getD 13 []).length)
    (hCursor : nativeCursor initial = 0) (hPhase : nativePhase initial = 0)
    (hFuel : k ≤ fuel.length)
    (hFits : let g := cellCap k/4
      ∀ fresh (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
      (R : Fin g × Row → Label (n+1)) i, i < fuel.length →
      let ctx := idealReplayContext fixed nonces fresh T R
      ReplayFrameFits (localReplayStep machine (actualReplies (prfWord F)))
        (replayPrefix (localReplayStep machine (actualReplies (prfWord F)))
          fuel (withReplayContext initial ctx) i)) :
    let g := cellCap k/4
    let pads := PMF.uniformOfFintype (Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    let rows := PMF.uniformOfFintype (Fin g × Row → Label (n+1))
    let start := fun fresh T R => withReplayContext initial (idealReplayContext fixed nonces fresh T R)
    let f := localReplayStep machine (actualReplies (prfWord F))
    (pads.bind fun T => rows.map (fun R => run f (fuel,start false T R))) =
      (pads.bind fun T => rows.map (fun R => run f (fuel,start true T R))) := by
  let g := cellCap k/4
  let Alpha := OracleBlock (Fin g × Row × Bool) (n+1)
  let Rows := Fin g × Row → Label (n+1)
  let M := prfWord F
  let f := localReplayStep machine (actualReplies M)
  let test := acceptedReplayChallenge machine
  let ctx (fresh : Bool) (T : Fin k → Alpha) (R : Rows) := idealReplayContext fixed nonces fresh T R
  let start (fresh : Bool) (T : Fin k → Alpha) (R : Rows) := withReplayContext initial (ctx fresh T R)
  let pre (fresh : Bool) (T : Fin k → Alpha) (R : Rows) (i : ℕ) :=
    replayPrefix f fuel (start fresh T R) i
  let mark (T : Fin k → Alpha) (R : Rows) :=
    selectedActivation k (fun i => test (pre false T R i))
  let outcome (fresh : Bool) (T : Fin k → Alpha) (R : Rows) :=
    run f (fuel,start fresh T R)
  have hContext fresh T R i : (pre fresh T R i).1.1 = ctx fresh T R :=
    congrArg Prod.fst (replayPrefix_context f fuel (start fresh T R) i)
  have hNoLate fresh T R (i : ℕ) (hi : i < fuel.length) tag
      (ht : test (pre fresh T R i) = some tag) : i<k := by
    obtain ⟨ha,hClass,_⟩ := acceptedReplayChallenge_spec machine (pre fresh T R i) tag.1 tag.2 ht
    have hCur := (replayPrefix_active_cursor machine (actualReplies M) fuel (start fresh T R)
      i hi.le (fun j hj => hFits fresh T R j (hj.trans hi)) ha).1
    have hStart : nativeCursor (start fresh T R) = 0 := hCursor
    have hLt := classifyLocalReplay_challenge_cursor_lt machine _ _ _ _ _ hClass
    change nativeCursor (pre fresh T R i) < BeyondDS.decNat (replayField (pre fresh T R i).1.1 1) at hLt
    rw [hCur,hStart,Nat.zero_add,hContext,
      idealReplayContext_field _ _ _ _ _ _ (by decide) (by decide) (by decide),hBudget] at hLt
    exact hLt
  have hUnique fresh T R (i j : ℕ) (hi : i < fuel.length) (hj : j < fuel.length)
      (hI : ∃ tag, test (pre fresh T R i) = some tag)
      (hJ : ∃ tag, test (pre fresh T R j) = some tag) : i=j := by
    obtain ⟨tagI,hiT⟩ := hI
    obtain ⟨tagJ,hjT⟩ := hJ
    by_contra h
    rcases lt_or_gt_of_ne h with hl | hl
    · have hn := acceptedReplayChallenge_after_none machine M fuel (start fresh T R) i j hl hj.le
        tagI.1 tagI.2 (fun t ht => hFits fresh T R t (ht.trans hj)) hiT
      change test (pre fresh T R j) = none at hn
      rw [hjT] at hn
      contradiction
    · have hn := acceptedReplayChallenge_after_none machine M fuel (start fresh T R) j i hl hi.le
        tagJ.1 tagJ.2 (fun t ht => hFits fresh T R t (ht.trans hi)) hjT
      change test (pre fresh T R i) = none at hn
      rw [hiT] at hn
      contradiction
  have markAt (T : Fin k → Alpha) (R : Rows) (a : Fin k) :
      mark T R = some a ↔ ∃ tag, test (pre false T R a.val) = some tag :=
    selectedActivation_eq_some _ _
      (fun b c hb hc => Fin.ext (hUnique false T R b.val c.val
        (b.isLt.trans_le hFuel) (c.isLt.trans_le hFuel) hb hc)) a
  have hSame (fresh : Bool) (T : Fin k → Alpha) (R : Rows) (a : Fin k) :
      (∃ tag, test (pre fresh T R a.val) = some tag) ↔
        (∃ tag, test (pre false T R a.val) = some tag) := by
    cases fresh
    · rfl
    · have hh := idealReplay_sameMemo_mark_or_fallback machine M fuel initial fixed nonces T hLen false true R R
      rcases hh with ⟨i,hi,tag,h0,h1⟩ | ⟨hNo,_⟩
      · constructor
        · intro ha
          have ei := hUnique true T R a.val i (a.isLt.trans_le hFuel) hi ha ⟨tag,h1⟩
          rw [ei]
          exact ⟨tag,h0⟩
        · intro ha
          have ei := hUnique false T R a.val i (a.isLt.trans_le hFuel) hi ha ⟨tag,h0⟩
          rw [ei]
          exact ⟨tag,h1⟩
      · obtain ⟨h0,h1⟩ := hNo a.val (a.isLt.trans_le hFuel)
        change test (pre false T R a.val) = none at h0
        change test (pre true T R a.val) = none at h1
        simp [h0,h1]
  have hMask fresh T R (a : Fin k) :
      (if some a = mark T R then some (outcome fresh T R) else none) =
        maskMarkedAt test f fuel (start fresh T R) a.val := by
    cases h : test (pre fresh T R a.val) with
    | none =>
      rw [maskMarkedAt_none _ _ _ _ _ h]
      refine if_neg ?_
      intro hEq
      obtain ⟨tag,ht⟩ := (hSame fresh T R a).mpr ((markAt T R a).mp hEq.symm)
      rw [h] at ht
      contradiction
    | some tag =>
      have hEq := (markAt T R a).mpr ((hSame fresh T R a).mp ⟨tag,h⟩)
      rw [if_pos hEq.symm,maskMarkedAt_some _ _ _ _ _ (a.isLt.trans_le hFuel) tag h]
  change ((PMF.uniformOfFintype (Fin k → Alpha)).bind fun T =>
      (PMF.uniformOfFintype Rows).map (outcome false T)) =
    ((PMF.uniformOfFintype (Fin k → Alpha)).bind fun T =>
      (PMF.uniformOfFintype Rows).map (outcome true T))
  apply indexed_replay_law (F n) nonces mark outcome
  · intro T R hm
    have hh := idealReplay_sameMemo_mark_or_fallback machine M fuel initial fixed nonces T hLen false true R R
    rcases hh with ⟨i,hi,tag,h0,_⟩ | ⟨_,hout⟩
    · let a : Fin k := ⟨i,hNoLate false T R i hi tag h0⟩
      have he := (markAt T R a).mpr ⟨tag,h0⟩
      rw [hm] at he
      contradiction
    · exact hout
  · intro a other
    obtain hc | ⟨frame,body,resume,finish,hFactor⟩ :=
      nativeIdealIndexedFactor machine M fuel initial fixed nonces hNonce a
        (a.isLt.trans_le hFuel) other hLen hBudget hPool hCursor
        (fun fresh B R i hi => hFits fresh (restoreReplayBlock a other B) R i hi)
    · refine ⟨none,?_⟩
      intro fresh B R
      rw [hMask]
      exact hc fresh B R
    · let B₀ : Alpha := fun _ _ => false
      let R₀ : Rows := fun _ _ => false
      let T₀ := restoreReplayBlock a other B₀
      let s := start false T₀ R₀
      let q := withReplayContext frame (ctx false T₀ R₀)
      obtain ⟨hp,hm,_⟩ := hFactor false B₀ R₀
      have hp' : pre false T₀ R₀ a.val = q := hp
      have hm' : test q = some (body,resume) := hm
      obtain ⟨hLive,hClass,hTarget⟩ := acceptedReplayChallenge_spec machine q body resume hm'
      have hSpec := classifyLocalReplay_challenge_spec machine q.1.1 q.2.1.2.2
        (currentCoins q) body resume hClass
      obtain ⟨hQPhase,hLegal,_,hBody,_⟩ := hSpec
      have hPreFit : ∀ j < a.val, ReplayFrameFits f (pre false T₀ R₀ j) :=
        fun j hj => hFits false T₀ R₀ j (hj.trans (a.isLt.trans_le hFuel))
      have hActualLive : (pre false T₀ R₀ a.val).2.1.1 = false := by rw [hp']; exact hLive
      have hActualPhase : nativePhase (pre false T₀ R₀ a.val) = 1 := by rw [hp']; exact hQPhase
      have hCur := (replayPrefix_active_cursor machine (actualReplies M) fuel s a.val
        (a.isLt.trans_le hFuel).le hPreFit hActualLive).1
      have hCond : nativePhase s = 1 →
          (replayField s.2.1.2.2 2).length = BeyondDS.decNat (replayField s.1.1 3) := by
        intro h
        have he : nativePhase s = 0 := hPhase
        omega
      have hX := replayPrefix_input_width machine (actualReplies M) fuel s a.val
        (a.isLt.trans_le hFuel).le hPreFit hCond hActualLive hActualPhase
      change nativeCursor (pre false T₀ R₀ a.val) = nativeCursor s + a.val at hCur
      change (replayField (pre false T₀ R₀ a.val).2.1.2.2 2).length =
        BeyondDS.decNat (replayField (ctx false T₀ R₀) 3) at hX
      rw [hp'] at hCur hX
      have hStartCur : nativeCursor s = 0 := hCursor
      rw [hStartCur,Nat.zero_add] at hCur
      rw [idealReplayContext_field _ _ _ _ _ _ (by decide) (by decide) (by decide)] at hX
      change body.length ≤ BeyondDS.decNat (replayField (ctx false T₀ R₀) 1) at hBody
      rw [idealReplayContext_field _ _ _ _ _ _ (by decide) (by decide) (by decide),hBudget] at hBody
      let C : RestrictedDec.Circuit := ⟨(nativeCircuit body).1,(nativeCircuit body).2⟩
      have hC : RestrictedDec.decCircuit body = some C := by simp [decCircuit_native,hLegal,C]
      have hOut := (decoded_circuit_outputs_le _ _ hC).trans hBody
      have hCapped := compile_cells_le _ _ k C hSize hWidth hOut
      have hg : (FixedTopology.compile (BeyondDS.decNat (fixed.getD 3 []))
          (BeyondDS.decNat (fixed.getD 2 [])) C).1.length ≤ g := by
        dsimp [g]
        omega
      obtain ⟨c,hFinish,hWord⟩ := idealNativeChallenge_factor F fixed nonces hNonce a
        frame.2.1.2.2 (currentCoins frame) body finish T₀ R₀ hTarget hLen hSec hPool hCur C hC
        (hWidth.trans hClockK) (hSize.trans hClockK) hX (hX ▸ hWidthPos) hg hClockG
      refine ⟨some c,?_⟩
      intro fresh B R
      rw [hMask]
      have hw := (hFactor fresh B R).2.2
      change maskMarkedAt test f fuel (start fresh (restoreReplayBlock a other B) R) a.val =
        some (finish (renderRequest M
          (ctx fresh (restoreReplayBlock a other B) R,frame.2.1.2.2,currentCoins frame,body) true)) at hw
      rw [hw,hWord fresh (restoreReplayBlock a other B) R,restoreReplayBlock_at,Option.map_some,hFinish]

end PPSLattice.GarbRows

end FILE_GarbIdealNativeLaw

section FILE_GarbReplaySecurity

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity Polynomial

namespace PPSLattice.GarbRows

def cellBits (A : RestrictedDec.Adversary) (n : ℕ) : ℕ :=
  (cellCap (A.p.eval n)).size

def wireSideBits (A : RestrictedDec.Adversary) (n : ℕ) : ℕ :=
  (2*(A.p.eval n+cellCap (A.p.eval n)/4)).size

end PPSLattice.GarbRows

end FILE_GarbReplaySecurity

section FILE_LWEPublicEntropy

set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]

end PPSLattice

end FILE_LWEPublicEntropy

section FILE_LWEFairCoinBlocks

set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity

theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype, iidVec, PMF.pure_map]
  rfl

theorem uniformDist_succ (n : ℕ) :
    AvgPHETH.uniformDist (n+1) =
      (PMF.uniformOfFintype Bool).bind fun b => (AvgPHETH.uniformDist n).map (List.cons b) := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype (α:=Bool) (n+1), iidVec, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp, PMF.map_comp, iidVec_uniformOfFintype]
  congr 1
  funext v
  simp [List.ofFn_succ]

/-- Concatenation of independent fair tapes is uniform on the sum of their lengths. -/
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) := by
  induction m with
  | zero =>
    simp only [uniformDist_zero, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    rw [uniformDist_succ, PMF.bind_bind, Nat.succ_add, uniformDist_succ]
    congr 1
    funext c
    rw [PMF.bind_map, ← ih, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl

end PPSLattice

end FILE_LWEFairCoinBlocks

section FILE_GarbReplayTapeProduct

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.GarbRows

/-- Read consecutive fields of publicly specified lengths. Later tape bits are unused. -/
def splitFixedTape : List ℕ → Str → List Str
  | [], _ => []
  | k::ks, tape => tape.take k :: splitFixedTape ks (tape.drop k)

/-- The ordered product law whose coordinates are the specified fair tapes. -/
noncomputable def fixedTapeProduct : List ℕ → PMF (List Str)
  | [] => PMF.pure []
  | k::ks => (AvgPHETH.uniformDist k).bind fun w => (fixedTapeProduct ks).map (w::·)

private theorem tapeBind_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

/-- Consecutive fields of a longer fair tape have independent fair laws at their
specified lengths. This includes zero-width fields and ignores any suffix. -/
theorem splitFixedTape_law (widths : List ℕ) (total : ℕ) (h : widths.sum ≤ total) :
    (AvgPHETH.uniformDist total).map (splitFixedTape widths) = fixedTapeProduct widths := by
  induction widths generalizing total with
  | nil =>
    change (AvgPHETH.uniformDist total).map (Function.const Str []) = PMF.pure []
    exact PMF.map_const _ _
  | cons k ks ih =>
    have ht : k + (total - k) = total := by simp only [List.sum_cons] at h; omega
    have hTail : ks.sum ≤ total - k := by simp only [List.sum_cons] at h; omega
    rw [← ht,← uniformDist_append,PMF.map_bind,fixedTapeProduct,← ih _ hTail]
    apply tapeBind_support
    intro w hw
    simp only [PMF.map_comp,Function.comp_def]
    congr 1
    funext r
    have hWidth := uniformDist_support_length k hw
    change (w++r).take k :: splitFixedTape ks ((w++r).drop k) = w :: splitFixedTape ks r
    rw [List.take_left' hWidth,List.drop_left' hWidth]

/-- The exact eight field sizes consumed by the native garbling prelude. -/
def replayTapeWidths (A : RestrictedDec.Adversary) (n : ℕ) : List ℕ :=
  let p := A.p.eval n
  let G := cellCap p/4
  [p,cellBits A n,wireSideBits A n,n*p,(2*n+1)*p,(2*n+1)*G,4*(n+1)*G,(p+1)*(p+1+(2*n+1)*G)]

structure ReplayTapeParts where
  announcement : Str
  cellGuess : Str
  slotGuess : Str
  nonceTape : Str
  setupTape : Str
  keyTape : Str
  rowTape : Str
  localTape : Str

/-- Collect the exact named fields of the native garbling prelude. -/
def splitReplayTape (A : RestrictedDec.Adversary) (n : ℕ) (tape : Str) : ReplayTapeParts :=
  let fields := splitFixedTape (replayTapeWidths A n) tape
  ⟨fields.getD 0 [],fields.getD 1 [],fields.getD 2 [],fields.getD 3 [],
    fields.getD 4 [],fields.getD 5 [],fields.getD 6 [],fields.getD 7 []⟩

/-- Eight independent fair inputs to the garbling prelude, before any semantic
interpretation of announcement, guesses, nonce pool or wire keys. -/
noncomputable def replayTapeProduct (A : RestrictedDec.Adversary) (n : ℕ) : PMF ReplayTapeParts :=
  let p := A.p.eval n
  let G := cellCap p/4
  (AvgPHETH.uniformDist p).bind fun a =>
    (AvgPHETH.uniformDist (cellBits A n)).bind fun c =>
    (AvgPHETH.uniformDist (wireSideBits A n)).bind fun s =>
    (AvgPHETH.uniformDist (n*p)).bind fun ns =>
    (AvgPHETH.uniformDist ((2*n+1)*p)).bind fun ks =>
    (AvgPHETH.uniformDist ((2*n+1)*G)).bind fun kw =>
    (AvgPHETH.uniformDist (4*(n+1)*G)).bind fun rs =>
    (AvgPHETH.uniformDist ((p+1)*(p+1+(2*n+1)*G))).map fun loc =>
      ⟨a,c,s,ns,ks,kw,rs,loc⟩

theorem splitReplayTape_law (A : RestrictedDec.Adversary) (n total : ℕ)
    (h : (replayTapeWidths A n).sum ≤ total) :
    (AvgPHETH.uniformDist total).map (splitReplayTape A n) = replayTapeProduct A n := by
  let assemble (f : List Str) : ReplayTapeParts :=
    ⟨f.getD 0 [],f.getD 1 [],f.getD 2 [],f.getD 3 [],f.getD 4 [],f.getD 5 [],f.getD 6 [],f.getD 7 []⟩
  change (AvgPHETH.uniformDist total).map (assemble ∘ splitFixedTape (replayTapeWidths A n)) = _
  rw [← PMF.map_comp,splitFixedTape_law _ _ h]
  simp [replayTapeWidths,replayTapeProduct,fixedTapeProduct,PMF.map_bind,assemble,PMF.pure_map]
  rfl

/-- The other seven fields use the same cumulative offsets as `prepareReplay`. -/
theorem splitReplayTape_offsets (A : RestrictedDec.Adversary) (n : ℕ) (tape : Str) :
    let p := A.p.eval n
    let G := cellCap p/4
    let ce := cellBits A n
    let we := wireSideBits A n
    let nonceOffset := p+ce+we
    let setupOffset := nonceOffset+n*p
    let keyOffset := setupOffset+(2*n+1)*p
    let rowOffset := keyOffset+(2*n+1)*G
    let localOffset := rowOffset+4*(n+1)*G
    splitReplayTape A n tape =
      ⟨tape.take p,(tape.drop p).take ce,(tape.drop (p+ce)).take we,
        (tape.drop nonceOffset).take (n*p),(tape.drop setupOffset).take ((2*n+1)*p),
        (tape.drop keyOffset).take ((2*n+1)*G),(tape.drop rowOffset).take (4*(n+1)*G),
        (tape.drop localOffset).take ((p+1)*(p+1+(2*n+1)*G))⟩ := by
  simp only [splitReplayTape,replayTapeWidths,splitFixedTape,List.getD_cons_zero,List.getD_cons_succ,
    List.drop_drop]

end PPSLattice.GarbRows

end FILE_GarbReplayTapeProduct

section FILE_GarbNativeNonceReservoirLite

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

private theorem decodeNonceWidth (n : ℕ) : BeyondDS.decNat (encNat n) = n := by
  induction n <;> simp [BeyondDS.decNat,encNat]

/-- A public width and enough tape positions determine the exact fixed batch. -/
theorem nonceWords_of_length (n count : ℕ) (raw : Str) (h : count ≤ raw.length) :
    nonceWords (encNat n) count raw = (List.range count).map (fun i => (raw.drop (n*i)).take n) := by
  unfold nonceWords
  rw [decodeNonceWidth,boundedRange_of_le _ _ h]

end PPSLattice.GarbRows

end FILE_GarbNativeNonceReservoirLite

section FILE_GarbNativeNonceGuard

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

/-- The native guard accepts exactly when the nonce list has no collision. -/
theorem wireNodup_eq (xs : List Str) : wireNodup xs = true ↔ xs.Nodup := by
  unfold wireNodup
  rw [List.all_eq_true,List.nodup_iff_injective_get]
  constructor
  · intro h i j he
    have hi := h i.val (List.mem_range.mpr i.isLt)
    have hij := (List.all_eq_true.mp hi) j.val (List.mem_range.mpr j.isLt)
    have hWords : xs.getD i.val [] = xs.getD j.val [] := by
      rw [List.getD_eq_getElem _ _ i.isLt,List.getD_eq_getElem _ _ j.isLt]
      exact he
    apply Fin.ext
    simpa only [comparePositions,hWords,decide_true,Bool.not_true,Bool.or_false,decide_eq_true_eq] using hij
  · intro h i hi
    rw [List.all_eq_true]
    intro j hj
    by_cases he : i=j
    · simp [comparePositions,he]
    · have hWords : xs.getD i [] ≠ xs.getD j [] := by
        intro hw
        let a := (⟨i,List.mem_range.mp hi⟩ : Fin xs.length)
        let b := (⟨j,List.mem_range.mp hj⟩ : Fin xs.length)
        apply he
        have hAB : xs.get a = xs.get b := by
          rw [List.getD_eq_getElem _ _ a.isLt,List.getD_eq_getElem _ _ b.isLt] at hw
          exact hw
        exact congrArg (fun z : Fin xs.length => z.val) (h hAB)
      simp only [comparePositions,he,hWords,decide_false,Bool.not_false,Bool.false_or]

end PPSLattice.GarbRows

end FILE_GarbNativeNonceGuard

section FILE_GarbNativeAnnouncement

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice.GarbRows

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem canonicalAnnouncement_exact (r : Str × Str) :
    canonicalAnnouncement r = (r.1,encNat (BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 [])),
      encNat (BeyondDS.decNat ((BeyondDS.untup r.2).getD 1 []))) := by
  simp [canonicalAnnouncement,announceField]

private theorem decodeAnnouncementWidth (n : ℕ) : BeyondDS.decNat (encNat n) = n := by
  induction n <;> simp [BeyondDS.decNat,encNat]

/-- Both announced dimensions are bounded by the trimmed original move, and the
canonical unary encodings add only their final separator bit. -/
theorem prepareAnnouncement_bounds (A : RestrictedDec.Adversary) (n : ℕ) (tape : Str) :
    let a := prepareAnnouncement A (encNat n,tape)
    a.1.length ≤ A.p.eval n ∧ a.2.1.length ≤ A.p.eval n+1 ∧ a.2.2.length ≤ A.p.eval n+1 := by
  let R := firstAnnouncementStep A (encNat n,tape)
  have hState : R.1.length ≤ A.p.eval n := by
    unfold R firstAnnouncementStep
    simp only [decodeAnnouncementWidth]
    exact List.length_take_le _ _
  have hMove : R.2.length ≤ A.p.eval n := by
    unfold R firstAnnouncementStep
    simp only [decodeAnnouncementWidth]
    exact List.length_take_le _ _
  have hField (i : ℕ) : BeyondDS.decNat ((BeyondDS.untup R.2).getD i []) ≤ A.p.eval n :=
    (BeyondDS.decNat_le_length _).trans ((BeyondDS.untup_field_length_le _ _).trans hMove)
  change (canonicalAnnouncement R).1.length ≤ A.p.eval n ∧
     (canonicalAnnouncement R).2.1.length ≤ A.p.eval n+1 ∧ (canonicalAnnouncement R).2.2.length ≤ A.p.eval n+1
  rw [canonicalAnnouncement_exact]
  refine ⟨hState,?_,?_⟩
  · simpa [encNat] using Nat.succ_le_succ (hField 0)
  · simpa [encNat] using Nat.succ_le_succ (hField 1)

/-- The initial announcement depends only on the adversary's reserved prefix. -/
theorem prepareAnnouncement_take_prefix (A : RestrictedDec.Adversary) (nField raw : Str) :
    prepareAnnouncement A (nField,raw.take (A.p.eval (BeyondDS.decNat nField))) =
      prepareAnnouncement A (nField,raw) := by
  simp only [prepareAnnouncement,firstAnnouncementStep,List.take_take,min_self]

end PPSLattice.GarbRows

end FILE_GarbNativeAnnouncement

section FILE_GarbReplayFrameSizes

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

private theorem selfDelim_length_at (w : Str) : (BeyondDS.selfDelim w).length = 2*w.length+2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [BeyondDS.selfDelim,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

theorem replayTuple_length (fs : List Str) :
    (BeyondDS.tup fs).length = (fs.map (fun w : Str => 2*w.length+2)).sum := by
  induction fs with
  | nil => rfl
  | cons w fs ih =>
    change (BeyondDS.selfDelim w ++ BeyondDS.tup fs).length = _
    simp only [List.length_append,selfDelim_length_at,List.map_cons,List.sum_cons,ih]

theorem replayFrame_length (phase cursor input state reply : Str) :
    (replayFrame phase cursor input state reply).length =
      2*(phase.length+cursor.length+input.length+state.length+reply.length)+10 := by
  unfold replayFrame
  rw [replayTuple_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

private theorem flatten_mapIdx_bound {α : Type} (f : ℕ → α → Str) (xs : List α) (width : ℕ)
    (h : ∀ i a, (f i a).length ≤ width) :
    (xs.mapIdx f).flatten.length ≤ width*xs.length := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapIdx_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add (h 0 x) (ih (fun i => f (i+1)) (fun i a => h (i+1) a)) |>.trans (by omega)

private theorem flatten_map_bound {α : Type} (f : α → Str) (xs : List α) (width : ℕ)
    (h : ∀ a, (f a).length ≤ width) :
    (xs.map f).flatten.length ≤ width*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (h x) ih).trans (by omega)

theorem nativeWire_replay_length (nField raw : Str) (j : ℕ) (b : Bool) :
    (nativeWire nField raw j b).length = BeyondDS.decNat nField+1 := by
  rw [nativeWire_exact]
  simp

private theorem nativeOracleRow_replay_length (M : Str → Str) (p : OracleContext)
    (index : Str) (out : ℕ) (g : FixedTopology.GateCode) (r : Row) :
    (nativeOracleRow M p index out g r).length ≤ BeyondDS.decNat p.1.1+1 := by
  unfold nativeOracleRow
  simp only [TwoKeyTree.rawXor,List.length_map,List.length_zip,nativeFullWire_exact,List.length_ofFn]
  exact Nat.min_le_left _ _

theorem nativeHybridRow_replay_length (M : Str → Str) (job : RenderContext)
    (i : ℕ) (g : FixedTopology.GateCode) (r : Row) :
    (nativeHybridRow M job i g r).length ≤ BeyondDS.decNat job.1.1.1+1 := by
  unfold nativeHybridRow
  dsimp only
  split
  · exact sliceWidth_le _ _ _ _
  · exact nativeOracleRow_replay_length _ _ _ _ _ _

theorem nativeHybridBits_replay_length (M : Str → Str) (job : RenderContext)
    (gs : List FixedTopology.GateCode) (outs : List ℕ) :
    (nativeHybridBits M job gs outs).length ≤
      job.1.1.2.2.2.2.length + 4*(BeyondDS.decNat job.1.1.1+1)*gs.length + outs.length := by
  have tableBound (i : ℕ) (g : FixedTopology.GateCode) :
      (nativeHybridTableWord M job i g).length ≤ 4*(BeyondDS.decNat job.1.1.1+1) := by
    unfold nativeHybridTableWord
    rw [List.flatMap_def]
    have h := flatten_map_bound (nativeHybridRow M job i g) rows
      (BeyondDS.decNat job.1.1.1+1) (nativeHybridRow_replay_length M job i g)
    simpa only [show rows.length=4 by rfl,Nat.mul_comm _ 4] using h
  unfold nativeHybridBits nativeHybridPayload
  simp only [List.length_append,List.length_map]
  exact Nat.add_le_add_right (Nat.add_le_add_left (flatten_mapIdx_bound _ _ _ tableBound) _) _

theorem requestInputWord_replay_length (q : ReplyRequest) :
    (requestInputWord q).length =
      2*((replayField q.1 0).length+(replayField q.1 3).length+(replayField q.1 2).length+
        q.2.2.2.length*(2*(BeyondDS.decNat (replayField q.1 0)+1)+2))+8 := by
  unfold requestInputWord
  rw [replayTuple_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  generalize h : q.2.2.2.length = k
  have hLabels : ∀ (indices : List ℕ), (BeyondDS.tup (indices.map
      (fun j => nativeWire (replayField q.1 0) (replayField q.1 7) j (q.2.2.2.getD j false)))).length =
      indices.length*(2*(BeyondDS.decNat (replayField q.1 0)+1)+2) := by
    intro indices
    rw [replayTuple_length,List.map_map]
    induction indices with
    | nil => simp
    | cons i indices ih =>
      simp only [List.map_cons,List.length_cons,List.sum_cons,Function.comp_def,nativeWire_replay_length] at ih ⊢
      rw [Nat.add_mul,ih]
      omega
  rw [hLabels,List.length_range]
  omega

theorem renderRequest_replay_length (M : Str → Str) (q : ReplyRequest) (challenge : Bool) :
    (renderRequest M q challenge).length ≤ (requestNonce q).length +
      4*(BeyondDS.decNat (replayField q.1 0)+1)*(requestPlan q).1.length + (requestPlan q).2.length := by
  unfold renderRequest
  exact nativeHybridBits_replay_length _ _ _ _

end PPSLattice.GarbRows

end FILE_GarbReplayFrameSizes

section FILE_GarbReplayFrameFits

set_option autoImplicit false
set_option maxHeartbeats 4000000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open ReactiveTape

private theorem replayField_mem_bound (cur w f : Str) (h : f ∈ BeyondDS.untupAux cur w) :
    f.length ≤ cur.length+w.length := by
  cases w with
  | nil => simp [BeyondDS.untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [BeyondDS.untupAux] at h
    | cons c rest =>
      rw [BeyondDS.untupAux] at h
      split at h
      · have hh := replayField_mem_bound (b::cur) rest f h
        simp only [List.length_cons] at hh ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hh := replayField_mem_bound [] rest f hm
            simp only [List.length_nil,List.length_cons] at hh ⊢
            omega
        · have hh := replayField_mem_bound cur rest f h
          simp only [List.length_cons] at hh ⊢
          omega
termination_by w.length

theorem replayField_length_bound (w : Str) (j : ℕ) : (replayField w j).length ≤ w.length := by
  unfold replayField
  by_cases h : j < (BeyondDS.untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil,Nat.zero_add] using
      replayField_mem_bound [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

theorem requestPlan_replay_bounds (q : ReplyRequest) (p : ℕ)
    (ha : circuitAdmissible q.2.2.2 = true) (hBody : q.2.2.2.length ≤ p)
    (hS : BeyondDS.decNat (replayField q.1 2) ≤ p)
    (hE : BeyondDS.decNat (replayField q.1 3) ≤ p)
    (hClock : p ≤ (replayField q.1 13).length) :
    (requestPlan q).1.length ≤ cellCap p/4 ∧ (requestPlan q).2.length ≤ p := by
  let C : RestrictedDec.Circuit := ⟨(nativeCircuit q.2.2.2).1,(nativeCircuit q.2.2.2).2⟩
  have hC : RestrictedDec.decCircuit q.2.2.2 = some C := by
    simp only [decCircuit_native,ha,if_true,C]
  have hOut := (decoded_circuit_outputs_le _ _ hC).trans hBody
  have hp : ((requestPlan q).1.map FixedTopology.interpret,(requestPlan q).2) =
      FixedTopology.compile (BeyondDS.decNat (replayField q.1 3))
        (BeyondDS.decNat (replayField q.1 2)) C := by
    unfold requestPlan
    exact FixedTopology.nativePlan_exact _ _ _ C (hE.trans hClock) (hS.trans hClock)
  constructor
  · have hL := congrArg (fun z : List FixedTopology.Gate × List ℕ => z.1.length) hp
    simp only [List.length_map] at hL
    have h := compile_cells_le _ _ p C hS hE hOut
    rw [hL]
    omega
  · exact (congrArg (fun z : List FixedTopology.Gate × List ℕ => z.2.length) hp).le.trans
      ((compiledOuts_length _ _ C).le.trans hOut)

def replayWorkClock (n p : ℕ) : ℕ := 64*(n+2)*(p+cellCap p/4+2)^3

def replayReplyBound (n p : ℕ) : ℕ := 16*(n+2)*(p+cellCap p/4+2)

private theorem rawRender_le_replayReplyBound (n p : ℕ) :
    n+4*(n+1)*(cellCap p/4)+p ≤ replayReplyBound n p := by
  unfold replayReplyBound
  let G := cellCap p/4
  change n+4*(n+1)*G+p ≤ 16*(n+2)*(p+G+2)
  nlinarith

private theorem rawInput_le_replayReplyBound (n p : ℕ) :
    2*(n+1+(p+1)+(p+1)+p*(2*(n+1)+2))+8 ≤ replayReplyBound n p := by
  unfold replayReplyBound
  let G := cellCap p/4
  change 2*(n+1+(p+1)+(p+1)+p*(2*(n+1)+2))+8 ≤ 16*(n+2)*(p+G+2)
  nlinarith

private theorem replyBound_le_replayWorkClock (n p : ℕ) :
    2*(3+(p+1)+p+p+replayReplyBound n p)+10 ≤ replayWorkClock n p := by
  unfold replayReplyBound replayWorkClock
  let G := cellCap p/4
  let b := p+G+2
  change 2*(3+(p+1)+p+p+16*(n+2)*b)+10 ≤ 64*(n+2)*b^3
  have hb : p+2 ≤ b := by dsimp [b]; omega
  have h1 : 1 ≤ b := by omega
  have hpow : b ≤ b^3 := by
    calc
      b = b*1*1 := by simp
      _ ≤ b*b*b := Nat.mul_le_mul (Nat.mul_le_mul_left b h1) h1
      _ = b^3 := by ring
  have ht := Nat.mul_le_mul_left (64*(n+2)) hpow
  have hp := Nat.mul_le_mul_left (n+2) (show p ≤ b by omega)
  nlinarith

structure ReplayPublicSizes (ctx : Str) (n p : ℕ) : Prop where
  security : replayField ctx 0 = encNat n
  budget : BeyondDS.decNat (replayField ctx 1) = p
  size : ∃ s ≤ p, replayField ctx 2 = encNat s
  width : ∃ ell ≤ p, replayField ctx 3 = encNat ell
  planClock : p ≤ (replayField ctx 13).length
  nonce : ∀ i, ((BeyondDS.untup (replayField ctx 6)).getD i []).length ≤ n

theorem ReplayPublicSizes.inputBound {ctx frame coins body : Str} {n p : ℕ}
    (h : ReplayPublicSizes ctx n p) (hBody : body.length ≤ p) :
    (requestInputWord (ctx,frame,coins,body)).length ≤ replayReplyBound n p := by
  obtain ⟨s,hs,hS⟩ := h.size
  obtain ⟨ell,he,hE⟩ := h.width
  rw [requestInputWord_replay_length]
  change 2*((replayField ctx 0).length+(replayField ctx 3).length+
    (replayField ctx 2).length+body.length*(2*(BeyondDS.decNat (replayField ctx 0)+1)+2))+8 ≤ _
  rw [h.security,hS,hE,BeyondDS.decNat_encNat_checked]
  simp only [encNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil,zero_add]
  have hh := Nat.mul_le_mul_right (2*(n+1)+2) hBody
  exact (show 2*(n+1+(ell+1)+(s+1)+body.length*(2*(n+1)+2))+8 ≤
    2*(n+1+(p+1)+(p+1)+p*(2*(n+1)+2))+8 by omega).trans (rawInput_le_replayReplyBound n p)

theorem ReplayPublicSizes.renderBound {ctx frame coins body : Str} {n p : ℕ}
    (h : ReplayPublicSizes ctx n p) (hBody : body.length ≤ p)
    (ha : circuitAdmissible body = true) (M : Str → Str) (challenge : Bool) :
    (renderRequest M (ctx,frame,coins,body) challenge).length ≤ replayReplyBound n p := by
  let q : ReplyRequest := (ctx,frame,coins,body)
  obtain ⟨s,hs,hS⟩ := h.size
  obtain ⟨ell,he,hE⟩ := h.width
  have hS' : BeyondDS.decNat (replayField q.1 2) ≤ p := by simpa [q,hS,BeyondDS.decNat_encNat_checked] using hs
  have hE' : BeyondDS.decNat (replayField q.1 3) ≤ p := by simpa [q,hE,BeyondDS.decNat_encNat_checked] using he
  obtain ⟨hG,hO⟩ := requestPlan_replay_bounds q p ha hBody hS' hE' h.planClock
  have hN : (requestNonce q).length ≤ n := h.nonce _
  have hn : BeyondDS.decNat (replayField q.1 0) = n := by
    simp [q,h.security,BeyondDS.decNat_encNat_checked]
  calc
    _ ≤ (requestNonce q).length + 4*(BeyondDS.decNat (replayField q.1 0)+1)*
        (requestPlan q).1.length + (requestPlan q).2.length := renderRequest_replay_length _ _ _
    _ ≤ n+4*(n+1)*(cellCap p/4)+p := by
      rw [hn]
      exact Nat.add_le_add (Nat.add_le_add hN (Nat.mul_le_mul_left _ hG)) hO
    _ ≤ _ := rawRender_le_replayReplyBound n p

/-- The only mutable wire data needed for the truncation bound. -/
structure ReplayFrameShape (p : ℕ) (frame : Str) : Prop where
  phase : (replayField frame 0).length ≤ 3
  cursor : ∃ j, replayField frame 1 = encNat j
  input : (replayField frame 2).length ≤ p

/-- Every nonterminal actual replay step fits and preserves the frame shape. -/
theorem localReplayStep_fits (machine M : Str → Str) {ctx frame coins : Str} {n p : ℕ}
    (h : ReplayPublicSizes ctx n p) (hFrame : ReplayFrameShape p frame)
    (hRunning : (localReplayStep machine (actualReplies M) (ctx,frame,coins)).1 = false) :
    let f := (localReplayStep machine (actualReplies M) (ctx,frame,coins)).2.2
    f.length ≤ replayWorkClock n p ∧ ReplayFrameShape p f := by
  let Good (out : ReactiveTape.Frame) :=
    out.1 = false → out.2.2.length ≤ replayWorkClock n p ∧ ReplayFrameShape p out.2.2
  suffices Good (localReplayStep machine (actualReplies M) (ctx,frame,coins)) from this hRunning
  let budget := BeyondDS.decNat (replayField ctx 1)
  let out := machine (BeyondDS.tup [replayField ctx 0,replayField frame 3,
      replayField frame 4,coins.take budget])
  let st := (replayField out 0).take budget
  let mv := (replayField out 1).take budget
  let body := replayField mv 1
  have hSt : st.length ≤ p := by
    exact (List.length_take_le _ _).trans h.budget.le
  have hBody : body.length ≤ p :=
    (replayField_length_bound _ _).trans ((List.length_take_le _ _).trans h.budget.le)
  have hEnd (hit bit : Bool) : Good (true,hit && bit,[]) := by
    intro hg
    contradiction
  have hNext (phase x reply : Str) (hPhase : phase.length ≤ 3) (hX : x.length ≤ p)
      (hReply : reply.length ≤ replayReplyBound n p)
      (hIndex : ¬ budget ≤ BeyondDS.decNat (replayField frame 1)) :
      Good (false,false,replayFrame phase (true::replayField frame 1) x st reply) := by
    intro _
    obtain ⟨i,hi⟩ := hFrame.cursor
    have hI : (true::replayField frame 1).length ≤ p+1 := by
      rw [hi,BeyondDS.decNat_encNat_checked,show budget=p from h.budget] at hIndex
      simp [hi,encNat]
      omega
    refine ⟨?_,?_⟩
    · rw [replayFrame_length]
      exact (show 2*(phase.length+(true::replayField frame 1).length+x.length+st.length+reply.length)+10 ≤
        2*(3+(p+1)+p+p+replayReplyBound n p)+10 by omega).trans (replyBound_le_replayWorkClock n p)
    · refine ⟨?_,?_,?_⟩
      · simpa only [replayField,replayFrame,BeyondDS.untup_tup_checked,List.getD_cons_zero] using hPhase
      · refine ⟨i+1,?_⟩
        simp only [replayField,replayFrame,BeyondDS.untup_tup_checked,List.getD_cons_succ,List.getD_cons_zero]
        change true::replayField frame 1 = encNat (i+1)
        rw [hi]
        rw [encNat,encNat,List.replicate_succ]
        rfl
      · simpa only [replayField,replayFrame,BeyondDS.untup_tup_checked,
          List.getD_cons_succ,List.getD_cons_zero] using hX
  unfold localReplayStep
  dsimp only
  split
  · exact hEnd _ _
  · rename_i hIndex
    split
    · split
      · rename_i hAux
        have ha : circuitAdmissible body = true := by
          change (circuitAdmissible body && _) = true at hAux
          simp only [Bool.and_eq_true] at hAux
          exact hAux.1
        exact hNext _ _ _ hFrame.phase hFrame.input (h.renderBound hBody ha M false) hIndex
      · exact hNext _ _ _ hFrame.phase hFrame.input (Nat.zero_le _) hIndex
    · split
      · split
        · split
          · exact hEnd _ _
          · exact hNext _ _ _ (by decide) hBody (h.inputBound hBody) hIndex
        · exact hEnd _ _
      · split
        · split
          · rename_i hGood
            have ha : circuitAdmissible body = true := by
              have hCircuit := hGood.2
              change (circuitAdmissible body && _) = true at hCircuit
              simp only [Bool.and_eq_true] at hCircuit
              exact hCircuit.1
            simp only [actualReplies]
            split
            · exact hNext _ _ _ (by decide) hFrame.input (h.renderBound hBody ha M true) hIndex
            · exact hEnd _ _
          · exact hEnd _ _
        · split <;> exact hEnd _ _

theorem ReplayFrameShape.initial (p : ℕ) (st reply : Str) :
    ReplayFrameShape p (replayFrame (encNat 0) (encNat 0) [] st reply) := by
  constructor
  · simp [replayField,replayFrame,BeyondDS.untup_tup_checked,encNat]
  · exact ⟨0,by simp [replayField,replayFrame,BeyondDS.untup_tup_checked]⟩
  · simp [replayField,replayFrame,BeyondDS.untup_tup_checked]

theorem replayStep_shape_of_active (machine M : Str → Str) (s : ReactiveTape.State)
    (tick : Bool) {n p : ℕ} (hPublic : ReplayPublicSizes s.1.1 n p)
    (hClock : replayWorkClock n p ≤ s.1.2.1.length)
    (hShape : s.2.1.1 = false → ReplayFrameShape p s.2.1.2.2)
    (hActive : (step (localReplayStep machine (actualReplies M)) (s,tick)).2.1.1 = false) :
    ReplayFrameShape p (step (localReplayStep machine (actualReplies M)) (s,tick)).2.1.2.2 := by
  have hs : s.2.1.1 = false := by
    cases he : s.2.1.1
    · rfl
    · simp [step,he] at hActive
  let f := localReplayStep machine (actualReplies M)
  let out := f (s.1.1,s.2.1.2.2,currentCoins s)
  have ho : out.1 = false := by simpa [step,hs,currentCoins,out,f] using hActive
  obtain ⟨hSize,hNew⟩ := localReplayStep_fits machine M hPublic (hShape hs) ho
  change ReplayFrameShape p (step f (s,tick)).2.1.2.2
  simp only [step,hs,Bool.false_eq_true,if_false]
  change ReplayFrameShape p (out.2.2.take s.1.2.1.length)
  rw [List.take_of_length_le (hSize.trans hClock)]
  exact hNew

theorem replayPrefix_shape_of_active (machine M : Str → Str) (fuel : Str)
    (s : ReactiveTape.State) {n p : ℕ} (hPublic : ReplayPublicSizes s.1.1 n p)
    (hClock : replayWorkClock n p ≤ s.1.2.1.length)
    (hShape : s.2.1.1 = false → ReplayFrameShape p s.2.1.2.2)
    (i : ℕ) (hi : i ≤ fuel.length) :
    let t := replayPrefix (localReplayStep machine (actualReplies M)) fuel s i
    t.2.1.1 = false → ReplayFrameShape p t.2.1.2.2 := by
  let f := localReplayStep machine (actualReplies M)
  change (replayPrefix f fuel s i).2.1.1 = false → _
  induction i with
  | zero => exact hShape
  | succ i ih =>
    let t := replayPrefix f fuel s i
    have hPre : t.1=s.1 := replayPrefix_context f fuel s i
    rw [replayPrefix_succ f fuel s i (by omega)]
    exact replayStep_shape_of_active machine M t _ (congrArg Prod.fst hPre ▸ hPublic)
      (by simpa only [hPre] using hClock) (ih (by omega))

/-- The original reactive machine preserves every emitted active frame on
every reachable prefix, including prefixes with terminal earlier steps. -/
theorem replayPrefix_frameFits (machine M : Str → Str) (fuel : Str) (s : ReactiveTape.State)
    {n p : ℕ} (hPublic : ReplayPublicSizes s.1.1 n p)
    (hClock : replayWorkClock n p ≤ s.1.2.1.length)
    (hShape : s.2.1.1 = false → ReplayFrameShape p s.2.1.2.2) (i : ℕ) (hi : i ≤ fuel.length) :
    ReplayFrameFits (localReplayStep machine (actualReplies M))
      (replayPrefix (localReplayStep machine (actualReplies M)) fuel s i) := by
  let f := localReplayStep machine (actualReplies M)
  let t := replayPrefix f fuel s i
  have hPre : t.1 = s.1 := replayPrefix_context f fuel s i
  intro ht ho
  have hShape' := replayPrefix_shape_of_active machine M fuel s hPublic hClock hShape i hi ht
  have hPub' : ReplayPublicSizes t.1.1 n p := by simpa only [hPre] using hPublic
  have hSize := (localReplayStep_fits machine M hPub' hShape' ho).1
  apply hSize.trans
  change replayWorkClock n p ≤ t.1.2.1.length
  rw [hPre]
  exact hClock

end PPSLattice.GarbRows

end FILE_GarbReplayFrameFits

section FILE_GarbReplayPreparedFits

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF ReactiveTape

/-- The exact state constructed by the production replay before any activation. -/
def preparedReplayState (ctx : Str) (memo : Memo) : State :=
  let fs := BeyondDS.untup ctx
  ((BeyondDS.tup (fs.take 12 ++ [memoWord memo] ++ fs.drop 13),fs.getD 13 [],fs.getD 17 []),
    (false,false,fs.getD 15 []),fs.getD 16 [])

theorem straightReplay_preparedReplayState (machine M : Str → Str) (ctx : Str) (memo : Memo) :
    straightReplay machine M (ctx,memo) =
      ((replayField ctx 18).head?.getD false &&
        run (localReplayStep machine (actualReplies M)) (replayField ctx 14,preparedReplayState ctx memo)) := rfl

end PPSLattice.GarbRows

end FILE_GarbReplayPreparedFits

section FILE_GarbBatchAdversary

set_option autoImplicit false
set_option maxHeartbeats 1800000
open OAI.MetricKMedian.Binary.Automatic QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

def batchMessage (finish : Str × Memo → Bool) (ctx : Str) (qs : List Str) (log : Memo) :
    Str × Str :=
  match qs with
  | [] => ([],emitFinish (finish (ctx,log)))
  | q::qs => (batchPack ctx q qs log,emitQuery q)

@[simp] theorem batchContinue_message (finish : Str × Memo → Bool) (ctx : Str)
    (qs : List Str) (log : Memo) :
    batchContinue finish ctx qs log =
      BeyondDS.tup [(batchMessage finish ctx qs log).1,(batchMessage finish ctx qs log).2] := by
  cases qs <;> rfl

def CoinFrame (prepare : Str × Str → Str × List Str) (n : ℕ) {k : ℕ} (coins : Fin k → Bool) :
    BatchFrame :=
  let a := prepare (encNat n,List.ofFn coins)
  ⟨a.1,a.2⟩

noncomputable def prepareLaw (prepare : Str × Str → Str × List Str) (budget : Polynomial ℕ)
    (n : ℕ) : PMF BatchFrame :=
  (PMF.uniformOfFintype (Fin (budget.eval n) → Bool)).map (CoinFrame prepare n)

def withinBudget (k : ℕ) (msg : Str × Str) : Prop :=
  msg.1.length ≤ k ∧ msg.2.length ≤ k

theorem batchAdversary_initial (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (budget : Polynomial ℕ) (n : ℕ)
    (h : ∀ f ∈ (prepareLaw prepare budget n).support,
      withinBudget (budget.eval n) (batchMessage finish f.context f.requests [])) :
    (batchAdversary prepare finish budget).activate n [] [] =
      (prepareLaw prepare budget n).map (fun frame => batchMessage finish frame.context frame.requests []) := by
  rw [RestrictedDec.Adversary.activate,prepareLaw,PMF.map_comp]
  apply GarbRows.map_congr_support
  intro coins hCoin
  have hs : CoinFrame prepare n coins ∈ (prepareLaw prepare budget n).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨coins,hCoin,rfl⟩
  have hMsg := h _ hs
  simp only [batchAdversary,batchStep_initial,batchContinue_message,BeyondDS.untup_tup_checked,
    List.getD_cons_zero,List.getD_cons_succ,Function.comp_def]
  change ((batchMessage finish (CoinFrame prepare n coins).context (CoinFrame prepare n coins).requests []).1.take
        (budget.eval n),
      (batchMessage finish (CoinFrame prepare n coins).context (CoinFrame prepare n coins).requests []).2.take
        (budget.eval n)) = batchMessage finish (CoinFrame prepare n coins).context (CoinFrame prepare n coins).requests []
  simp only [List.take_of_length_le hMsg.1,List.take_of_length_le hMsg.2,Prod.eta]

theorem batchAdversary_resume (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (budget : Polynomial ℕ) (n : ℕ)
    (context q : Str) (qs : List Str) (log : Memo) (reply : Str)
    (h : withinBudget (budget.eval n) (batchMessage finish context qs ((q,reply)::log))) :
    (batchAdversary prepare finish budget).activate n (batchPack context q qs log) reply =
      PMF.pure (batchMessage finish context qs ((q,reply)::log)) := by
  unfold RestrictedDec.Adversary.activate
  simp only [batchAdversary,batchStep_resume,batchContinue_message,BeyondDS.untup_tup_checked,
    List.getD_cons_zero,List.getD_cons_succ,List.take_of_length_le h.1,List.take_of_length_le h.2,Prod.eta]
  exact PMF.map_const _ _

theorem batchAdversary_transitions (prepare : Str × Str → Str × List Str)
    (finish : Str × Memo → Bool) (budget : Polynomial ℕ) (n : ℕ) (good : FrameInvariant)
    (hFirst : ∀ f ∈ (prepareLaw prepare budget n).support,
      withinBudget (budget.eval n) (batchMessage finish f.context f.requests []))
    (hNext : ∀ ctx q qs log reply, good ctx q qs log → reply.length=n+1 →
      withinBudget (budget.eval n) (batchMessage finish ctx qs ((q,reply)::log)))
    (hGood : ∀ f ∈ (prepareLaw prepare budget n).support, ∀ q qs, f.requests=q::qs → good f.context q qs [])
    (hKeep : ∀ ctx q q' qs log reply, good ctx q (q'::qs) log → reply.length=n+1 →
      good ctx q' qs ((q,reply)::log)) :
    BatchTransitions (batchAdversary prepare finish budget) n (prepareLaw prepare budget n) batchPack
      (fun c l => finish (c,l)) good where
  initial := batchAdversary_initial prepare finish budget n hFirst
  initial_good := hGood
  resume := fun c q qs l w hg hw => batchAdversary_resume prepare finish budget n c q qs l w (hNext _ _ _ _ _ hg hw)
  preserve := hKeep

end PPSLattice.UniformPRF

end FILE_GarbBatchAdversary

section FILE_GarbBatchBounds

set_option autoImplicit false
set_option maxHeartbeats 2000000
open QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

private theorem selfDelim_length (w : Str) : (BeyondDS.selfDelim w).length = 2*w.length+2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [BeyondDS.selfDelim,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

private theorem tup_length_fields (fs : List Str) :
    (BeyondDS.tup fs).length = (fs.map (fun w : Str => 2*w.length+2)).sum := by
  induction fs with
  | nil => rfl
  | cons w fs ih =>
    change (BeyondDS.selfDelim w ++ BeyondDS.tup fs).length = _
    simp only [List.length_append,selfDelim_length,List.map_cons,List.sum_cons,ih]

private theorem tup_length_bound (fs : List Str) (k : ℕ) (h : ∀ w ∈ fs,w.length ≤ k) :
    (BeyondDS.tup fs).length ≤ fs.length*(2*k+2) := by
  rw [tup_length_fields]
  induction fs with
  | nil => simp
  | cons w fs ih =>
    have hW := h w (by simp)
    have hF := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [show (fs.length+1)*(2*k+2)=fs.length*(2*k+2)+(2*k+2) by ring]
    omega

private theorem memoWord_length_bound (m : Memo) (adr width : ℕ)
    (hAddress : ∀ item ∈ m,item.1.length ≤ adr)
    (hWidth : ∀ item ∈ m,item.2.length ≤ width) :
    (memoWord m).length ≤ m.length*(4*adr+4*width+10) := by
  unfold memoWord
  have hz : ∀ x ∈ m.map (fun kv => BeyondDS.tup [kv.1,kv.2]),
      x.length ≤ 2*adr+2*width+4 := by
    intro x hx
    obtain ⟨kv,hk,rfl⟩ := List.mem_map.mp hx
    rw [tup_length_fields]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have ha := hAddress kv hk
    have hw := hWidth kv hk
    omega
  simpa only [List.length_map,show 2*(2*adr+2*width+4)+2=4*adr+4*width+10 by omega] using
    tup_length_bound _ _ hz

def batchWordBound (context count adr width : ℕ) : ℕ :=
  2*context+2*adr+2*(count*(2*adr+2))+2*(count*(4*adr+4*width+10))+8

/-- A closed polynomial bound for the exact native collector state and its
output command. It suffices to preserve the count of pending plus read entries. -/
theorem batchMessage_within (finish : Str × Memo → Bool) (ctx : Str) (qs : List Str)
    (log : Memo) (context count adr width : ℕ)
    (hCtx : ctx.length ≤ context) (hCount : qs.length+log.length ≤ count)
    (hAddr : ∀ q ∈ qs,q.length ≤ adr) (hSeen : ∀ a ∈ log,a.1.length ≤ adr)
    (hReply : ∀ a ∈ log,a.2.length ≤ width) :
    withinBudget (batchWordBound context count adr width) (batchMessage finish ctx qs log) := by
  cases qs with
  | nil =>
    unfold withinBudget batchMessage
    simp only [List.length_nil,zero_le,true_and]
    change (emitFinish _).length ≤ _
    rw [emitFinish,tup_length_fields]
    simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,batchWordBound]
    omega
  | cons q qs =>
    have hQ := hAddr q (by simp)
    have hQs := tup_length_bound qs adr (fun a ha => hAddr a (List.mem_cons_of_mem _ ha))
    have hLog := memoWord_length_bound log adr width hSeen hReply
    have hqCount : qs.length ≤ count := by simp only [List.length_cons] at hCount; omega
    have hmCount : log.length ≤ count := by omega
    have hl₁ := hQs.trans (Nat.mul_le_mul_right (2*adr+2) hqCount)
    have hl₂ := hLog.trans (Nat.mul_le_mul_right (4*adr+4*width+10) hmCount)
    unfold withinBudget batchMessage
    constructor
    · change (batchPack ctx q qs log).length ≤ _
      rw [batchPack,tup_length_fields]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,batchWordBound]
      omega
    · change (emitQuery q).length ≤ _
      rw [emitQuery,tup_length_fields]
      simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Nat.add_zero,batchWordBound]
      omega

end PPSLattice.UniformPRF

end FILE_GarbBatchBounds

section FILE_GarbReplayCoinBudget

set_option autoImplicit false
set_option maxHeartbeats 4500000
open QAlgorithms.Complexity Polynomial

namespace PPSLattice.GarbRows

open UniformPRF

/-- There is enough room for all eight independent fields in the work clock. -/
theorem replayTapeWidths_le_workClock (A : RestrictedDec.Adversary) (n : ℕ) :
    (replayTapeWidths A n).sum ≤ replayWorkClock n (A.p.eval n) := by
  let p := A.p.eval n
  let G := cellCap p/4
  let b := p+G+2
  have hp : p+1 ≤ b := by dsimp [b]; omega
  have hg : G ≤ b := by dsimp [b]; omega
  have h1 : 1 ≤ b := by omega
  have heq : cellCap p = 4*G := by simp [G,cellCap]
  have hSize (m : ℕ) : m.size ≤ m := (Nat.size_le).2 Nat.lt_two_pow_self
  have hc : cellBits A n ≤ 4*b := by
    change (cellCap p).size ≤ _
    rw [heq]
    exact (hSize _).trans (Nat.mul_le_mul_left _ hg)
  have hw : wireSideBits A n ≤ 2*b := by
    change (2*(p+G)).size ≤ _
    apply (hSize _).trans
    exact Nat.mul_le_mul_left _ (by dsimp [b]; omega)
  have hPB : p ≤ b := by omega
  have hNonce := Nat.mul_le_mul_left n hPB
  have hSetup := Nat.mul_le_mul_left (2*n+1) hPB
  have hKeys := Nat.mul_le_mul_left (2*n+1) hg
  have hRows := Nat.mul_le_mul_left (4*(n+1)) hg
  have hBlock : p+1+(2*n+1)*G ≤ (2*n+2)*b := by
    calc
      p+1+(2*n+1)*G ≤ b+(2*n+1)*b := Nat.add_le_add hp hKeys
      _ = _ := by ring
  have hLocal : (p+1)*(p+1+(2*n+1)*G) ≤ (2*n+2)*b^2 :=
    (Nat.mul_le_mul hp hBlock).trans_eq (by ring)
  have hb2 : b ≤ b^2 := by simpa [pow_two] using Nat.mul_le_mul_left b h1
  have hb3 : b^2 ≤ b^3 := by
    rw [show b^3=b^2*b by ring]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (b^2) h1
  have mulB (k : ℕ) : k*b ≤ k*b^2 := Nat.mul_le_mul_left _ hb2
  have hTotal : (replayTapeWidths A n).sum ≤ 16*(n+2)*b^2 := by
    simp only [replayTapeWidths,List.sum_cons,List.sum_nil,add_zero]
    change p+(cellBits A n+(wireSideBits A n+(n*p+((2*n+1)*p+
      ((2*n+1)*G+(4*(n+1)*G+(p+1)*(p+1+(2*n+1)*G))))))) ≤ _
    nlinarith [mulB 4,mulB 2,mulB n,mulB (2*n+1),mulB (4*(n+1))]
  apply hTotal.trans
  change 16*(n+2)*b^2 ≤ 64*(n+2)*b^3
  exact Nat.mul_le_mul (Nat.mul_le_mul_right (n+2) (by decide)) hb3

theorem replayTuple_length_bound (fs : List Str) (w : ℕ) (h : ∀ z ∈ fs, z.length ≤ w) :
    (BeyondDS.tup fs).length ≤ fs.length*(2*w+2) := by
  rw [replayTuple_length]
  induction fs with
  | nil => simp
  | cons z zs ih =>
    have hz := h z (by simp)
    have hzs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem encNat_replay_length (n : ℕ) : (encNat n).length = n+1 := by simp [encNat]

private theorem nonceWords_collection_bound (nField r : Str) (p : ℕ) :
    (nonceWords nField p r).length ≤ p ∧
      ∀ w ∈ nonceWords nField p r, w.length ≤ BeyondDS.decNat nField := by
  constructor
  · simp [nonceWords,boundedRange]
  · intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact List.length_take_le _ _

private theorem padAddress_replay_length (nonce : Str) (i : ℕ) (row : Row) (port : Bool) :
    (padAddress nonce i row port).length = 2*(nonce.length+i)+14 := by
  change (BeyondDS.tup [nonce,encNat i,[row.1,row.2,port]]).length = _
  rw [replayTuple_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,encNat_replay_length,List.length_cons,List.length_nil]
  omega

private theorem batchRequests_collection_bound (clock : Str) (nonces : List Str) (G n p : ℕ)
    (hClock : G ≤ clock.length) (hNonce : nonces.length ≤ p)
    (hWidths : ∀ z ∈ nonces, z.length ≤ n) :
    (batchRequests clock nonces G).length ≤ 8*p*G ∧
      ∀ q ∈ batchRequests clock nonces G, q.length ≤ 2*(n+G)+14 := by
  constructor
  · rw [batchRequests_length _ _ _ hClock]
    exact (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right G hNonce)).trans_eq (by ring)
  · rw [batchRequests_exact _ _ _ hClock]
    intro q hq
    obtain ⟨⟨nonce,i,r,port⟩,hMem,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hn,hr⟩ := List.mem_product.mp hMem
    obtain ⟨hi,_⟩ := List.mem_product.mp hr
    have hN := hWidths _ hn
    have hI := List.mem_range.mp hi
    change (padAddress nonce i r port).length ≤ _
    rw [padAddress_replay_length]
    omega

theorem prepareReplay_collection_request_bounds (A : RestrictedDec.Adversary) (fresh : Bool)
    (n : ℕ) (r : Str) (hTape : replayWorkClock n (A.p.eval n) ≤ r.length) :
    let p := A.p.eval n
    let G := cellCap p/4
    let qs := (prepareReplay A fresh (encNat n,r)).2
    qs.length ≤ 8*p*G ∧ ∀ q ∈ qs, q.length ≤ 2*(n+G)+14 := by
  let p := A.p.eval n
  let G := cellCap p/4
  let b := p+G+2
  have hClock : (r.take (64*(n+2)*b*b*b)).length = replayWorkClock n p := by
    rw [List.length_take,show 64*(n+2)*b*b*b = replayWorkClock n p by unfold b G replayWorkClock; ring]
    exact Nat.min_eq_left hTape
  have hG : G ≤ replayWorkClock n p := by
    change G ≤ 64*(n+2)*b^3
    have h1 : 1 ≤ b := by dsimp [b]; omega
    have hB : G ≤ b := by dsimp [b]; omega
    have hb : b ≤ b^3 := by
      calc
        b = b*1*1 := by simp
        _ ≤ b*b*b := Nat.mul_le_mul (Nat.mul_le_mul_left b h1) h1
        _ = _ := by ring
    exact hB.trans (hb.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  unfold prepareReplay
  simp only [BeyondDS.decNat_encNat_checked]
  split
  · apply batchRequests_collection_bound
    · exact hG.trans_eq hClock.symm
    · exact (nonceWords_collection_bound _ _ _).1
    · simpa only [BeyondDS.decNat_encNat_checked] using (nonceWords_collection_bound (encNat n) _ p).2
  · simp

end PPSLattice.GarbRows

end FILE_GarbReplayCoinBudget

section FILE_GarbReplayCollection

set_option autoImplicit false
set_option maxHeartbeats 5500000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

def replayCollectionFieldCap (n p : ℕ) : ℕ :=
  replayWorkClock n p + n+p+4*(p+cellCap p/4)+8 + p*(2*n+2)+2*(n+p+3)+10

def replayCollectionContextCap (n p : ℕ) : ℕ := 38*replayCollectionFieldCap n p+38

private theorem encNat_collection_length (n : ℕ) : (encNat n).length = n+1 := by simp [encNat]

private theorem decBin_collection_length (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length+1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem bitSlot_collection_bound (r : Str) (p G offset : ℕ) :
    decBin (tapeSlice r offset (2*(p+G)).size)/2 + 1 ≤ 4*(p+G)+3 := by
  let w := tapeSlice r offset (2*(p+G)).size
  have hLen : w.length ≤ (2*(p+G)).size := List.length_take_le _ _
  have h := (decBin_collection_length w).trans_le ((Nat.pow_le_pow_right (by decide) hLen).trans
    (HILLBridge.two_pow_size_le (2*(p+G))))
  change decBin w/2+1 ≤ 4*(p+G)+3
  omega

/-- All nineteen framed fields fit a fixed polynomial independently of the outer
collector's full fair coin budget or the actual values on that tape. -/
theorem prepareReplay_collection_context_bound (A : RestrictedDec.Adversary) (fresh : Bool)
    (n : ℕ) (r : Str) :
    (prepareReplay A fresh (encNat n,r)).1.length ≤ replayCollectionContextCap n (A.p.eval n) := by
  let p := A.p.eval n
  let G := cellCap p/4
  let ce := (cellCap p).size
  let we := (2*(p+G)).size
  let poolOffset := p+ce+we
  let setupOffset := poolOffset+n*p
  let keysOffset := setupOffset+(2*n+1)*p
  let rowOffset := keysOffset+(2*n+1)*G
  let localOffset := rowOffset+4*(n+1)*G
  let block := p+1+(2*n+1)*G
  let cap := replayCollectionFieldCap n p
  let b := p+G+2
  let sz := replayWorkClock n p
  let bucket := decBin (tapeSlice r (p+ce) we)/2
  let pool := nonceWords (encNat n) p (tapeSlice r poolOffset (n*p))
  let a := prepareAnnouncement A (encNat n,r)
  have hs := replayTapeWidths_le_workClock A n
  simp only [replayTapeWidths,cellBits,wireSideBits,List.sum_cons,List.sum_nil,add_zero] at hs
  change p+(ce+(we+(n*p+((2*n+1)*p+((2*n+1)*G+(4*(n+1)*G+(p+1)*block)))))) ≤ sz at hs
  have hANN := prepareAnnouncement_bounds A n r
  change a.1.length ≤ p ∧ a.2.1.length ≤ p+1 ∧ a.2.2.length ≤ p+1 at hANN
  obtain ⟨hState,hSize,hWidth⟩ := hANN
  have hPool : (BeyondDS.tup pool).length ≤ p*(2*n+2) := by
    have hPL : pool.length ≤ p := by simp [pool,nonceWords,boundedRange]
    apply (replayTuple_length_bound pool n ?_).trans (Nat.mul_le_mul_right _ hPL)
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    rw [BeyondDS.decNat_encNat_checked]
    exact List.length_take_le _ _
  have hFrame : (replayFrame (encNat 0) (encNat 0) [] a.1 (encNat n)).length ≤ 2*(n+p+3)+10 := by
    rw [replayFrame_length]
    simp only [encNat_collection_length,List.length_nil]
    omega
  have hGuess : bucket+1 ≤ 4*(p+G)+3 := bitSlot_collection_bound _ _ _ _
  have hClock : 64*(n+2)*b*b*b = sz := by unfold sz replayWorkClock b G; ring
  have hBlock : block ≤ (p+1)*block := Nat.le_mul_of_pos_left _ (by omega)
  have hTap (off width : ℕ) : (tapeSlice r off width).length ≤ width := List.length_take_le _ _
  unfold prepareReplay
  simp only [BeyondDS.decNat_encNat_checked]
  apply (replayTuple_length_bound _ cap ?_).trans
  · simp only [List.length_cons,List.length_nil]
    unfold replayCollectionContextCap
    change 19*(2*cap+2) ≤ 38*cap+38
    omega
  · intro z hz
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hh := encNat_collection_length n
      change (encNat n).length ≤ cap
      dsimp only [cap,replayCollectionFieldCap]
      omega
    · have hh : (boundedReplicate r p true).length ≤ p := by simp [boundedReplicate]
      simp only [List.length_append,List.length_cons,List.length_nil]
      change (boundedReplicate r p true).length+1 ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · change a.2.1.length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · change a.2.2.length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh : (boundedReplicate r bucket true).length ≤ bucket := by simp [boundedReplicate]
      simp only [List.length_append,List.length_cons,List.length_nil]
      change (boundedReplicate r bucket true).length+1 ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · simp only [List.length_cons,List.length_nil]
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · change (BeyondDS.tup pool).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap setupOffset ((2*n+1)*p)
      change (tapeSlice r setupOffset ((2*n+1)*p)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap keysOffset ((2*n+1)*G)
      change (tapeSlice r keysOffset ((2*n+1)*G)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap rowOffset (4*(n+1)*G)
      change (tapeSlice r rowOffset (4*(n+1)*G)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap p ce
      change (tapeSlice r p ce).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · simp only [List.length_cons,List.length_nil]
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · exact Nat.zero_le _
    · have hh := List.length_take_le (64*(n+2)*b*b*b) r
      change (r.take (64*(n+2)*b*b*b)).length ≤ cap
      rw [hClock] at hh ⊢
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := List.length_take_le (p+1) r
      change (r.take (p+1)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · change (replayFrame (encNat 0) (encNat 0) [] a.1 (encNat n)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := hTap localOffset ((p+1)*block)
      change (tapeSlice r localOffset ((p+1)*block)).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · have hh := List.length_take_le block r
      change (r.take block).length ≤ cap
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega
    · simp only [List.length_cons,List.length_nil]
      change _ ≤ sz+n+p+4*(p+G)+8+p*(2*n+2)+2*(n+p+3)+10
      omega

end PPSLattice.GarbRows

end FILE_GarbReplayCollection

section FILE_GarbReplayCollectorTransitions

set_option autoImplicit false
set_option maxHeartbeats 3600000
open Polynomial QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open UniformPRF

def replayCollectionCount (p : ℕ) : ℕ := 8*p*(cellCap p/4)

def replayCollectionAddress (n p : ℕ) : ℕ := 2*(n+cellCap p/4)+14

def replayCollectionWordCap (n p : ℕ) : ℕ :=
  batchWordBound (replayCollectionContextCap n p) (replayCollectionCount p)
    (replayCollectionAddress n p) (n+1)

theorem replayCollectionBudget_eval (A : RestrictedDec.Adversary) (n : ℕ) :
    let p := A.p.eval n
    (replayCollectionBudget A).eval n =
      replayWorkClock n p+replayCollectionCount p+1+replayCollectionWordCap n p := by
  simp [replayCollectionBudget,replayCollectionWordCap,replayCollectionContextCap,
    replayCollectionFieldCap,replayCollectionCount,replayCollectionAddress,replayWorkClock,cellCap,batchWordBound]

theorem replayCollectionBudget_workClock (A : RestrictedDec.Adversary) (n : ℕ) :
    replayWorkClock n (A.p.eval n) ≤ (replayCollectionBudget A).eval n := by
  rw [replayCollectionBudget_eval]
  omega

theorem replayCollectionBudget_fuel (A : RestrictedDec.Adversary) (n : ℕ) :
    replayCollectionCount (A.p.eval n)+1 ≤ (replayCollectionBudget A).eval n := by
  rw [replayCollectionBudget_eval]
  omega

private theorem collectionWordCap_le_budget (A : RestrictedDec.Adversary) (n : ℕ) :
    replayCollectionWordCap n (A.p.eval n) ≤ (replayCollectionBudget A).eval n := by
  rw [replayCollectionBudget_eval]
  omega

structure ReplayCollectionInvariant (n p : ℕ) (ctx q : Str) (qs : List Str) (log : Memo) : Prop where
  ctxBound : ctx.length ≤ replayCollectionContextCap n p
  countBound : qs.length + log.length + 1 ≤ replayCollectionCount p
  queryBound : q.length ≤ replayCollectionAddress n p
  pendingBound : ∀ w ∈ qs, w.length ≤ replayCollectionAddress n p
  addressBound : ∀ w ∈ log, w.1.length ≤ replayCollectionAddress n p
  replyBound : ∀ w ∈ log, w.2.length ≤ n+1

private theorem prepareReplay_support_stats (A : RestrictedDec.Adversary) (fresh : Bool) (n : ℕ)
    (f : BatchFrame) (hf : f ∈ (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n).support) :
    let p := A.p.eval n
    f.context.length ≤ replayCollectionContextCap n p ∧ f.requests.length ≤ replayCollectionCount p ∧
      ∀ q ∈ f.requests, q.length ≤ replayCollectionAddress n p := by
  rw [prepareLaw] at hf
  obtain ⟨coins,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
  have ht : replayWorkClock n (A.p.eval n) ≤ (List.ofFn coins).length := by
    simpa only [List.length_ofFn] using replayCollectionBudget_workClock A n
  exact ⟨prepareReplay_collection_context_bound A fresh n _,prepareReplay_collection_request_bounds A fresh n _ ht⟩

theorem prepareReplay_collection_fuel (A : RestrictedDec.Adversary) (fresh : Bool) (n : ℕ)
    (f : BatchFrame) (hf : f ∈ (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n).support) :
    f.requests.length+1 ≤ (replayCollectionBudget A).eval n := by
  exact (Nat.succ_le_succ (prepareReplay_support_stats A fresh n f hf).2.1).trans
    (replayCollectionBudget_fuel A n)

private theorem collection_within (A : RestrictedDec.Adversary) (n : ℕ)
    (finish : Str × Memo → Bool) (ctx : Str) (qs : List Str) (log : Memo)
    (hCtx : ctx.length ≤ replayCollectionContextCap n (A.p.eval n))
    (hCount : qs.length+log.length ≤ replayCollectionCount (A.p.eval n))
    (hAddr : ∀ w ∈ qs, w.length ≤ replayCollectionAddress n (A.p.eval n))
    (hSeen : ∀ w ∈ log, w.1.length ≤ replayCollectionAddress n (A.p.eval n))
    (hReply : ∀ w ∈ log, w.2.length ≤ n+1) :
    withinBudget ((replayCollectionBudget A).eval n) (batchMessage finish ctx qs log) := by
  obtain ⟨h1,h2⟩ := batchMessage_within finish ctx qs log _ _ _ _ hCtx hCount hAddr hSeen hReply
  exact ⟨h1.trans (collectionWordCap_le_budget A n),h2.trans (collectionWordCap_le_budget A n)⟩

theorem prepareReplay_batchTransitions (A : RestrictedDec.Adversary) (fresh : Bool)
    (finish : Str × Memo → Bool) (n : ℕ) :
    BatchTransitions (batchAdversary (prepareReplay A fresh) finish (replayCollectionBudget A))
      n (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n) batchPack
      (fun ctx m => finish (ctx,m)) (ReplayCollectionInvariant n (A.p.eval n)) := by
  let good := ReplayCollectionInvariant n (A.p.eval n)
  apply batchAdversary_transitions _ _ _ _ good
  · intro f hf
    obtain ⟨hc,hq,hw⟩ := prepareReplay_support_stats A fresh n f hf
    exact collection_within A n finish f.context f.requests [] hc (by simpa using hq) hw
      (by simp) (by simp)
  · intro ctx q qs log reply hGood hLen
    change ReplayCollectionInvariant n (A.p.eval n) ctx q qs log at hGood
    apply collection_within A n finish ctx qs ((q,reply)::log) hGood.ctxBound
    · simpa only [List.length_cons,add_assoc] using hGood.countBound
    · exact hGood.pendingBound
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hGood.queryBound
      · exact hGood.addressBound w hw
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hLen.le
      · exact hGood.replyBound w hw
  · intro f hf q qs hq
    obtain ⟨hc,hCount,hAddr⟩ := prepareReplay_support_stats A fresh n f hf
    rw [hq] at hCount hAddr
    refine ⟨hc,?_,hAddr q (by simp),fun w hw => hAddr w (List.mem_cons_of_mem _ hw),by simp,by simp⟩
    simpa using hCount
  · intro ctx q q' qs log reply hGood hLen
    change ReplayCollectionInvariant n (A.p.eval n) ctx q (q'::qs) log at hGood
    refine ⟨hGood.ctxBound,?_,hGood.pendingBound q' (by simp),
      fun w hw => hGood.pendingBound w (List.mem_cons_of_mem _ hw),?_,?_⟩
    · simpa only [List.length_cons,add_assoc,add_comm 1] using hGood.countBound
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hGood.queryBound
      · exact hGood.addressBound w hw
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hLen.le
      · exact hGood.replyBound w hw

/-- The uniform oracle experiment makes exactly the prepared finite batch
and then applies the supplied native finish procedure. -/
theorem prepareReplay_oracleRun (A : RestrictedDec.Adversary) (fresh : Bool)
    (finish : Str × Memo → Bool) (n : ℕ) (step : Memo → Str → PMF (Memo × Str))
    (hStep : SizedResponse n step) :
    oracleRun (batchAdversary (prepareReplay A fresh) finish (replayCollectionBudget A))
      n step ((replayCollectionBudget A).eval n+1) [] [] [] =
    (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n).bind
      fun frame => (collectWithMemo step frame.requests [] []).map (fun memo => finish (frame.context,memo)) := by
  apply oracleRun_batch _ _ _ hStep _ _ _ _ (prepareReplay_batchTransitions A fresh finish n)
  intro frame hf
  exact (Nat.le_succ _).trans (prepareReplay_collection_fuel A fresh n frame hf)

theorem prepareReplay_batchLaw_uniformTape (A : RestrictedDec.Adversary) (fresh : Bool) (n : ℕ) :
    prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n =
      (AvgPHETH.uniformDist ((replayCollectionBudget A).eval n)).map fun r =>
        let b := prepareReplay A fresh (encNat n,r)
        (⟨b.1,b.2⟩ : BatchFrame) := by
  rw [prepareLaw,AvgPHETH.uniformDist,PMF.map_comp]
  rfl

theorem prepareReplay_idealGame (A : RestrictedDec.Adversary) (fresh : Bool)
    (finish : Str × Memo → Bool) (n : ℕ) :
    idealGame (batchAdversary (prepareReplay A fresh) finish (replayCollectionBudget A)) n =
      (prepareLaw (prepareReplay A fresh) (replayCollectionBudget A) n).bind
        fun f => (collectWithMemo (randomResponse n) f.requests [] []).map (fun m => finish (f.context,m)) := by
  exact prepareReplay_oracleRun A fresh finish n _ (sizedResponse_ideal n)

end PPSLattice.GarbRows

end FILE_GarbReplayCollectorTransitions

section FILE_GarbReplayClockCongruence

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

theorem boundedReplicate_clock_congr {clock clock' : Str} (h : clock.length = clock'.length)
    (n : ℕ) (b : Bool) :
    boundedReplicate clock n b = boundedReplicate clock' n b := by
  simp only [boundedReplicate,List.map_const',List.length_take,h]

namespace FixedTopology

theorem nativePlan_clock_congr {clock clock' : Str} (h : clock.length = clock'.length)
    (ell s : ℕ) (gs : List (ℕ × ℕ)) (outs : List ℕ) :
    nativePlan clock ell s gs outs = nativePlan clock' ell s gs outs := by
  simp only [nativePlan,nativeSlots,boundedRange,h]

end FixedTopology

namespace GarbRows

open UniformPRF ReactiveTape

theorem nativeHybridBits_clock_congr (M : Str → Str) (ctx : OracleContext)
    (clear rows : Str) (cut : ℕ) {clock clock' : Str} (h : clock.length = clock'.length)
    (gates : List FixedTopology.GateCode) (outs : List ℕ) :
    nativeHybridBits M (ctx,clear,rows,cut,clock) gates outs =
      nativeHybridBits M (ctx,clear,rows,cut,clock') gates outs := by
  have hTable : nativeHybridTableWord M (ctx,clear,rows,cut,clock) =
      nativeHybridTableWord M (ctx,clear,rows,cut,clock') := by
    funext i g
    unfold nativeHybridTableWord
    congr 1
    funext r
    unfold nativeHybridRow
    dsimp only
    rw [boundedReplicate_clock_congr h]
  unfold nativeHybridBits nativeHybridPayload
  rw [hTable]

/-- Only the work clock value and unused context-tail fields may differ. -/
structure ReplayClockAgreement (left right : Str) : Prop where
  fields : ∀ i < 13, replayField left i = replayField right i
  clock : (replayField left 13).length = (replayField right 13).length

theorem ReplayClockAgreement.plan {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) :
    requestPlan (left,frame,coins,body) = requestPlan (right,frame,coins,body) := by
  unfold requestPlan
  rw [h.fields 3 (by decide),h.fields 2 (by decide)]
  exact FixedTopology.nativePlan_clock_congr h.clock _ _ _ _

theorem ReplayClockAgreement.base {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) (challenge : Bool) :
    requestBase (left,frame,coins,body) challenge = requestBase (right,frame,coins,body) challenge := by
  unfold requestBase requestNonce
  rw [h.fields 1 (by decide),h.fields 0 (by decide),h.fields 7 (by decide),
    h.fields 8 (by decide),h.fields 3 (by decide),h.fields 6 (by decide)]

theorem ReplayClockAgreement.oracle {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) (challenge : Bool) :
    requestOracle (left,frame,coins,body) challenge =
      requestOracle (right,frame,coins,body) challenge := by
  unfold requestOracle
  rw [h.base frame coins body challenge,h.fields 4 (by decide),h.fields 5 (by decide),
    h.plan frame coins body,h.fields 12 (by decide)]

theorem ReplayClockAgreement.clear {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) (challenge : Bool) :
    requestClear (left,frame,coins,body) challenge =
      requestClear (right,frame,coins,body) challenge := by
  unfold requestClear
  rw [h.plan frame coins body,h.fields 3 (by decide),boundedReplicate_clock_congr h.clock]

theorem ReplayClockAgreement.render {left right : Str} (h : ReplayClockAgreement left right)
    (M : Str → Str) (frame coins body : Str) (challenge : Bool) :
    renderRequest M (left,frame,coins,body) challenge =
      renderRequest M (right,frame,coins,body) challenge := by
  unfold renderRequest requestJob requestCut
  rw [h.plan frame coins body,h.oracle frame coins body challenge,h.clear frame coins body challenge,
    h.fields 9 (by decide),h.fields 10 (by decide),h.fields 11 (by decide)]
  exact nativeHybridBits_clock_congr M _ _ _ _ h.clock _ _

theorem ReplayClockAgreement.target {left right : Str} (h : ReplayClockAgreement left right)
    (frame coins body : Str) :
    checkTarget (left,frame,coins,body) = checkTarget (right,frame,coins,body) := by
  unfold checkTarget requestCut
  rw [h.plan frame coins body,h.base frame coins body true,h.clear frame coins body true,
    h.oracle frame coins body true,h.fields 10 (by decide)]

theorem replayStep_clock_congr (machine M : Str → Str) {left right : Str}
    (h : ReplayClockAgreement left right) (frame coins : Str) :
    localReplayStep machine (actualReplies M) (left,frame,coins) =
      localReplayStep machine (actualReplies M) (right,frame,coins) := by
  have hClass := classifyLocalReplay_congr_context machine left right frame coins
    (fun i hi => h.fields i (by omega))
  rw [← interpret_classifyLocalReplay,← interpret_classifyLocalReplay,← hClass]
  cases classifyLocalReplay machine left frame coins with
  | noReply result => rfl
  | input body resume =>
    apply congrArg resume
    change requestInputWord (left,frame,coins,body) = requestInputWord (right,frame,coins,body)
    unfold requestInputWord
    rw [h.fields 0 (by decide),h.fields 2 (by decide),h.fields 3 (by decide),h.fields 7 (by decide)]
  | aux body resume => exact congrArg resume (h.render M frame coins body false)
  | challenge body resume =>
    apply congrArg resume
    change (if checkTarget (left,frame,coins,body) then
      (true,renderRequest M (left,frame,coins,body) true) else (false,[])) = _
    rw [h.target frame coins body,h.render M frame coins body true]
    rfl

end GarbRows
end PPSLattice

end FILE_GarbReplayClockCongruence

section FILE_GarbReplayTapeNormalized

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 3400000

namespace PPSLattice.GarbRows

private def tapeClock (w : Str) : Str := List.replicate w.length false

/-- Erase the values of the three clock-only fields, preserving lengths and
leaving the other context fields and the oracle request list unchanged. -/
def normalizeReplayClocks (p : Str × List Str) : Str × List Str :=
  (BeyondDS.tup ((BeyondDS.untup p.1).mapIdx fun i w =>
    if i=13 ∨ i=14 ∨ i=17 then tapeClock w else w),p.2)

private theorem boundedUnary_fromLength (raw : Str) (k : ℕ) :
    boundedReplicate raw k true ++ [false] = encNat (min k raw.length) := by
  simp [boundedReplicate,List.map_const',encNat]

/-- Query preparation relies on the layout clock's length alone. -/
theorem batchRequests_congr_clock_length (clock other : Str) (nonces : List Str) (gates : ℕ)
    (h : clock.length = other.length) : batchRequests clock nonces gates = batchRequests other nonces gates := by
  unfold batchRequests
  simp only [boundedRange,boundedUnary_fromLength,h]

/-- The deterministic prelude on eight independent fields. All three replay
clocks are explicit functions of the public tape length. -/
def prepareReplayFromParts (A : RestrictedDec.Adversary) (fresh : Bool) (nField : Str)
    (total : ℕ) (fields : ReplayTapeParts) : Str × List Str :=
  let n := BeyondDS.decNat nField
  let p := A.p.eval n
  let G := cellCap p/4
  let b := p+G+2
  let clockLen := 64*(n+2)*b*b*b
  let block := p+1+(2*n+1)*G
  let clock := List.replicate (min clockLen total) false
  let fuel := List.replicate (min (p+1) total) false
  let blockClock := List.replicate (min block total) false
  let guess := decBin fields.slotGuess
  let side := decide (guess%2=1)
  let pool := nonceWords nField p fields.nonceTape
  let a := prepareAnnouncement A (nField,fields.announcement)
  let ready := decide (1 ≤ n) && decide (1 ≤ BeyondDS.decNat a.2.1) &&
    decide (1 ≤ BeyondDS.decNat a.2.2) && wireNodup pool
  let initial := replayFrame (encNat 0) (encNat 0) [] a.1 nField
  let context := BeyondDS.tup [nField,encNat (min p total),a.2.1,a.2.2,encNat (min (guess/2) total),
    [side],BeyondDS.tup pool,fields.setupTape,fields.keyTape,fields.rowTape,fields.cellGuess,[fresh],[],clock,
    fuel,initial,fields.localTape,blockClock,[ready]]
  (context,if ready then batchRequests clock pool G else [])

/-- Pointwise agreement with the original `prepareReplay` after erasing the
unused clock bits. This also keeps the original clipping behavior on short tapes. -/
theorem prepareReplay_normalized_exact (A : RestrictedDec.Adversary) (fresh : Bool) (nField raw : Str) :
    normalizeReplayClocks (prepareReplay A fresh (nField,raw)) =
      prepareReplayFromParts A fresh nField raw.length (splitReplayTape A (BeyondDS.decNat nField) raw) := by
  rw [splitReplayTape_offsets]
  unfold prepareReplay prepareReplayFromParts normalizeReplayClocks
  dsimp only
  simp only [cellBits,wireSideBits,tapeSlice,
    prepareAnnouncement_take_prefix,boundedUnary_fromLength,BeyondDS.untup_tup_checked,
    List.mapIdx_cons,List.mapIdx_nil,tapeClock,List.length_take]
  -- Only the separately returned request list still mentions the old work clock.
  congr 2
  apply batchRequests_congr_clock_length
  simp

private theorem prepare_map_congr_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  rw [PMF.map_apply,PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

/-- Exact law of the normalized original prelude with a fair tape. The eight
records are independently sampled and no unused suffix bits enter the law. -/
theorem prepareReplay_normalized_law (A : RestrictedDec.Adversary) (fresh : Bool) (nField : Str)
    (total : ℕ) (h : (replayTapeWidths A (BeyondDS.decNat nField)).sum ≤ total) :
    (AvgPHETH.uniformDist total).map (fun raw => normalizeReplayClocks (prepareReplay A fresh (nField,raw))) =
      (replayTapeProduct A (BeyondDS.decNat nField)).map (prepareReplayFromParts A fresh nField total) := by
  rw [← splitReplayTape_law _ _ _ h,PMF.map_comp]
  apply prepare_map_congr_support
  intro raw hRaw
  rw [prepareReplay_normalized_exact,uniformDist_support_length total hRaw]
  rfl

end PPSLattice.GarbRows

end FILE_GarbReplayTapeNormalized

section FILE_GarbReplayClockRun

set_option autoImplicit false
set_option maxHeartbeats 2300000
open QAlgorithms.Complexity

namespace PPSLattice.ReactiveTape

/-- A unary fuel element is a tick whose bit is never read. The other
clocks specify only a response cap and a fixed coin consumption length. -/
theorem run_length_clocks (f : Step) (ctx ctx' clock clock' block block' fuel fuel' : Str)
    (frame : Frame) (coins : Str)
    (hRun : ∀ w r, f (ctx,w,r) = f (ctx',w,r))
    (hClock : clock.length = clock'.length) (hBlock : block.length = block'.length)
    (hFuel : fuel.length = fuel'.length) :
    run f (fuel,((ctx,clock,block),frame,coins)) =
      run f (fuel',((ctx',clock',block'),frame,coins)) := by
  induction fuel generalizing fuel' frame coins with
  | nil =>
    cases fuel' with
    | nil => rfl
    | cons b bs => simp at hFuel
  | cons b bs ih =>
    cases fuel' with
    | nil => simp at hFuel
    | cons b' bs' =>
      let next := if frame.1 then frame else f (ctx',frame.2.2,coins.take block'.length)
      have hL : step f (((ctx,clock,block),frame,coins),b) =
          ((ctx,clock,block),(next.1,next.2.1,next.2.2.take clock'.length),coins.drop block'.length) := by
        unfold step next
        simp only [hClock,hBlock,hRun]
      have hR : step f (((ctx',clock',block'),frame,coins),b') =
          ((ctx',clock',block'),(next.1,next.2.1,next.2.2.take clock'.length),coins.drop block'.length) :=
        rfl
      have hLen : bs.length = bs'.length := by simpa only [List.length_cons,Nat.succ.injEq] using hFuel
      change run f (bs,step f (((ctx,clock,block),frame,coins),b)) =
        run f (bs',step f (((ctx',clock',block'),frame,coins),b'))
      rw [hL,hR]
      exact ih _ _ _ hLen

end PPSLattice.ReactiveTape

namespace PPSLattice.GarbRows

open UniformPRF ReactiveTape

private def normFields (fs : List Str) : List Str :=
  fs.mapIdx fun i w => if i=13 ∨ i=14 ∨ i=17 then List.replicate w.length false else w

private theorem normFields_get (fs : List Str) (i : ℕ) :
    (normFields fs).getD i [] =
      if i=13 ∨ i=14 ∨ i=17 then List.replicate (fs.getD i []).length false else fs.getD i [] := by
  simp only [normFields,List.getD_eq_getElem?_getD,List.getElem?_mapIdx]
  cases fs[i]? <;> split <;> rfl

private theorem normFields_get_same (fs : List Str) (i : ℕ)
    (h₁₃ : i ≠ 13) (h₁₄ : i ≠ 14) (h₁₇ : i ≠ 17) :
    (normFields fs).getD i [] = fs.getD i [] := by
  simp only [normFields_get,h₁₃,h₁₄,h₁₇,or_self,if_false]

private theorem normFields_get_length (fs : List Str) (i : ℕ) :
    ((normFields fs).getD i []).length = (fs.getD i []).length := by
  rw [normFields_get]
  split
  · simp only [List.length_replicate]
  · rfl

private def insertReplayMemo (fs : List Str) (memo : Memo) : Str :=
  BeyondDS.tup (fs.take 12 ++ [memoWord memo] ++ fs.drop 13)

private theorem insertReplayMemo_before (fs : List Str) (memo : Memo) (i : ℕ)
    (hSize : 12 ≤ fs.length) (hi : i < 12) :
    replayField (insertReplayMemo fs memo) i = fs.getD i [] := by
  have hTake : (fs.take 12).length = 12 := by simp [List.length_take,Nat.min_eq_left hSize]
  simp only [insertReplayMemo,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.append_assoc,List.getElem?_append_left (by rw [hTake]; exact hi),List.getElem?_take]
  simp only [hi,if_true]

private theorem insertReplayMemo_after (fs : List Str) (memo : Memo) (i : ℕ)
    (hSize : 12 ≤ fs.length) (hi : 13 ≤ i) :
    replayField (insertReplayMemo fs memo) i = fs.getD i [] := by
  have hTake : (fs.take 12 ++ [memoWord memo]).length = 13 := by
    simp [List.length_take,Nat.min_eq_left hSize]
  simp only [insertReplayMemo,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [hTake]; exact hi),hTake,List.getElem?_drop]
  rw [show 13+(i-13)=i by omega]

private theorem insertReplayMemo_own (fs : List Str) (memo : Memo) (hSize : 12 ≤ fs.length) :
    replayField (insertReplayMemo fs memo) 12 = memoWord memo := by
  have hTake : (fs.take 12).length = 12 := by simp [List.length_take,Nat.min_eq_left hSize]
  simp only [insertReplayMemo,replayField,BeyondDS.untup_tup_checked,List.getD_eq_getElem?_getD]
  rw [List.append_assoc,List.getElem?_append_right (by rw [hTake]),hTake]
  rfl

private theorem insertReplayMemo_clock_agree (fs : List Str) (memo : Memo)
    (hSize : 12 ≤ fs.length) :
    ReplayClockAgreement (insertReplayMemo fs memo) (insertReplayMemo (normFields fs) memo) := by
  have hNormLen : 12 ≤ (normFields fs).length := by simpa only [normFields,List.length_mapIdx] using hSize
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases hit : i = 12
    · subst i
      rw [insertReplayMemo_own fs memo hSize,insertReplayMemo_own (normFields fs) memo hNormLen]
    · have hBefore : i < 12 := by omega
      rw [insertReplayMemo_before fs memo i hSize hBefore,
        insertReplayMemo_before (normFields fs) memo i hNormLen hBefore,
        normFields_get_same fs i (by omega) (by omega) (by omega)]
  · rw [insertReplayMemo_after fs memo 13 hSize le_rfl,
      insertReplayMemo_after (normFields fs) memo 13 hNormLen le_rfl,normFields_get_length]

/-- The native replay ignores every clock bit discarded by normalization, even
on a short tape or a malformed prepared context. -/
theorem straightReplay_normalizeReplayClocks (machine M : Str → Str) (wire : Str)
    (requests : List Str) (memo : Memo) :
    straightReplay machine M ((normalizeReplayClocks (wire,requests)).1,memo) =
      straightReplay machine M (wire,memo) := by
  let fs := BeyondDS.untup wire
  let gs := normFields fs
  change straightReplay machine M (BeyondDS.tup gs,memo) = _
  unfold straightReplay
  simp only [BeyondDS.untup_tup_checked]
  change ((gs.getD 18 []).head?.getD false && run (localReplayStep machine (actualReplies M))
      (gs.getD 14 [],((insertReplayMemo gs memo,gs.getD 13 [],gs.getD 17 []),
        (false,false,gs.getD 15 []),gs.getD 16 []))) =
    ((fs.getD 18 []).head?.getD false && run (localReplayStep machine (actualReplies M))
      (fs.getD 14 [],((insertReplayMemo fs memo,fs.getD 13 [],fs.getD 17 []),
        (false,false,fs.getD 15 []),fs.getD 16 [])))
  have hNon (i : ℕ) (h₁₃ : i ≠ 13) (h₁₄ : i ≠ 14) (h₁₇ : i ≠ 17) :
      gs.getD i [] = fs.getD i [] := normFields_get_same fs i h₁₃ h₁₄ h₁₇
  rw [hNon 18 (by decide) (by decide) (by decide),
    hNon 15 (by decide) (by decide) (by decide),hNon 16 (by decide) (by decide) (by decide)]
  generalize hr : (fs.getD 18 []).head?.getD false = ready
  cases ready with
  | false => rfl
  | true =>
    have hSize : 12 ≤ fs.length := by
      by_contra hh
      have hOutside : ¬18 < fs.length := by omega
      rw [List.getD_eq_default fs [] (Nat.le_of_not_gt hOutside)] at hr
      contradiction
    change run (localReplayStep machine (actualReplies M)) _ =
      run (localReplayStep machine (actualReplies M)) _
    symm
    apply run_length_clocks
    · exact replayStep_clock_congr machine M (insertReplayMemo_clock_agree fs memo hSize)
    · exact (normFields_get_length fs 13).symm
    · exact (normFields_get_length fs 17).symm
    · exact (normFields_get_length fs 14).symm

end PPSLattice.GarbRows

end FILE_GarbReplayClockRun

section FILE_GarbIdealPrelude

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice.GarbRows

open UniformPRF

/-- Positive-width nonce words on a supported tape form one typed block per
activation. The ready test then gives injectivity of the whole reservoir. -/
theorem supportedNonceWords_indexed (n k : ℕ) (hn : 1 ≤ n) (raw : Str)
    (h : raw.length = n*k) :
    ∃ nonces : Fin k → Label n,
      nonceWords (encNat n) k raw = List.ofFn (fun i => List.ofFn (nonces i)) := by
  have hk : k ≤ raw.length := by rw [h]; exact Nat.le_mul_of_pos_left k hn
  let nword (j : ℕ) := (raw.drop (n*j)).take n
  let nonces (i : Fin k) := readLabel n (nword i.val)
  have hLength (i : ℕ) (hi : i < k) : (nword i).length = n := by
    have he : n*i+n ≤ n*k := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left n (Nat.succ_le_of_lt hi)
    simp only [nword,List.length_take,List.length_drop,h]
    omega
  have hword (i : Fin k) : List.ofFn (nonces i) = nword i.val := by
    symm
    apply List.ext_getElem
    · simp only [List.length_ofFn,hLength i.val i.isLt]
    · intro j hj _
      simp only [List.getElem_ofFn,nonces,readLabel,List.getD_eq_getElem _ _ hj]
  refine ⟨nonces,?_⟩
  rw [nonceWords_of_length _ _ _ hk]
  apply List.ext_getElem
  · simp
  · intro j hj _
    have hjk : j < k := by simpa only [List.length_map,List.length_range] using hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,hword (⟨j,hjk⟩ : Fin k)]
    rfl

theorem indexedNonces_injective_of_ready {n k : ℕ} (N : Fin k → Label n)
    (h : wireNodup (List.ofFn (fun i => List.ofFn (N i))) = true) :
    Function.Injective N := by
  have hWords := List.nodup_ofFn.mp ((wireNodup_eq _).mp h)
  intro i j he
  exact hWords (congrArg List.ofFn he)

noncomputable def normalizedIdealObserver (A : RestrictedDec.Adversary) (F : PRFFamily)
    (fresh : Bool) (n total : ℕ) (parts : ReplayTapeParts) : PMF Bool :=
  let f := prepareReplayFromParts A fresh (encNat n) total parts
  (collectWithMemo (randomResponse n) f.2 [] []).map
    (fun memo => straightReplay A.f (prfWord F) (f.1,memo))

theorem idealGame_for_normalized_parts (F : PRFFamily) (A : RestrictedDec.Adversary)
    (fresh : Bool) (n : ℕ) :
    idealGame (batchAdversary (prepareReplay A fresh) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n =
    (replayTapeProduct A n).bind
      (normalizedIdealObserver A F fresh n ((replayCollectionBudget A).eval n)) := by
  let total := (replayCollectionBudget A).eval n
  have ht : (replayTapeWidths A n).sum ≤ total :=
    (replayTapeWidths_le_workClock A n).trans (replayCollectionBudget_workClock A n)
  let observer (fr : Str × List Str) :=
    (collectWithMemo (randomResponse n) fr.2 [] []).map
      (fun memo => straightReplay A.f (prfWord F) (fr.1,memo))
  have hNorm (fr : Str × List Str) : observer fr = observer (normalizeReplayClocks fr) := by
    unfold observer
    congr 1
    funext m
    exact (straightReplay_normalizeReplayClocks A.f (prfWord F) fr.1 fr.2 m).symm
  rw [prepareReplay_idealGame,prepareReplay_batchLaw_uniformTape,PMF.bind_map]
  change ((AvgPHETH.uniformDist total).bind fun raw => observer (prepareReplay A fresh (encNat n,raw))) = _
  simp_rw [hNorm (prepareReplay A fresh (encNat n,_))]
  change ((AvgPHETH.uniformDist total).bind
      (observer ∘ (fun raw => normalizeReplayClocks (prepareReplay A fresh (encNat n,raw))))) = _
  rw [← PMF.bind_map]
  have hPrep := prepareReplay_normalized_law A fresh (encNat n) total
    (by simpa only [BeyondDS.decNat_encNat_checked] using ht)
  rw [BeyondDS.decNat_encNat_checked] at hPrep
  rw [hPrep,PMF.bind_map]
  rfl

end PPSLattice.GarbRows

end FILE_GarbIdealPrelude

section FILE_GarbIdealPreludeBatch

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.GarbRows

open UniformPRF

def preparedPartsReady (A : RestrictedDec.Adversary) (n : ℕ) (parts : ReplayTapeParts) : Bool :=
  let ann := prepareAnnouncement A (encNat n,parts.announcement)
  decide (1 ≤ n) && decide (1 ≤ BeyondDS.decNat ann.2.1) &&
    decide (1 ≤ BeyondDS.decNat ann.2.2) && wireNodup (nonceWords (encNat n) (A.p.eval n) parts.nonceTape)

theorem preparedParts_ready_read (A : RestrictedDec.Adversary) (fresh : Bool)
    (n total : ℕ) (parts : ReplayTapeParts) :
    (replayField (prepareReplayFromParts A fresh (encNat n) total parts).1 18).head?.getD false =
      preparedPartsReady A n parts := by
  simp only [prepareReplayFromParts,preparedPartsReady,BeyondDS.decNat_encNat_checked,
    replayField,BeyondDS.untup_tup_checked,List.getD_cons_succ,List.getD_cons_zero,List.head?_cons,Option.getD_some]

theorem preparedParts_requests_at_ready (A : RestrictedDec.Adversary) (fresh : Bool)
    (n total : ℕ) (parts : ReplayTapeParts) (h : preparedPartsReady A n parts = true) :
    let k := A.p.eval n
    let clock := List.replicate (min (replayWorkClock n k) total) false
    (prepareReplayFromParts A fresh (encNat n) total parts).2 =
      batchRequests clock (nonceWords (encNat n) k parts.nonceTape) (cellCap k/4) := by
  unfold prepareReplayFromParts
  simp only [BeyondDS.decNat_encNat_checked]
  change (if preparedPartsReady A n parts then batchRequests _ _ _ else []) = _
  have ht (k : ℕ) : 64*(n+2)*(k+cellCap k/4+2)*(k+cellCap k/4+2)*(k+cellCap k/4+2) =
      replayWorkClock n k := by unfold replayWorkClock; ring
  rw [h,if_pos rfl,ht]

theorem normalizedIdealObserver_reject (F : PRFFamily) (A : RestrictedDec.Adversary) (fresh : Bool)
    (n total : ℕ) (parts : ReplayTapeParts) (hl : preparedPartsReady A n parts = false) :
    normalizedIdealObserver A F fresh n total parts = PMF.pure false := by
  unfold normalizedIdealObserver
  have he (m : Memo) :
      straightReplay A.f (prfWord F) ((prepareReplayFromParts A fresh (encNat n) total parts).1,m) = false := by
    rw [straightReplay_preparedReplayState,preparedParts_ready_read,hl]
    rfl
  simp only [he]
  exact PMF.map_const _ _

theorem normalizedIdealObserver_batch (F : PRFFamily) (A : RestrictedDec.Adversary) (fresh : Bool)
    (n total : ℕ) (parts : ReplayTapeParts)
    (nonces : Fin (A.p.eval n) → Label n) (hInject : Function.Injective nonces)
    (hPool : nonceWords (encNat n) (A.p.eval n) parts.nonceTape =
      List.ofFn (fun i => List.ofFn (nonces i)))
    (hReady : preparedPartsReady A n parts = true)
    (hClockG : cellCap (A.p.eval n)/4 ≤ min (replayWorkClock n (A.p.eval n)) total) :
    let k := A.p.eval n
    let g := cellCap k/4
    (AvgPHETH.uniformDist (4*(n+1)*g)).bind (fun rows =>
      normalizedIdealObserver A F fresh n total {parts with rowTape := rows}) =
    ((PMF.uniformOfFintype (Fin k → OracleBlock (Fin g × Row × Bool) (n+1))).bind fun T =>
      (PMF.uniformOfFintype (Fin g × Row → Label (n+1))).map fun R =>
        straightReplay A.f (prfWord F)
          ((prepareReplayFromParts A fresh (encNat n) total {parts with rowTape := encodeIdealRows R}).1,
            batchLog nonces T)) := by
  let k := A.p.eval n
  let g := cellCap k/4
  let clock : Str := List.replicate (min (replayWorkClock n k) total) false
  have hclk : g ≤ clock.length := by simpa only [clock,List.length_replicate] using hClockG
  change (AvgPHETH.uniformDist (4*(n+1)*g)).bind _ = _
  rw [← encodeIdealRows_law (n+1) g,PMF.bind_map]
  unfold normalizedIdealObserver
  have hBatch (R : Fin g × Row → Label (n+1)) :
      (prepareReplayFromParts A fresh (encNat n) total {parts with rowTape := encodeIdealRows R}).2 =
        batchRequests clock (List.ofFn (fun i => List.ofFn (nonces i))) g := by
    have hr : preparedPartsReady A n {parts with rowTape := encodeIdealRows R} = true := hReady
    rw [preparedParts_requests_at_ready A fresh n total _ hr]
    change batchRequests clock (nonceWords (encNat n) k parts.nonceTape) g = _
    rw [hPool]
  dsimp only
  simp only [hBatch,batchIdealLaw clock nonces hInject hclk,PMF.map_comp,Function.comp_def]
  exact PMF.bind_comm _ _ _

end PPSLattice.GarbRows

end FILE_GarbIdealPreludeBatch

section FILE_GarbIdealTapeIntegrate

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.GarbRows

theorem normalizedIdealObserver_condition {F : PRFFamily} (A : RestrictedDec.Adversary)
    (n total : ℕ)
    (h : ∀ parts : ReplayTapeParts, parts.nonceTape.length = n*(A.p.eval n) →
      let g := cellCap (A.p.eval n)/4
      ((AvgPHETH.uniformDist (4*(n+1)*g)).bind fun rows =>
        normalizedIdealObserver A F false n total {parts with rowTape := rows}) =
      ((AvgPHETH.uniformDist (4*(n+1)*g)).bind fun rows =>
        normalizedIdealObserver A F true n total {parts with rowTape := rows})) :
    (replayTapeProduct A n).bind (normalizedIdealObserver A F false n total) =
      (replayTapeProduct A n).bind (normalizedIdealObserver A F true n total) := by
  simp only [replayTapeProduct,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply bind_congr_support
  intro ann _
  apply bind_congr_support
  intro cell _
  apply bind_congr_support
  intro slot _
  apply bind_congr_support
  intro nonce hn
  apply bind_congr_support
  intro setup _
  apply bind_congr_support
  intro keys _
  let p := A.p.eval n
  let g := cellCap p/4
  let D := AvgPHETH.uniformDist (4*(n+1)*g)
  let L := AvgPHETH.uniformDist ((p+1)*(p+1+(2*n+1)*g))
  change (D.bind (fun R => L.bind (fun loc =>
    normalizedIdealObserver A F false n total ⟨ann,cell,slot,nonce,setup,keys,R,loc⟩))) =
    (D.bind (fun R => L.bind (fun loc =>
      normalizedIdealObserver A F true n total ⟨ann,cell,slot,nonce,setup,keys,R,loc⟩)))
  rw [PMF.bind_comm D L,PMF.bind_comm D L]
  apply bind_congr_support
  intro loc _
  exact h ⟨ann,cell,slot,nonce,setup,keys,[],loc⟩ (uniformDist_support_length (n*p) hn)

end PPSLattice.GarbRows

end FILE_GarbIdealTapeIntegrate

section FILE_GarbNormalizedPreparedReplay

set_option autoImplicit false
set_option maxHeartbeats 3500000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

open ReactiveTape UniformPRF

/-- The normalized prelude with fresh, row, and memo fields left blank. -/
def preparedIdealFixed (A : RestrictedDec.Adversary) (nField : Str) (total : ℕ)
    (parts : ReplayTapeParts) : List Str :=
  let n := BeyondDS.decNat nField
  let p := A.p.eval n
  let G := cellCap p/4
  let b := p+G+2
  let block := p+1+(2*n+1)*G
  let guess := decBin parts.slotGuess
  let side := decide (guess%2=1)
  let pool := nonceWords nField p parts.nonceTape
  let a := prepareAnnouncement A (nField,parts.announcement)
  let ready := decide (1 ≤ n) && decide (1 ≤ BeyondDS.decNat a.2.1) &&
    decide (1 ≤ BeyondDS.decNat a.2.2) && wireNodup pool
  [nField,encNat (min p total),a.2.1,a.2.2,encNat (min (guess/2) total),[side],
    BeyondDS.tup pool,parts.setupTape,parts.keyTape,[],parts.cellGuess,[],[],
    List.replicate (min (64*(n+2)*b*b*b) total) false,
    List.replicate (min (p+1) total) false,
    replayFrame (encNat 0) (encNat 0) [] a.1 nField,
    parts.localTape,List.replicate (min block total) false,[ready]]

def preparedIdealInitial (fixed : List Str) : State :=
  (([],fixed.getD 13 [],fixed.getD 17 []),(false,false,fixed.getD 15 []),fixed.getD 16 [])

theorem prepareReplayFromParts_ideal_run {n k g : ℕ} (A : RestrictedDec.Adversary)
    (M : Str → Str) (nField : Str) (total : ℕ) (parts : ReplayTapeParts)
    (nonces : Fin k → Label n) (fresh : Bool)
    (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1)) (R : Fin g × Row → Label (n+1)) :
    let fixed := preparedIdealFixed A nField total parts
    let ctx := idealReplayContext fixed nonces fresh T R
    straightReplay A.f M ((prepareReplayFromParts A fresh nField total
      {parts with rowTape := encodeIdealRows R}).1,batchLog nonces T) =
      (((fixed.getD 18 []).head?.getD false) && run (localReplayStep A.f (actualReplies M))
        (fixed.getD 14 [],withReplayContext (preparedIdealInitial fixed) ctx)) := by
  unfold straightReplay prepareReplayFromParts preparedIdealFixed idealReplayContext
    preparedIdealInitial withReplayContext
  simp only [BeyondDS.untup_tup_checked]
  rfl

private theorem normalizedAnnouncement_bounds (A : RestrictedDec.Adversary) (n : ℕ) (raw : Str) :
    let ann := prepareAnnouncement A (encNat n,raw)
    (∃ s ≤ A.p.eval n, ann.2.1 = encNat s) ∧
      (∃ ell ≤ A.p.eval n, ann.2.2 = encNat ell) := by
  have hb := prepareAnnouncement_bounds A n raw
  dsimp only [prepareAnnouncement] at hb ⊢
  rw [canonicalAnnouncement_exact] at hb ⊢
  obtain ⟨_,hs,he⟩ := hb
  have len (j : ℕ) : (encNat j).length = j+1 := by simp [encNat]
  simp only [len] at hs he
  exact ⟨⟨_,by omega,rfl⟩,⟨_,by omega,rfl⟩⟩

private theorem replayWorkClock_ge_base (n k : ℕ) :
    k+cellCap k/4+2 ≤ replayWorkClock n k := by
  unfold replayWorkClock
  let b := k+cellCap k/4+2
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hpow : b ≤ b^3 := by
    calc
      b = b*1*1 := by simp
      _ ≤ b*b*b := Nat.mul_le_mul (Nat.mul_le_mul_left b hb) hb
      _ = b^3 := by ring
  exact hpow.trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- Setting the independent typed row tape in the exact normalized prelude gives
the same output law in both ideal worlds. -/
theorem prepareReplayFromParts_typed_eq (A : RestrictedDec.Adversary) (F : PRFFamily)
    (n total : ℕ) (parts : ReplayTapeParts) (nonces : Fin (A.p.eval n) → Label n)
    (hNonce : Function.Injective nonces)
    (hPool : nonceWords (encNat n) (A.p.eval n) parts.nonceTape =
      List.ofFn (fun i => List.ofFn (nonces i)))
    (hTotal : replayWorkClock n (A.p.eval n) ≤ total) :
    let k := A.p.eval n
    let g := cellCap k/4
    let pads := PMF.uniformOfFintype (Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
    let rows := PMF.uniformOfFintype (Fin g × Row → Label (n+1))
    (pads.bind fun T => rows.map fun R =>
      straightReplay A.f (prfWord F) ((prepareReplayFromParts A false (encNat n) total
        {parts with rowTape := encodeIdealRows R}).1,batchLog nonces T)) =
    (pads.bind fun T => rows.map fun R =>
      straightReplay A.f (prfWord F) ((prepareReplayFromParts A true (encNat n) total
        {parts with rowTape := encodeIdealRows R}).1,batchLog nonces T)) := by
  let k := A.p.eval n
  let g := cellCap k/4
  let fixed := preparedIdealFixed A (encNat n) total parts
  let fuel := fixed.getD 14 []
  let initial := preparedIdealInitial fixed
  have hBase := (replayWorkClock_ge_base n k).trans hTotal
  have hk : k ≤ total := by omega
  have hk₁ : k+1 ≤ total := by omega
  have hClock : (fixed.getD 13 []).length = replayWorkClock n k := by
    have hProd : 64*(n+2)*(k+g+2)*(k+g+2)*(k+g+2) = replayWorkClock n k := by
      unfold replayWorkClock g
      ring
    simp only [fixed,preparedIdealFixed,BeyondDS.decNat_encNat_checked,
      List.getD_cons_succ,List.getD_cons_zero,List.length_replicate]
    change min (64*(n+2)*(k+g+2)*(k+g+2)*(k+g+2)) total = replayWorkClock n k
    rw [hProd,min_eq_left hTotal]
  have hClockK : k ≤ (fixed.getD 13 []).length := by rw [hClock]; have := replayWorkClock_ge_base n k; omega
  have hClockG : g ≤ (fixed.getD 13 []).length := by
    rw [hClock]
    have hb := replayWorkClock_ge_base n k
    change k+g+2 ≤ replayWorkClock n k at hb
    omega
  have hFuel : k ≤ fuel.length := by
    simp only [fuel,fixed,preparedIdealFixed,BeyondDS.decNat_encNat_checked,
      List.getD_cons_succ,List.getD_cons_zero,List.length_replicate]
    change k ≤ min (k+1) total
    rw [min_eq_left hk₁]
    omega
  have hLen : 12 < fixed.length := by simp [fixed,preparedIdealFixed]
  have hSecurity : fixed.getD 0 [] = encNat n := rfl
  have hBudget : BeyondDS.decNat (fixed.getD 1 []) = k := by
    simp only [fixed,preparedIdealFixed,BeyondDS.decNat_encNat_checked,
      List.getD_cons_succ,List.getD_cons_zero]
    exact min_eq_left hk
  have hPool' : fixed.getD 6 [] = BeyondDS.tup (List.ofFn (fun i => List.ofFn (nonces i))) := by
    simp only [fixed,preparedIdealFixed,BeyondDS.decNat_encNat_checked,
      List.getD_cons_succ,List.getD_cons_zero,hPool]
  obtain ⟨hSize,hWidth⟩ := normalizedAnnouncement_bounds A n parts.announcement
  have hSize' : ∃ s ≤ k, fixed.getD 2 [] = encNat s := by
    simpa only [fixed,preparedIdealFixed,BeyondDS.decNat_encNat_checked,
      List.getD_cons_succ,List.getD_cons_zero] using hSize
  have hWidth' : ∃ ell ≤ k, fixed.getD 3 [] = encNat ell := by
    simpa only [fixed,preparedIdealFixed,BeyondDS.decNat_encNat_checked,
      List.getD_cons_succ,List.getD_cons_zero] using hWidth
  have hCursor : nativeCursor initial = 0 := by
    simp only [nativeCursor,initial,preparedIdealInitial,fixed,preparedIdealFixed,
      List.getD_cons_succ,List.getD_cons_zero,replayFrame,replayField,
      BeyondDS.untup_tup_checked,BeyondDS.decNat_encNat_checked]
  have hPhase : nativePhase initial = 0 := by
    simp only [nativePhase,initial,preparedIdealInitial,fixed,preparedIdealFixed,
      List.getD_cons_succ,List.getD_cons_zero,replayFrame,replayField,
      BeyondDS.untup_tup_checked,BeyondDS.decNat_encNat_checked]
  have hShape : ReplayFrameShape k initial.2.1.2.2 := by
    change ReplayFrameShape k (replayFrame (encNat 0) (encNat 0) [] _ _)
    exact ReplayFrameShape.initial _ _ _
  have hFits : ∀ fresh (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
      (R : Fin g × Row → Label (n+1)) i, i < fuel.length →
      let ctx := idealReplayContext fixed nonces fresh T R
      ReplayFrameFits (localReplayStep A.f (actualReplies (prfWord F)))
        (replayPrefix (localReplayStep A.f (actualReplies (prfWord F)))
          fuel (withReplayContext initial ctx) i) := by
    intro fresh T R i hi
    let ctx := idealReplayContext fixed nonces fresh T R
    have hFields (j : ℕ) (h9 : j ≠ 9) (h11 : j ≠ 11) (h12 : j ≠ 12) :
        replayField ctx j = fixed.getD j [] :=
      idealReplayContext_field fixed nonces fresh T R j h9 h11 h12
    have hPublic : ReplayPublicSizes ctx n k := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · rw [hFields 0 (by decide) (by decide) (by decide)]
        exact hSecurity
      · rw [hFields 1 (by decide) (by decide) (by decide)]
        exact hBudget
      · rw [hFields 2 (by decide) (by decide) (by decide)]
        exact hSize'
      · rw [hFields 3 (by decide) (by decide) (by decide)]
        exact hWidth'
      · rw [hFields 13 (by decide) (by decide) (by decide)]
        exact hClockK
      · intro j
        rw [hFields 6 (by decide) (by decide) (by decide),hPool',BeyondDS.untup_tup_checked]
        by_cases hj : j < k
        · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hj),List.getElem_ofFn]
          simp only [List.length_ofFn,le_refl]
        · rw [List.getD_eq_default _ _ (by simpa only [List.length_ofFn] using Nat.le_of_not_gt hj)]
          exact Nat.zero_le _
    exact replayPrefix_frameFits A.f (prfWord F) fuel (withReplayContext initial ctx)
      hPublic (by change replayWorkClock n k ≤ (fixed.getD 13 []).length; rw [hClock])
      (fun _ => hShape) i hi.le
  dsimp only
  simp only [prepareReplayFromParts_ideal_run]
  let pads := PMF.uniformOfFintype (Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
  let rows := PMF.uniformOfFintype (Fin g × Row → Label (n+1))
  let runIdeal (fresh : Bool) (T : Fin k → OracleBlock (Fin g × Row × Bool) (n+1))
      (R : Fin g × Row → Label (n+1)) :=
    run (localReplayStep A.f (actualReplies (prfWord F)))
      (fuel,withReplayContext initial (idealReplayContext fixed nonces fresh T R))
  let ready := (fixed.getD 18 []).head?.getD false
  change (pads.bind fun T => rows.map (fun R => ready && runIdeal false T R)) =
    (pads.bind fun T => rows.map (fun R => ready && runIdeal true T R))
  cases he : ready with
  | false => rfl
  | true =>
    have hWidthPos : 0 < BeyondDS.decNat (fixed.getD 3 []) := by
      simp only [ready,fixed,preparedIdealFixed,BeyondDS.decNat_encNat_checked,List.getD_cons_succ,
        List.getD_cons_zero,List.head?_cons,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at he ⊢
      omega
    have hEq := nativeIdealReplay_typed_eq F A.f fuel initial fixed nonces hNonce hLen hPool'
      (by rw [hSecurity,BeyondDS.decNat_encNat_checked]) hBudget
      (by obtain ⟨s,hs,h⟩ := hSize'; rwa [h,BeyondDS.decNat_encNat_checked])
      (by obtain ⟨ell,he,h⟩ := hWidth'; rwa [h,BeyondDS.decNat_encNat_checked])
      hWidthPos hClockK hClockG hCursor hPhase hFuel hFits
    exact hEq

end PPSLattice.GarbRows

end FILE_GarbNormalizedPreparedReplay

section FILE_GarbIdealGameExact

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.GarbRows

open UniformPRF

private theorem prepareReplay_ideal_exact_proof (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (hn : 1 ≤ n) :
    idealGame (batchAdversary (prepareReplay A false) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n =
    idealGame (batchAdversary (prepareReplay A true) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n := by
  rw [idealGame_for_normalized_parts,idealGame_for_normalized_parts]
  apply normalizedIdealObserver_condition A
  intro parts hTape
  let k := A.p.eval n
  let g := cellCap k/4
  let total := (replayCollectionBudget A).eval n
  dsimp only
  have hTotal : replayWorkClock n k ≤ total := replayCollectionBudget_workClock A n
  cases hReady : preparedPartsReady A n parts with
  | false =>
    have hf (fresh : Bool) (rows : Str) :
        normalizedIdealObserver A F fresh n total {parts with rowTape := rows} = PMF.pure false :=
      normalizedIdealObserver_reject _ _ _ _ _ _ hReady
    have hBind (fresh : Bool) :
        ((AvgPHETH.uniformDist (4*(n+1)*g)).bind (fun rows =>
          normalizedIdealObserver A F fresh n total {parts with rowTape := rows})) =
          ((AvgPHETH.uniformDist (4*(n+1)*g)).bind (fun _ => PMF.pure false)) := by
      congr 1
      funext R
      exact hf fresh R
    exact (hBind false).trans (hBind true).symm
  | true =>
    obtain ⟨nonces,hPool⟩ := supportedNonceWords_indexed n k hn parts.nonceTape hTape
    have hD : wireNodup (nonceWords (encNat n) k parts.nonceTape) = true := by
      unfold preparedPartsReady at hReady
      exact (Bool.and_eq_true_iff.mp hReady).2
    rw [hPool] at hD
    have hI := indexedNonces_injective_of_ready nonces hD
    have hg : g ≤ replayWorkClock n k := by
      unfold replayWorkClock
      let b := k+cellCap k/4+2
      have hgb : g ≤ b := by dsimp [b,g]; omega
      have hb : 1 ≤ b := by dsimp [b]; omega
      have hPow : b ≤ b^3 := by
        calc
          b = b*1*1 := by simp
          _ ≤ b*b*b := Nat.mul_le_mul (Nat.mul_le_mul_left b hb) hb
          _ = b^3 := by ring
      exact hgb.trans (hPow.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    have hClock : g ≤ min (replayWorkClock n k) total := by
      rw [min_eq_left hTotal]
      exact hg
    rw [normalizedIdealObserver_batch F A false n total parts nonces hI hPool hReady hClock,
      normalizedIdealObserver_batch F A true n total parts nonces hI hPool hReady hClock]
    exact prepareReplayFromParts_typed_eq A F n total parts nonces hI hPool hTotal

end PPSLattice.GarbRows

end FILE_GarbIdealGameExact

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GarbRows PPSLattice.UniformPRF

theorem solution (F : PRFFamily) (A : RestrictedDec.Adversary)
    (n : ℕ) (hn : 1 ≤ n) :
    idealGame (batchAdversary (prepareReplay A false) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n =
    idealGame (batchAdversary (prepareReplay A true) (straightReplay A.f (prfWord F))
      (replayCollectionBudget A)) n := by
  exact PPSLattice.GarbRows.prepareReplay_ideal_exact_proof F A n hn
