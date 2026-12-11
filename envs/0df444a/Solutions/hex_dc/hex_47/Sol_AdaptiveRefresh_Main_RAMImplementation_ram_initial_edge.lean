-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_initial_edge
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:51:40.310612+00:00
-- url     : https://prove2.me/submissions/a16097b2-8e05-44bf-8014-085af6cf8d8e

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation.InitialEdge

theorem sampledInitKernel_length : sampledInitKernel.length = 43 := by
  simp [sampledInitKernel, initReadNMLCode, initBasesArith, initReadEdgeCode, initLoopStoreArith]

private lemma get_branch22 (tail : OnlineProgram) :
    (sampledInitKernel ++ tail)[22]? = some (.core (.natBranch 112 13 43 23)) := by
  rw [List.getElem?_append_left (by simp [sampledInitKernel_length])]
  simp [sampledInitKernel, initReadNMLCode, initBasesArith, List.getElem?_append_right]

private lemma get_jump42 (tail : OnlineProgram) :
    (sampledInitKernel ++ tail)[42]? = some (.core (.jump 22)) := by
  rw [List.getElem?_append_left (by simp [sampledInitKernel_length])]
  simp [sampledInitKernel, initReadNMLCode, initBasesArith, initReadEdgeCode, initLoopStoreArith,
    List.getElem?_append_right]

private lemma step_natBranch_gt {P : OnlineProgram} {n m b T : ℕ} {η : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState} {k x y yes no : ℕ}
    (hd : s.done = false) (hh : s.machine.halted = false) (hpc : s.machine.pc = k)
    (hget : P[k]? = some (.core (.natBranch x y yes no)))
    (hgt : s.machine.nr y < s.machine.nr x) :
    onlineStep P n m b T η G dec S ω s =
      {s with machine := {s.machine with pc := no}, work := s.work + 1} := by
  simp [onlineStep, arithmeticStep, hd, hh, hpc, hget, Nat.not_le_of_gt hgt]

def arithmeticAt (offset : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := offset + s.pc}

private theorem placed_get (beforeCode suffix : OnlineProgram)
    (code : List ArithmeticInstruction) (i : ℕ) (hi : i < code.length) :
    (placedOnlineBlock beforeCode code suffix)[beforeCode.length + i]? =
      some (.core (relocateArithmetic beforeCode.length code[i])) := by
  unfold placedOnlineBlock
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    show beforeCode.length + i - beforeCode.length = i by omega]
  rw [List.getElem?_append_left (show i < (code.map _).length by simpa using hi), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

private theorem placed_online_step (beforeCode suffix : OnlineProgram)
    (code : List ArithmeticInstruction) (n m b T : ℕ) (η : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (a : ArithmeticState)
    (hi : a.pc < code.length) (hh : a.halted = false) (hd : s.done = false) :
    onlineStep (placedOnlineBlock beforeCode code suffix) n m b T η G dec S ω
      {s with machine := arithmeticAt beforeCode.length a} =
      {s with machine := arithmeticAt beforeCode.length (arithmeticStep code a), work := s.work + 1} := by
  have hcode := placed_get beforeCode suffix code a.pc hi
  have hc := List.getElem?_eq_getElem (l := code) hi
  cases h : code[a.pc] <;>
    simp [onlineStep, arithmeticStep, arithmeticAt, relocateArithmetic, hd, hh, hcode, hc, h, Nat.add_assoc]
  all_goals split <;> rfl

/-- A completed arithmetic trace can execute inside any online program with
the block placed at the chosen instruction address. This charges its exact
instruction count and preserves the non-machine fields. -/
theorem placed_online_iterate (beforeCode suffix : OnlineProgram) (code : List ArithmeticInstruction)
    (n m b T k : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (a : ArithmeticState) (hd : s.done = false)
    (hrunning : ((arithmeticStep code)^[k] a).halted = false) :
    (onlineStep (placedOnlineBlock beforeCode code suffix) n m b T η G dec S ω)^[k]
      {s with machine := arithmeticAt beforeCode.length a} =
      {s with
        machine := arithmeticAt beforeCode.length ((arithmeticStep code)^[k] a)
        work := s.work + k} := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := (arithmeticStep code)^[k] a
    have ht : (arithmeticStep code) (v) = (arithmeticStep code)^[k+1] a :=
      (Function.iterate_succ_apply' _ _ _).symm
    have hz : (arithmeticStep code v).halted = false := by rw [ht]; exact hrunning
    have hv : v.halted = false := by
      cases h : v.halted with
      | false => rfl
      | true => simp [arithmeticStep, h] at hz
    have hfit : v.pc < code.length := by
      by_contra h
      have hget : code[v.pc]? = none := List.getElem?_eq_none (by omega)
      simp [arithmeticStep, hv, hget] at hz
    rw [Function.iterate_succ_apply', ih hv]
    have hstep := placed_online_step beforeCode suffix code n m b T η G dec S ω
      {s with work := s.work + k} v hfit hv hd
    simpa only [v, Nat.add_assoc, Function.iterate_succ_apply'] using hstep

private theorem initLoopStoreArith_correct (b : SampledBases) (s : ArithmeticState)
    (idx eid eu ev : ℕ) (hpc : s.pc = 0) (hh : s.halted = false)
    (h11 : s.nr 11 = 1) (h13 : s.nr 13 = idx) (h15 : s.nr 15 = eid) (h16 : s.nr 16 = eu)
    (h17 : s.nr 17 = ev) (h107 : s.nr 107 = b.edgeIdBase) (h108 : s.nr 108 = b.edgeUBase)
    (h109 : s.nr 109 = b.edgeVBase) (h110 : s.nr 110 = b.halfEdgeIdxBase) :
    ∃ s1, (arithmeticStep initLoopStoreArith)^[13] s = s1 ∧
      s1.pc = 13 ∧ s1.halted = false ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r ≤ 12, s1.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 13 = idx + 1 ∧ s1.nr 14 = s.nr 14 ∧
      s1.nm = Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm (b.edgeIdBase + idx) eid)
        (b.edgeUBase + idx) eu) (b.edgeVBase + idx) ev)
        (b.halfEdgeIdxBase + (2 * idx + 1)) idx)
        (b.halfEdgeIdxBase + (2 * idx + 2)) idx := by
  refine ⟨_, rfl, ?_⟩
  have h21 : idx + idx + 1 = 2 * idx + 1 := by omega
  have h22 : b.halfEdgeIdxBase + (2 * idx + 1) + 1 = b.halfEdgeIdxBase + (2 * idx + 2) := by omega
  have hrun : (arithmeticStep initLoopStoreArith)^[13] s =
      {s with
        pc := 13
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update s.nr
          18 (b.edgeIdBase + idx)) 18 (b.edgeUBase + idx)) 18 (b.edgeVBase + idx))
          18 (idx + idx)) 18 (2 * idx + 1)) 19 (b.halfEdgeIdxBase + (2 * idx + 1)))
          19 (b.halfEdgeIdxBase + (2 * idx + 2))) 13 (idx + 1)
        nm := Function.update (Function.update (Function.update (Function.update
          (Function.update s.nm (b.edgeIdBase + idx) eid)
          (b.edgeUBase + idx) eu) (b.edgeVBase + idx) ev)
          (b.halfEdgeIdxBase + (2 * idx + 1)) idx)
          (b.halfEdgeIdxBase + (2 * idx + 2)) idx} := by
    simp [Function.iterate_succ_apply', arithmeticStep, initLoopStoreArith, hpc, hh,
      h11, h13, h15, h16, h17, h107, h108, h109, h110, h21, h22]
  rw [hrun]
  refine ⟨rfl, hh, rfl, rfl, fun r hr => ?_, fun r hr => ?_, ?_, ?_, rfl⟩ <;>
    simp [Function.update_apply] <;> split_ifs <;> omega

private lemma step_jump {P : OnlineProgram} {n m b T : ℕ} {η : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState} {k t : ℕ}
    (hd : s.done = false) (hh : s.machine.halted = false) (hpc : s.machine.pc = k)
    (hget : P[k]? = some (.core (.jump t))) :
    onlineStep P n m b T η G dec S ω s =
      {s with machine := {s.machine with pc := t}, work := s.work + 1} := by
  simp [onlineStep, arithmeticStep, hd, hh, hpc, hget]

private lemma flatMap_triple_getElem? (G : Graph) (idx : ℕ) (hidx : idx < G.length) :
    (G.flatMap fun e => [e.id, e.u, e.v])[3 * idx]? = some G[idx].id ∧
    (G.flatMap fun e => [e.id, e.u, e.v])[3 * idx + 1]? = some G[idx].u ∧
    (G.flatMap fun e => [e.id, e.u, e.v])[3 * idx + 2]? = some G[idx].v := by
  induction G generalizing idx with
  | nil => simp at hidx
  | cons e rest ih =>
    cases idx with
    | zero => simp
    | succ k =>
      have hk : k < rest.length := by simpa using hidx
      obtain ⟨h1, h2, h3⟩ := ih k hk
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : ([e.id, e.u, e.v] : List ℕ).length = 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [List.getElem?_append_right (by omega)]; simpa [hlen, Nat.mul_add, Nat.add_assoc] using h1
      · rw [List.getElem?_append_right (by omega)]; simpa [hlen, Nat.mul_add, Nat.add_assoc] using h2
      · rw [List.getElem?_append_right (by omega)]; simpa [hlen, Nat.mul_add, Nat.add_assoc] using h3

private lemma initialNatInput_edge_fields (n m : ℕ) (G : Graph) (idx : ℕ) (hidx : idx < G.length) :
    (initialNatInput n m G)[3 + 3 * idx]?.getD 0 = G[idx].id ∧
    (initialNatInput n m G)[3 + 3 * idx + 1]?.getD 0 = G[idx].u ∧
    (initialNatInput n m G)[3 + 3 * idx + 2]?.getD 0 = G[idx].v := by
  obtain ⟨h1, h2, h3⟩ := flatMap_triple_getElem? G idx hidx
  simp only [initialNatInput]
  have hlen : ([n, m, G.length] : List ℕ).length = 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), hlen, show 3 + 3 * idx - 3 = 3 * idx by omega, h1]; rfl
  · rw [List.getElem?_append_right (by omega), hlen, show 3 + 3 * idx + 1 - 3 = 3 * idx + 1 by omega, h2]; rfl
  · rw [List.getElem?_append_right (by omega), hlen, show 3 + 3 * idx + 2 - 3 = 3 * idx + 2 by omega, h3]; rfl

private lemma step_natAdd {P : OnlineProgram} {n m b T : ℕ} {η : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState} {k d x y : ℕ}
    (hd : s.done = false) (hh : s.machine.halted = false) (hpc : s.machine.pc = k)
    (hget : P[k]? = some (.core (.natAdd d x y))) :
    onlineStep P n m b T η G dec S ω s =
      {s with
        machine := {s.machine with
          pc := k + 1
          nr := Function.update s.machine.nr d (s.machine.nr x + s.machine.nr y)}
        work := s.work + 1} := by
  simp [onlineStep, arithmeticStep, hd, hh, hpc, hget]

private lemma step_inputNat {P : OnlineProgram} {n m b T : ℕ} {η : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState} {k d a : ℕ}
    (hd : s.done = false) (hh : s.machine.halted = false) (hpc : s.machine.pc = k)
    (hget : P[k]? = some (.inputNat d a)) :
    onlineStep P n m b T η G dec S ω s =
      {s with
        machine := {s.machine with
          pc := k + 1
          nr := Function.update s.machine.nr d ((initialNatInput n m G)[s.machine.nr a]?.getD 0)}
        work := s.work + 1} := by
  simp [onlineStep, hd, hh, hpc, hget]

private lemma get_readEdge (tail : OnlineProgram) (i : ℕ) (hi : i < 6) :
    (sampledInitKernel ++ tail)[23 + i]? =
      some (initReadEdgeCode[i]'(by simp [initReadEdgeCode]; omega)) := by
  rw [List.getElem?_append_left (by simp [sampledInitKernel_length]; omega)]
  have hdecomp : sampledInitKernel =
      (initReadNMLCode ++ initBasesArith.map (OnlineInstruction.core ∘ relocateArithmetic 6) ++
        [OnlineInstruction.core (.natBranch 112 13 43 23)]) ++ (initReadEdgeCode ++
        (initLoopStoreArith.map (OnlineInstruction.core ∘ relocateArithmetic 29) ++
          [OnlineInstruction.core (.jump 22)])) := by
    simp [sampledInitKernel, List.append_assoc]
  have hlen1 : (initReadNMLCode ++ initBasesArith.map (OnlineInstruction.core ∘ relocateArithmetic 6) ++
      [OnlineInstruction.core (.natBranch 112 13 43 23)]).length = 23 := by
    simp [initReadNMLCode, initBasesArith]
  rw [hdecomp, List.getElem?_append_right (by omega), hlen1, show 23 + i - 23 = i by omega,
    List.getElem?_append_left (by simp [initReadEdgeCode]; omega), List.getElem?_eq_getElem]

private theorem initReadEdge_run (tail : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (idx : ℕ) (hidx : idx < G.length)
    (hpc : s.machine.pc = 23) (hh : s.machine.halted = false) (hd : s.done = false)
    (h11 : s.machine.nr 11 = 1) (h14 : s.machine.nr 14 = 3 + 3 * idx) :
    ∃ s1, (onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω)^[6] s = s1 ∧
      s1.machine.pc = 29 ∧ s1.machine.halted = false ∧ s1.done = false ∧
      s1.work = s.work + 6 ∧ s1.history = s.history ∧ s1.G = s.G ∧
      s1.outputs = s.outputs ∧ s1.message = s.message ∧
      s1.machine.nm = s.machine.nm ∧ s1.machine.rm = s.machine.rm ∧
      s1.machine.rr = s.machine.rr ∧
      (∀ r ≤ 13, s1.machine.nr r = s.machine.nr r) ∧
      (∀ r, 100 ≤ r → s1.machine.nr r = s.machine.nr r) ∧
      s1.machine.nr 14 = 3 + 3 * (idx + 1) ∧
      s1.machine.nr 15 = G[idx].id ∧ s1.machine.nr 16 = G[idx].u ∧ s1.machine.nr 17 = G[idx].v := by
  obtain ⟨hf0, hf1, hf2⟩ := initialNatInput_edge_fields n m G idx hidx
  let f := onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω
  refine ⟨_, rfl, ?_⟩
  have hrun : f^[6] s =
      {s with
        machine := {s.machine with
          pc := 29
          nr := Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update s.machine.nr
            15 G[idx].id) 14 (3 + 3 * idx + 1)) 16 G[idx].u)
            14 (3 + 3 * idx + 2)) 17 G[idx].v) 14 (3 + 3 * (idx + 1))}
        work := s.work + 6} := by
    simp only [f]
    rw [Function.iterate_succ_apply, step_inputNat hd hh hpc
      (by simpa [initReadEdgeCode] using get_readEdge tail 0 (by omega))]
    simp only [Nat.reduceAdd, Function.update_apply, h14, hf0]
    rw [Function.iterate_succ_apply, step_natAdd _ _ rfl
      (by simpa [initReadEdgeCode] using get_readEdge tail 1 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp only [Nat.reduceAdd, Function.update_apply, h14, h11]
    rw [Function.iterate_succ_apply, step_inputNat _ _ rfl
      (by simpa [initReadEdgeCode] using get_readEdge tail 2 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp only [Nat.reduceAdd, Function.update_apply, hf1]
    rw [Function.iterate_succ_apply, step_natAdd _ _ rfl
      (by simpa [initReadEdgeCode] using get_readEdge tail 3 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp only [Nat.reduceAdd, Function.update_apply, h11]
    rw [Function.iterate_succ_apply, step_inputNat _ _ rfl
      (by simpa [initReadEdgeCode] using get_readEdge tail 4 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp only [Nat.reduceAdd, Function.update_apply, hf2]
    rw [Function.iterate_one, step_natAdd _ _ rfl
      (by simpa [initReadEdgeCode] using get_readEdge tail 5 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp [Function.update_apply, h14, h11, hf0, hf1, hf2,
      show 3 + 3 * idx + 1 + 1 = 3 + 3 * idx + 2 by omega,
      show 3 + 3 * idx + 1 + 1 + 1 = 3 + 3 * (idx + 1) by omega]
  change (f^[6] s).machine.pc = 29 ∧ _
  rw [hrun]
  refine ⟨rfl, hh, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply] <;> split_ifs <;> omega


end AdaptiveRefresh.Main.RAMImplementation.InitialEdge
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation AdaptiveRefresh.Main.RAMImplementation.InitialEdge
theorem solution (tail : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (idx : ℕ)
    (hidx : idx < G.length)
    (hpc : s.machine.pc = 22) (hh : s.machine.halted = false) (hd : s.done = false)
    (h0 : s.machine.nr 0 = 0) (h11 : s.machine.nr 11 = 1)
    (h13 : s.machine.nr 13 = idx) (h14 : s.machine.nr 14 = 3 + 3 * idx)
    (h112 : s.machine.nr 112 = G.length)
    (hb : SampledBaseRegs (canonicalSampledBases n m) s.machine.nr) :
    let b := canonicalSampledBases n m
    let e := G[idx]
    ∃ s1, (onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω)^[21] s = s1 ∧
      s1.machine.pc = 22 ∧ s1.machine.halted = false ∧ s1.done = false ∧
      s1.work = s.work + 21 ∧ s1.history = s.history ∧ s1.G = s.G ∧
      s1.outputs = s.outputs ∧ s1.message = s.message ∧
      s1.machine.rm = s.machine.rm ∧ s1.machine.rr = s.machine.rr ∧
      s1.machine.nr 0 = 0 ∧ s1.machine.nr 11 = 1 ∧
      s1.machine.nr 13 = idx + 1 ∧ s1.machine.nr 14 = 3 + 3 * (idx + 1) ∧
      s1.machine.nr 112 = G.length ∧
      SampledBaseRegs b s1.machine.nr ∧
      s1.machine.nm = Function.update (Function.update (Function.update (Function.update
        (Function.update s.machine.nm (b.edgeIdBase + idx) e.id)
        (b.edgeUBase + idx) e.u) (b.edgeVBase + idx) e.v)
        (b.halfEdgeIdxBase + (2 * idx + 1)) idx)
        (b.halfEdgeIdxBase + (2 * idx + 2)) idx := by
  let P := sampledInitKernel ++ tail
  have hgt : s.machine.nr 13 < s.machine.nr 112 := by rw [h13, h112]; exact hidx
  let s1 := onlineStep P n m 0 T η G true S ω s
  have hs1 : s1 = {s with machine := {s.machine with pc := 23}, work := s.work + 1} :=
    step_natBranch_gt hd hh hpc (get_branch22 tail) hgt
  have hs1_11 : s1.machine.nr 11 = 1 := by rw [hs1]; exact h11
  have hs1_14 : s1.machine.nr 14 = 3 + 3 * idx := by rw [hs1]; exact h14
  obtain ⟨s2, hs2, hpc2, hh2, hd2, hw2, hhist2, hG2, hout2, hmsg2, hnm2, hrm2, hrr2,
      hr13_2, hr100_2, h14_2, h15_2, h16_2, h17_2⟩ :=
    initReadEdge_run tail n m T η G S ω s1 idx hidx (by rw [hs1]) (by rw [hs1]; exact hh)
      (by rw [hs1]; exact hd) hs1_11 hs1_14
  let a : ArithmeticState := {s2.machine with pc := 0}
  have ha11 : a.nr 11 = 1 := (hr13_2 11 (by omega)).trans hs1_11
  have ha13 : a.nr 13 = idx := (hr13_2 13 (by omega)).trans (by rw [hs1]; exact h13)
  have ha107 : a.nr 107 = (canonicalSampledBases n m).edgeIdBase :=
    (hr100_2 107 (by omega)).trans (by rw [hs1]; exact hb.hedgeId)
  have ha108 : a.nr 108 = (canonicalSampledBases n m).edgeUBase :=
    (hr100_2 108 (by omega)).trans (by rw [hs1]; exact hb.hedgeU)
  have ha109 : a.nr 109 = (canonicalSampledBases n m).edgeVBase :=
    (hr100_2 109 (by omega)).trans (by rw [hs1]; exact hb.hedgeV)
  have ha110 : a.nr 110 = (canonicalSampledBases n m).halfEdgeIdxBase :=
    (hr100_2 110 (by omega)).trans (by rw [hs1]; exact hb.hhalfIdx)
  obtain ⟨a1, ha1, hpca, hha, hrma, hrra, hr12_a, hr100_a, h13_a, h14_a, hnm_a⟩ :=
    initLoopStoreArith_correct (canonicalSampledBases n m) a idx G[idx].id G[idx].u G[idx].v
      rfl hh2 ha11 ha13 h15_2 h16_2 h17_2 ha107 ha108 ha109 ha110
  have hplaced : P = placedOnlineBlock
      (initReadNMLCode ++ initBasesArith.map (OnlineInstruction.core ∘ relocateArithmetic 6) ++
        [.core (.natBranch 112 13 43 23)] ++ initReadEdgeCode)
      initLoopStoreArith
      ([.core (.jump 22)] ++ tail) := by
    simp [P, sampledInitKernel, placedOnlineBlock, initReadNMLCode, initBasesArith,
      initReadEdgeCode, List.append_assoc]
  let prefix29 := initReadNMLCode ++
    initBasesArith.map (OnlineInstruction.core ∘ relocateArithmetic 6) ++
    [OnlineInstruction.core (.natBranch 112 13 43 23)] ++ initReadEdgeCode
  have hlen : prefix29.length = 29 := by
    simp [prefix29, initReadNMLCode, initBasesArith, initReadEdgeCode]
  have hmach2 : s2.machine = arithmeticAt prefix29.length a := by
    rw [hlen]
    rcases hm2 : s2.machine with ⟨pc2, nr2, rr2, nm2, rm2, halted2⟩
    simp only [arithmeticAt, a, hm2] at hpc2 ⊢
    simp [hpc2]
  have hs2_eq : {s2 with machine := arithmeticAt prefix29.length a} = s2 := by
    rw [← hmach2]
  let s3 : InteractionState := {s2 with machine := arithmeticAt 29 a1, work := s2.work + 13}
  have hs3 : (onlineStep P n m 0 T η G true S ω)^[13] s2 = s3 := by
    have hstep := placed_online_iterate prefix29 ([OnlineInstruction.core (.jump 22)] ++ tail)
      initLoopStoreArith n m 0 T 13 η G true S ω s2 a hd2 (ha1 ▸ hha)
    rw [← hplaced, hs2_eq, hlen, ha1] at hstep
    exact hstep
  let s4 := onlineStep P n m 0 T η G true S ω s3
  have hs4 : s4 = {s3 with machine := {s3.machine with pc := 22}, work := s3.work + 1} :=
    step_jump hd2 hha (by simp [s3, arithmeticAt, hpca]) (get_jump42 tail)
  have h_ge100 : ∀ r, 100 ≤ r → s4.machine.nr r = s.machine.nr r := fun r hr => by
    rw [hs4]; dsimp [s3]; rw [arithmeticAt]; exact (hr100_a r hr).trans ((hr100_2 r hr).trans (by rw [hs1]))
  refine ⟨s4, ?_, by rw [hs4], by rw [hs4]; exact hha, by rw [hs4]; exact hd2,
    by rw [hs4]; dsimp [s3]; rw [hw2, hs1],
    by rw [hs4]; dsimp [s3]; rw [hhist2, hs1],
    by rw [hs4]; dsimp [s3]; rw [hG2, hs1],
    by rw [hs4]; dsimp [s3]; rw [hout2, hs1],
    by rw [hs4]; dsimp [s3]; rw [hmsg2, hs1],
    by rw [hs4]; dsimp [s3]; rw [arithmeticAt]; exact hrma.trans (hrm2.trans (by rw [hs1])),
    by rw [hs4]; dsimp [s3]; rw [arithmeticAt]; exact hrra.trans (hrr2.trans (by rw [hs1])),
    by rw [hs4]; dsimp [s3]; exact (hr12_a 0 (by omega)).trans ((hr13_2 0 (by omega)).trans (by rw [hs1]; exact h0)),
    by rw [hs4]; dsimp [s3]; exact (hr12_a 11 (by omega)).trans ((hr13_2 11 (by omega)).trans hs1_11),
    by rw [hs4]; dsimp [s3]; exact h13_a,
    by rw [hs4]; dsimp [s3]; exact h14_a.trans h14_2,
    by rw [hs4]; dsimp [s3]; exact (hr100_a 112 (by omega)).trans ((hr100_2 112 (by omega)).trans (by rw [hs1]; exact h112)),
    ⟨(h_ge100 101 (by omega)).trans hb.hSlotIdx,
     (h_ge100 102 (by omega)).trans hb.hhSlot1,
     (h_ge100 103 (by omega)).trans hb.hdegH,
     (h_ge100 104 (by omega)).trans hb.hheadH,
     (h_ge100 105 (by omega)).trans hb.hnextH,
     (h_ge100 106 (by omega)).trans hb.hprevH,
     (h_ge100 107 (by omega)).trans hb.hedgeId,
     (h_ge100 108 (by omega)).trans hb.hedgeU,
     (h_ge100 109 (by omega)).trans hb.hedgeV,
     (h_ge100 110 (by omega)).trans hb.hhalfIdx⟩,
    by rw [hs4]; dsimp [s3]; rw [arithmeticAt, hnm_a, hnm2, hs1]⟩
  rw [show (21 : ℕ) = 1 + (13 + (6 + 1)) by rfl,
    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
  simp only [Function.iterate_one]
  change onlineStep P n m 0 T η G true S ω ((onlineStep P n m 0 T η G true S ω)^[13]
    ((onlineStep P n m 0 T η G true S ω)^[6] s1)) = s4
  rw [hs2, hs3]
