-- Prove2me | solution 1 for collatz_negative_shadow_cylinders_have_smaller_target_connections
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:12:21.643791+00:00
-- url     : https://prove2.me/submissions/1c5c63ef-68a1-4c61-a4d9-7317d2dd72b8

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

private def trace (steps slope offset : ℕ) : Option (ℕ×ℕ) :=
  match steps with
  | 0 => some (slope,offset)
  | steps+1 =>
    if slope%2 ≠ 0 then none
    else if offset%2 = 0 then trace steps (slope/2) (offset/2)
    else trace steps (3*slope) (3*offset+1)

private theorem trace_sound (steps slope offset a b q : ℕ)
    (he : trace steps slope offset = some (a,b)) :
    collatzStep^[steps] (slope*q+offset) = a*q+b := by
  induction steps generalizing slope offset with
  | zero =>
    have hs : slope=a ∧ offset=b := by simpa [trace] using he
    simp [hs.1,hs.2]
  | succ steps ih =>
    rw [Function.iterate_succ_apply]
    simp only [trace] at he
    by_cases hs : slope%2=0
    · rw [if_neg (by omega : ¬ slope%2≠0)] at he
      have hA : 2*(slope/2)=slope := by omega
      have hprod : slope*q=2*((slope/2)*q) := by rw [←mul_assoc,hA]
      by_cases ho : offset%2=0
      · rw [if_pos ho] at he
        have hB : 2*(offset/2)=offset := by omega
        have htotal : slope*q+offset=2*((slope/2)*q+offset/2) := by
          rw [Nat.mul_add,←mul_assoc,hA,hB]
        have hout : collatzStep (slope*q+offset)=(slope/2)*q+offset/2 := by
          rw [htotal,collatzStep,if_pos (Nat.even_iff.mpr (by omega))]
          omega
        rw [hout]
        exact ih _ _ he
      · rw [if_neg ho] at he
        have hout : collatzStep (slope*q+offset)=(3*slope)*q+(3*offset+1) := by
          rw [collatzStep,if_neg (by rw [Nat.even_iff,hprod]; omega)]
          ring
        rw [hout]
        exact ih _ _ he
    · simp [hs] at he


private def targets : List ℕ := [182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554]

/-- Values on the two positive affine lifts of negative trajectories meeting a common state. -/
private structure Row where
  modulus : ℕ
  residue : ℕ
  smallerSlope : ℕ
  smallerSeed : ℕ
  forwardSteps : ℕ
  smallerSteps : ℕ
  targetClass : ℕ

private def rows : List Row := [
  ⟨26873856, 26867477, 5038848, 5037653, 14, 9, 5366⟩,
  ⟨859963392, 859930850, 40310784, 40309265, 21, 14, 5042⟩,
  ⟨20639121408, 20639082548, 13759414272, 13759375412, 22, 24, 506⟩,
  ⟨1289945088, 1289762048, 419904, 419843, 17, 8, 6500⟩,
  ⟨82556485632, 82556433812, 55037657088, 55037605268, 25, 27, 668⟩,
  ⟨27518828544, 27510332960, 1934917632, 1934320520, 26, 17, 6500⟩,
  ⟨1981355655168, 1981346949632, 1761205026816, 1761196321280, 27, 32, 911⟩,
  ⟨6879707136, 6879629396, 3439853568, 3439814708, 23, 22, 506⟩,
  ⟨429981696, 429969728, 45349632, 45348437, 20, 9, 5366⟩,
  ⟨3439853568, 3439723988, 40310784, 40309265, 23, 14, 5042⟩,
  ⟨859963392, 859939328, 45349632, 45348437, 21, 9, 5366⟩,
  ⟨107495424, 107491232, 1594323, 1594262, 19, 0, 6500⟩,
  ⟨3439853568, 3439842896, 408146688, 408145493, 25, 9, 5366⟩,
  ⟨13759414272, 13757494592, 6879707136, 6878749169, 25, 24, 6500⟩,
  ⟨2641807540224, 2641805882984, 1761205026816, 1761203369576, 30, 32, 2693⟩,
  ⟨27518828544, 27518713301, 362797056, 362795537, 28, 14, 5042⟩,
  ⟨3439853568, 3439817300, 120932352, 120931076, 25, 15, 5285⟩,
  ⟨495338913792, 495338667572, 440301256704, 440301010484, 27, 32, 3098⟩,
  ⟨13759414272, 13759200938, 1719926784, 1719900074, 27, 24, 6095⟩,
  ⟨15850845241344, 15850844332544, 14089640214528, 14089639305728, 34, 39, 3179⟩,
  ⟨859963392, 859369925, 40310784, 40283021, 20, 13, 5042⟩,
  ⟨330225942528, 330225316256, 220150628352, 220150002080, 26, 28, 3584⟩,
  ⟨859963392, 859881926, 13436928, 13435652, 21, 15, 5285⟩,
  ⟨20639121408, 20639000576, 13759414272, 13759293440, 21, 23, 3827⟩,
  ⟨859963392, 859960901, 161243136, 161242670, 25, 20, 6095⟩,
  ⟨61917364224, 61916974634, 55037657088, 55037267498, 22, 27, 4070⟩,
  ⟨1719926784, 1716722768, 214990848, 214590080, 20, 17, 6014⟩,
  ⟨123834728448, 123834726200, 110075314176, 110075311928, 28, 33, 4313⟩,
  ⟨13759414272, 13758631508, 362797056, 362776421, 27, 14, 5609⟩,
  ⟨990677827584, 990676349354, 880602513408, 880601035178, 27, 32, 4556⟩,
  ⟨26873856, 26872337, 118098, 118091, 14, 1, 6554⟩,
  ⟨26873856, 26872580, 1259712, 1259651, 15, 8, 6500⟩,
  ⟨3359232, 3358037, 19683, 19676, 10, 0, 6554⟩,
  ⟨13436928, 13416212, 39366, 39305, 12, 1, 6500⟩,
  ⟨26873856, 26853221, 78732, 78671, 14, 3, 6500⟩,
  ⟨2579890176, 2579889629, 1719926784, 1719926237, 21, 23, 6014⟩,
  ⟨107495424, 107494958, 13436928, 13436867, 20, 17, 6500⟩,
  ⟨123834728448, 123834708299, 110075314176, 110075294027, 26, 31, 6095⟩,
  ⟨14348907, 14348846, 13436928, 13436867, 0, 18, 6500⟩,
  ⟨59049, 59042, 52488, 52481, 0, 5, 6554⟩
]

private def valid (r : Row) : Bool :=
  match trace r.forwardSteps r.modulus r.residue, trace r.smallerSteps r.smallerSlope r.smallerSeed with
  | some (a,b),some (c,d) => decide (a=c ∧ b=d ∧
      0<r.smallerSeed ∧ r.smallerSeed<r.residue ∧ r.smallerSlope≤r.modulus ∧
      r.smallerSlope%6561=0 ∧ r.smallerSeed%6561=r.targetClass ∧ r.targetClass∈targets)
  | _,_ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem allRowsValid : rows.all valid = true := by
  decide

private theorem checkedRow (n : ℕ) (row : Row) (hrow : row∈rows)
    (hr : n%row.modulus=row.residue) :
    ∃ k t u : ℕ, 0<k ∧ k<n ∧ k%6561∈targets ∧ collatzStep^[t] n=collatzStep^[u] k := by
  have hv := List.all_eq_true.mp allRowsValid row hrow
  cases hnt : trace row.forwardSteps row.modulus row.residue with
  | none => simp [valid,hnt] at hv
  | some np =>
    obtain ⟨a,b⟩ := np
    cases hkt : trace row.smallerSteps row.smallerSlope row.smallerSeed with
    | none => simp [valid,hnt,hkt] at hv
    | some kp =>
      obtain ⟨c,d⟩ := kp
      have conditions : a=c ∧ b=d ∧
          0<row.smallerSeed ∧ row.smallerSeed<row.residue ∧ row.smallerSlope≤row.modulus ∧
          row.smallerSlope%6561=0 ∧ row.smallerSeed%6561=row.targetClass ∧ row.targetClass∈targets := by
        simpa [valid,hnt,hkt] using hv
      rcases conditions with ⟨ha,hb,hp,hl,hs,hm,hmod,hmem⟩
      let q := n/row.modulus
      let k := row.smallerSlope*q+row.smallerSeed
      have hn : n=row.modulus*q+row.residue := by
        have hh := Nat.mod_add_div n row.modulus
        rw [hr] at hh
        simpa [q,Nat.add_comm] using hh.symm
      have hkp : 0<k := Nat.add_pos_right _ hp
      have hklt : k<n := by
        rw [hn]
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q hs) hl
      have hkmod : k%6561=row.targetClass := by
        dsimp [k]
        rw [Nat.add_mod,Nat.mul_mod,hm,zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod,hmod]
      refine ⟨k,row.forwardSteps,row.smallerSteps,hkp,hklt,hkmod.symm ▸ hmem,?_⟩
      have hf := trace_sound row.forwardSteps row.modulus row.residue a b q hnt
      have hg := trace_sound row.smallerSteps row.smallerSlope row.smallerSeed c d q hkt
      rw [←hn,ha,hb] at hf
      exact hf.trans hg.symm

theorem solution (n : ℕ)
    (h : ∃ modulus residue : ℕ, (modulus,residue) ∈ ([
      (26873856, 26867477), (859963392, 859930850), (20639121408, 20639082548),
      (1289945088, 1289762048), (82556485632, 82556433812), (27518828544, 27510332960),
      (1981355655168, 1981346949632), (6879707136, 6879629396), (429981696, 429969728),
      (3439853568, 3439723988), (859963392, 859939328), (107495424, 107491232),
      (3439853568, 3439842896), (13759414272, 13757494592), (2641807540224, 2641805882984),
      (27518828544, 27518713301), (3439853568, 3439817300), (495338913792, 495338667572),
      (13759414272, 13759200938), (15850845241344, 15850844332544), (859963392, 859369925),
      (330225942528, 330225316256), (859963392, 859881926), (20639121408, 20639000576),
      (859963392, 859960901), (61917364224, 61916974634), (1719926784, 1716722768),
      (123834728448, 123834726200), (13759414272, 13758631508), (990677827584, 990676349354),
      (26873856, 26872337), (26873856, 26872580), (3359232, 3358037),
      (13436928, 13416212), (26873856, 26853221), (2579890176, 2579889629),
      (107495424, 107494958), (123834728448, 123834708299), (14348907, 14348846),
      (59049, 59042)
    ] : List (ℕ×ℕ)) ∧ n % modulus = residue) :
    ∃ k t u : ℕ, 0<k ∧ k<n ∧ k%6561∈([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ) ∧
      collatzStep^[t] n=collatzStep^[u] k := by
  obtain ⟨modulus,residue,hkey,hr⟩ := h
  have hrow : (modulus,residue) ∈ rows.map (fun r => (r.modulus,r.residue)) := hkey
  obtain ⟨row,hmem,he⟩ := List.mem_map.mp hrow
  have hd : row.modulus=modulus := congrArg Prod.fst he
  have hres : row.residue=residue := congrArg Prod.snd he
  apply checkedRow n row hmem
  rw [hd,hres]
  exact hr
