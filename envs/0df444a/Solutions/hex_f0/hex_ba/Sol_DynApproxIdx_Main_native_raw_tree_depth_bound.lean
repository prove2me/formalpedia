-- Prove2me | solution 1 for DynApproxIdx.Main.native_raw_tree_depth_bound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:22:05.621197+00:00
-- url     : https://prove2.me/submissions/14c8b34f-06e7-483d-8f15-9d3f27d8fb22

import Definitions.hex_23.hex_d1.Def_DynApproxIdx_Main_NativeRawTreeDepth

open DynApproxIdx.Main DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.NativeLetterIngress (treeDepth depth)

private theorem goodCount {o : Ops Entry Measure} {h : ℕ} {t : Node} (g : Good o h t) : 2^h ≤ t.count := by
  induction g with
  | leaf x => simp [tip,Tree.count]
  | @two h a b ga gb iha ihb =>
    change 2^(h+1) ≤ a.count+b.count
    rw [pow_succ];omega
  | @three h a b c ga gb gc iha ihb ihc =>
    change 2^(h+1) ≤ a.count+b.count+c.count
    rw [pow_succ];omega

private theorem goodDepth {o : Ops Entry Measure} {h : ℕ} {t : Node} (g : Good o h t) : depth (encode t) ≤ 2*h := by
  induction g with
  | leaf x => simp [tip,encode,depth]
  | @two h a b ga gb iha ihb =>
    change 1+max (depth (encode a)) (depth (encode b)) ≤ 2*(h+1)
    omega
  | @three h a b c ga gb gc iha ihb ihc =>
    change 1+max (depth (encode a)) (1+max (depth (encode b)) (depth (encode c))) ≤ 2*(h+1)
    omega

theorem solution : NativeRawTreeDepth.Spec := by
  intro x sound
  cases x with
  | none => simp [treeDepth]
  | some t =>
    have g := sound t rfl
    have c := goodCount g
    have d := goodDepth g
    have logBound : t.height ≤ Nat.log 2 (t.count+1) :=
      Nat.le_log_of_pow_le (by omega) (by omega)
    simp only [treeDepth,optCount,Option.map_some,Option.getD_some]
    omega
