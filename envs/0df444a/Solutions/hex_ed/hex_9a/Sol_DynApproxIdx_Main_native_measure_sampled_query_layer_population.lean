-- Prove2me | solution 1 for DynApproxIdx.Main.native_measure_sampled_query_layer_population
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:07:50.153288+00:00
-- url     : https://prove2.me/submissions/cb70b1e2-9e30-413f-8e14-0b62686dd308

import Definitions.hex_b6.hex_0d.Def_DynApproxIdx_Main_NativeSampledLayerPopulation
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeSampledLayerPopulation
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.SignatureArena (encode placed optionPlaced Bin)

private theorem joins (a b : List Entry) : lastKey (a++b)=orderOps.combine (lastKey a) (lastKey b) := by
  cases h : b.getLast? <;> simp [lastKey,orderOps,List.getLast?_append,h]

private theorem materialized (w : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) :
    Sound orderOps (build w side rs) ∧ flatten (build w side rs)=rs.map (entry w side) := by
  induction rs with
  | nil => simp [build,Sound,flatten]
  | cons r rs ih =>
    have leaf : Sound orderOps (some (tip orderOps (entry w side r))) := by
      intro t ht
      have eq : t=tip orderOps (entry w side r) := by simpa [eq_comm] using ht
      subst t
      exact .leaf _
    have output := (measured_sequence_splice Entry Measure orderOps lastKey (fun _=>rfl) joins).1
      (build w side rs) (some (tip orderOps (entry w side r))) 0 0 ih.1 leaf
    change Sound orderOps (splice orderOps (build w side rs) 0 0 (some (tip orderOps (entry w side r)))) ∧
      flatten (splice orderOps (build w side rs) 0 0 (some (tip orderOps (entry w side r))))=_
    refine ⟨output.1,?_⟩
    rw [output.2,ih.2]
    simp [flatten,tip,Tree.contents]

private theorem encoding (x : OrderedNameTable.Node) : (encode x).raw.entries=x.contents := by
  induction x with
  | leaf e _ => cases e;rfl
  | two _ _ _ a b ia ib =>
    change (encode a).raw.entries++(encode b).raw.entries=_
    rw [ia,ib]
    rfl
  | three _ _ _ a b c ia ib ic =>
    change (encode a).raw.entries++((encode b).raw.entries++(encode c).raw.entries)=_
    simpa only [ia,ib,ic,Tree.contents,List.append_assoc]

private theorem field (t : Bin) (a b : ℕ) :
    (t.fields a b)[12]! =t.raw.entries.length := by cases t <;> rfl

theorem solution : NativeSampledLayerPopulation.Spec := by
  intro mode a top words done w side rs s result root
  have shape := result.2.1
  have spliceEmpty : splice orderOps none 0 0 (build w side rs)=build w side rs := by
    cases build w side rs <;> rfl
  rw [spliceEmpty] at shape
  have content := (materialized w side rs).2
  cases hx : build w side rs with
  | none =>
    rw [hx] at shape content
    change []=List.map (entry w side) rs at content
    exact .inl ⟨shape,List.map_eq_nil_iff.mp content.symm⟩
  | some t =>
    rw [hx] at shape content
    change placed a.B a.R (top+words) s.mem root (encode t) at shape
    have mass : (encode t).raw.entries.length=rs.length := by
      simp [flatten] at content
      rw [encoding,content,List.length_map]
    unfold placed at shape
    have word := shape.2.2.1 ⟨12,by decide⟩
    exact .inr ⟨shape.1,shape.2.1,word.trans ((field _ _ _).trans mass)⟩
