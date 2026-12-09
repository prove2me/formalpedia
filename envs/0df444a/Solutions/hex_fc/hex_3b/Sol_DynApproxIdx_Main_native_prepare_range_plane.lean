-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_range_plane
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:15:50.424713+00:00
-- url     : https://prove2.me/submissions/6a878d86-47c7-47ed-8252-cb2e2ceeb100

import Definitions.hex_83.hex_cf.Def_DynApproxIdx_Main_BuildingRangeTables
import Theorems.hex_87.hex_13.Thm_DynApproxIdx_Main_RangeTree_RAM_sort_identifiers_by_x
import Theorems.hex_e6.hex_6c.Thm_DynApproxIdx_Main_RangeTree_RAM_prepare_compressed_y_order
import Theorems.hex_ee.hex_6f.Thm_DynApproxIdx_Main_RangeTree_RAM_scatter_catalogs_by_node
import Theorems.hex_65.hex_40.Thm_DynApproxIdx_Main_RangeTree_RAM_radix_bucket_correct
import Theorems.hex_c2.hex_34.Thm_DynApproxIdx_Main_native_disjoint_range_table_execution
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace LocalConstruction
theorem xOrder_ids {pts : Points} {i : ℕ} : i ∈ xOrder pts ↔ i < pts.length := by simp [xOrder]

theorem xOrder_nodup (pts : Points) : (xOrder pts).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_range)


end LocalConstruction
namespace LocalConstruction
open DynBrooks

@[simp] theorem catalog_length (pts : Points) (l b : ℕ) :
    (catalog pts l b).length = min (2^l) (pts.length-b*2^l) := by simp [catalog,xOrder]

theorem catalog_mem_lt {pts : Points} {l b i : ℕ} (hm : i ∈ catalog pts l b) : i < pts.length :=
  xOrder_ids.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_mergeSort.mp hm)))

theorem full_nextLive {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) (j : ℕ) :
    nextLive ids S j = succID ids j := by
  classical
  by_cases inside : j+1 < ids.length
  · have hm := all _ (List.getElem_mem inside)
    simp only [nextLive,succID,List.drop_eq_getElem_cons inside,List.find?_cons, hm,decide_true,
      List.getElem?_eq_getElem inside]
  · have le : ids.length ≤ j+1 := by omega
    simp [nextLive,succID,List.drop_eq_nil_of_le le,List.getElem?_eq_none le]

theorem full_occupied {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) {k r : ℕ}
    (inside : r*2^k < ids.length) : occupied ids S k r = 1 := by
  classical
  have len : 0 < ((ids.drop (r*2^k)).take (2^k)).length := by
    simp only [List.length_take,List.length_drop]; have := Nat.two_pow_pos k; omega
  let piece := (ids.drop (r*2^k)).take (2^k)
  have mem := List.getElem_mem len
  exact if_pos ⟨piece[0],mem,all _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))⟩


end LocalConstruction
namespace LocalConstruction
open DynBrooks

theorem bucket_layout_ok {pts m} (h : BucketLayout m pts) : Layout m pts {i | i < pts.length} := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro l hl b hb
  obtain ⟨slots,bits⟩ := h.2.2.2 l hl b hb
  rw [radix_bucket_correct] at slots bits
  have all (i) (hm : i ∈ catalog pts l b) : i ∈ {i | i < pts.length} := catalog_mem_lt hm
  refine ⟨fun j i hj => ?_,fun k hk r hr => ?_⟩
  · obtain ⟨a,b,c⟩ := slots j i hj
    exact ⟨a,b,fun _ => c.trans (full_nextLive all j).symm⟩
  · exact (bits k hk r hr).trans (full_occupied all hr).symm

theorem sameStreams {c:Cmd} {R n:ℕ} {s t:NatState} (steps:BEval R c s n t) (clean:silent c=true)
    (xs ys:List ℕ):BEval R c (transcripts s xs ys) n (transcripts t xs ys) := by
  induction steps with
  | skip=>exact .skip _
  | set ok=>exact .set ok
  | store a b e=>exact .store a b e
  | read =>contradiction
  | write =>contradiction
  | seq a b ia ib=>exact .seq (ia (Bool.and_eq_true_iff.mp clean).1) (ib (Bool.and_eq_true_iff.mp clean).2)
  | yes ok test next ih=>exact .yes ok test (ih (Bool.and_eq_true_iff.mp clean).1)
  | no ok test next ih=>exact .no ok test (ih (Bool.and_eq_true_iff.mp clean).2)
  | stop ok test=>exact .stop ok test
  | more ok test body tail ib it=>exact .more ok test (ib clean) (it clean)
private noncomputable instance decRoom (c:Cmd) : Decidable c.room := by
  induction c <;> simp only [Cmd.room] <;> infer_instance
end LocalConstruction
open LocalConstruction

theorem solution :
    ∃ B:ℕ,∀ (pts:Points) (base bank σ w pc:ℕ) (s t:NatState) (P:Program)
      (ω:ℕ→BitVec w) (st:Config w), BoundedWords (pointWords pts) σ → Columns s.mem pts →
      base<cap σ → bank<cap σ → (8*((embedCmd prepare).degree+1))*Nat.clog 2 (σ+3) ≤ w →
      st.pc=pc → At P pc ((embedCmd prepare).emit.code pc) → Matches t (view st) → Image base bank s t →
      ∃ (j:ℕ) (v q:NatState), j ≤ B*(pts.length+1)*H pts.length ∧
        (run P ω st j).pc=pc+(embedCmd prepare).emit.size ∧ Matches q (view (run P ω st j)) ∧
        Image base bank v q ∧ Layout v.mem pts {i | i<pts.length} ∧ v.input=s.input ∧ v.output=s.output ∧
        (∀other,other≠bank → ∀a,(run P ω st j).mem (cell base other a)=st.mem (cell base other a)) ∧
        (∀i<j,¬IsCompleted P (run P ω st i)) ∧
        ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  obtain ⟨X,hx⟩:=sort_identifiers_by_x
  obtain ⟨Y,hy⟩:=prepare_compressed_y_order
  obtain ⟨Z,hz⟩:=scatter_catalogs_by_node
  let factor:=(embedCmd prepare).emit.size+2
  refine ⟨factor*(1+X+Y+Z),?_⟩
  intro pts base bank σ w pc s t P ω st hw columns baseFit bankFit wide entry code start image
  let zeroed:=transcripts s [] []
  let v0:=zeroed.put 5 pts.length
  have nfit:pts.length<cap σ:=by
    have le:=hw pts.length (by simp [pointWords])
    have big:=Nat.pow_le_pow_right (by omega : 0<σ+3) (by decide : 1≤8)
    unfold cap; simp only [pow_one] at big;omega
  have setup:BEval (cap σ) (.set 5 (.reg 4)) zeroed 1 v0:=by
    change BEval _ _ zeroed 1 (zeroed.put 5 pts.length)
    rw [←columns.1];exact .set ⟨Or.inl (by decide),columns.1 ▸ nfit⟩
  have prep:InputPrefix pts pts.length v0:=by
    refine ⟨le_rfl,?_,?_,by simp [v0,zeroed,transcripts,NatState.put],rfl,?_⟩
    · simpa [v0,zeroed,transcripts,NatState.put] using columns.1
    · simp [v0,NatState.put]
    · intro i hi
      have ne (f:ℕ):addr f 0 0 i≠5:=by unfold addr;omega
      simpa [v0,zeroed,transcripts,NatState.put,Function.update_of_ne (ne 0),
        Function.update_of_ne (ne 1),Function.update_of_ne (ne 7)] using columns.2 i hi
  obtain ⟨nx,ux,tx,cx,sx⟩:=hx pts σ hw v0 prep
  obtain ⟨ny,uy,ty,cy,sy⟩:=hy pts σ hw ux sx
  obtain ⟨nz,uz,tz,cz,_,sz⟩:=hz pts σ hw uy sy
  have tr:BEval (cap σ) prepare zeroed (1+(nx+(ny+(nz+0)))) uz:=.seq setup (.seq tx (.seq ty (.seq tz (.skip _))))
  let v:=transcripts uz s.input s.output
  have ambient:BEval (cap σ) prepare s _ v:=sameStreams tr (by decide) s.input s.output
  have room:(embedCmd prepare).room:=by decide
  obtain ⟨j,q,_,iq,fr,time,stop,matchQ,other,inside,frame⟩:=
    native_disjoint_range_table_execution prepare base bank σ w pc _ s v t P ω st (by decide) room baseFit bankFit wide ambient image entry code start
  refine ⟨j,v,q,?_,stop,matchQ,iq,bucket_layout_ok sz,rfl,rfl,other,inside,frame⟩
  have positive:1 ≤ H pts.length:=by simp [H]
  have budget:1+(nx+(ny+(nz+0))) ≤ (1+X+Y+Z)*(pts.length+1)*H pts.length:=by
    simp only [Nat.add_mul,one_mul];have:=Nat.le_mul_of_pos_right (pts.length+1) positive;omega
  exact time.trans (by simpa only [factor,Nat.mul_assoc] using Nat.mul_le_mul_left factor budget)
