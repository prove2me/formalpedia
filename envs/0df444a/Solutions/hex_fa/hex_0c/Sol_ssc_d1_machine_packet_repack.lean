-- Prove2me | solution 1 for ssc_d1_machine_packet_repack
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:55.860305+00:00
-- url     : https://prove2.me/submissions/2cc86925-795f-478a-8e09-1764d0d95673

import Definitions.hex_ee.hex_88.Def_SscEntryEncoding
import Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry
import Theorems.hex_61.hex_ad.Thm_ssc_d1_block_coordinates

open Ssc Ssc.D1 Ssc.WordCode

private def fields {A : Type} {n m} (x : Vector (Vector A m) n) := x.toList.flatMap Vector.toList

private theorem packed (d k p : ℕ) (x : SampleBlock d k p) :
    (TapeCodec.block d k p).write x=(fields x).flatMap (TapeCodec.residue p).write := by
  simp only [TapeCodec.block,TapeCodec.vector,fields,List.flatMap_assoc]

private theorem countFields {A : Type} {n m} (x : Vector (Vector A m) n) : (fields x).length=n*m := by
  have count (l : List (Vector A m)) : (l.flatMap Vector.toList).length=l.length*m := by
    induction l with
    | nil => simp
    | cons a t ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simpa [fields] using count x.toList

private theorem adapted {f : Polynomial ℤ} (mon : f.Monic) (d k p q : ℕ) (dim : f.natDegree=d+1)
    (hp : 0<p) (x : SampleBlock d k p) :
    let y := freezeEntry mon (k+1) p (RingCode.decodeTower f p x)
    RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) y)=
      x.map (fun r=>r.map (fun v=>(v.val:ZMod (2^q)))) := by
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro i hi
  let v : Fin (k+1) := ⟨j,hj⟩
  let u : Fin (d+1) := ⟨i,hi⟩
  have fr := (ssc_d1_frozen_entry mon (by omega) (k+1) p (RingCode.decodeTower f p x)).2 q j hj i (by omega)
  have coeff := ssc_d1_block_coordinates mon d k p dim hp x v u
  change towerCoordinate (mon.map _) (k+1) (RingCode.decodeTower f p x) j i=(x.get v).get u at coeff
  rw [coeff] at fr
  have entry_ : (x.get v).get u=x[j][i] := rfl
  rw [entry_] at fr
  simpa only [RingCode.encodeTower,Vector.getElem_ofFn,Vector.getElem_map] using fr

/-- Convert a stored packet from its creation precision to its current precision using
the exact coordinate representatives that define the frozen entry. -/
theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k p q : ℕ) (dim : f.natDegree=d+1)
    (hp : 0<p) (x : SampleBlock d k p) (tail : List Bool) (s : Store 11)
    (raw : s 0=(TapeCodec.block d k p).write x++tail) (old : (s 1).length=p) (new_ : (s 2).length=q)
    (ambient : (s 3).length=q) (count : (s 4).length=(k+1)*(d+1)) :
    let y := freezeEntry mon (k+1) p (RingCode.decodeTower f p x)
    Repack.program.proc.result s 0=tail ∧ Repack.program.proc.result s 5=(TapeCodec.block d k q).write
      (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) y)) := by
  let xs := (fields x).map (TapeCodec.residue p).write
  have src : s 0=xs.flatten++tail := by simpa only [xs,List.flatten_eq_flatMap,List.flatMap_map,Function.id_comp,id_eq,packed] using raw
  have n : (s 4).length=xs.length := by simp [xs,count,countFields]
  have fixed (y) (hy : y∈xs) : y.length=(s 1).length := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    simp [TapeCodec.residue,old]
  have word (z : ZMod (2^p)) : Repack.recode q q ((TapeCodec.residue p).write z)=(TapeCodec.residue q).write (z.val:ZMod (2^q)) := by
    rw [Repack.recode,EntryEncoding.resize]
    let w := (TapeCodec.residue q).write (z.val:ZMod (2^q))
    have len : w.length=q := by simp [w,TapeCodec.residue]
    simpa only [List.append_nil,len] using WordChunk.readPrefix w []
  obtain ⟨rest,val⟩ := Repack.run xs tail s src n fixed
  dsimp only
  refine ⟨rest,val.trans ?_⟩
  rw [adapted mon d k p q dim hp x,packed]
  simp [xs,fields,Vector.toList_map,List.map_flatMap,List.flatMap_map,List.flatMap_assoc,Function.comp_def,new_,ambient,word]
