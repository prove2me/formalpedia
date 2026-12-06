-- Prove2me | solution 1 for ssc_d1_packet_chunk_sum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:30.289645+00:00
-- url     : https://prove2.me/submissions/bbbb1a73-4e11-4e8d-9727-18793f70513b

import Definitions.hex_aa.hex_c9.Def_SscChunkChoice
import Theorems.hex_82.hex_23.Thm_ssc_d1_packet_choice_sum

open Ssc Ssc.D1

private def widenChoice (r m w : ℕ) (bound : m+1≤2^w) :
    (Fin r→Fin (m+1)) ↪ (Fin r→Fin (2^w)) where
  toFun f i := (f i).castLE bound
  inj' := by intro a b eq; funext i; apply Fin.ext; exact congrArg (fun x=> (x i).val) eq

/-- The bit counter can be read in equally wide blocks, one block per row. Ignoring
codes outside the range of modes leaves exactly the desired packet coefficient. -/
theorem solution {R : Type} [CommSemiring R] {m : ℕ} (rows : List (R × (Fin m→R)))
    (target : Fin m→ℕ) (w : ℕ) (room : m+1≤2^w) :
    let r := rows.length
    (∑ j : Fin (2^(r*w)), ((ChunkChoice.read (r:=r) (m:=m) w (ChunkChoice.digits (r*w) j.val)).map
      (packetChoice rows target)).getD 0)=packetCoeff rows target := by
  classical
  let r := rows.length
  let f := packetChoice rows target
  let code := fun j : Fin (2^(r*w))=>((ChunkChoice.read (r:=r) (m:=m) w (ChunkChoice.digits (r*w) j.val)).map f).getD 0
  let e := ChunkChoice.ranks r w
  let g := fun x : Fin r→Fin (2^w)=>code (e x)
  let embed := widenChoice r m w room
  have expansion (x : Fin r→Fin (2^w)) : ChunkChoice.digits (r*w) (e x).val=ChunkChoice.chunks x := by
    change ChunkChoice.digits (r*w) (bitsValue (ChunkChoice.chunks x))=_
    exact (congrArg (fun n=>ChunkChoice.digits n (bitsValue (ChunkChoice.chunks x))) (ChunkChoice.chunksLength x).symm).trans (ChunkChoice.reencode _)
  have valid (x : Fin r→Fin (m+1)) : g (embed x)=f x := by
    change ((ChunkChoice.read _ (ChunkChoice.digits _ (e (embed x)).val)).map f).getD 0=_
    rw [expansion,ChunkChoice.readChunks,dif_pos (show ∀ i,((embed x) i).val<m+1 from fun i=>(x i).isLt)]; rfl
  have restrict : (Finset.univ.map embed).sum g=(Finset.univ : Finset (Fin r→Fin (2^w))).sum g := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ absent
    have invalid : ¬∀ i,(x i).val<m+1 := by
      intro all_
      exact absent (Finset.mem_map.mpr ⟨fun i=>⟨(x i).val,all_ i⟩,Finset.mem_univ _,by ext i; rfl⟩)
    change ((ChunkChoice.read _ (ChunkChoice.digits _ (e x).val)).map f).getD 0=0
    rw [expansion,ChunkChoice.readChunks,dif_neg invalid]; rfl
  change (∑ j,code j)=_
  calc
    _ = ∑ x,g x := (e.sum_comp code).symm
    _ = (Finset.univ.map embed).sum g := restrict.symm
    _ = ∑ x,f x := by rw [Finset.sum_map]; exact Finset.sum_congr rfl (fun x _=>valid x)
    _ = _ := ssc_d1_packet_choice_sum rows target
