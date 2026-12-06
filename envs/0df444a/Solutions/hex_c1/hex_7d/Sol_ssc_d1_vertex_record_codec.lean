-- Prove2me | solution 1 for ssc_d1_vertex_record_codec
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:25.675964+00:00
-- url     : https://prove2.me/submissions/d9b7b3ec-8a34-4dac-8197-155bd37fb0fd

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
import Theorems.hex_d6.hex_fc.Thm_ssc_d1_packet_binary


theorem solution (l r d k : ℕ) (z : Ssc.D1.VertexRecord l r d k) (tail : List Bool) :
    Ssc.D1.VertexRecord.parse l r d k (z.write++tail)=some (z,tail) := by
  cases z with
  | left i => simp [Ssc.D1.VertexRecord.write,Ssc.D1.VertexRecord.parse,Ssc.D1.TapeCodec.natural_exact _ _,i.isLt]
  | right i => simp [Ssc.D1.VertexRecord.write,Ssc.D1.VertexRecord.parse,Ssc.D1.TapeCodec.natural_exact _ _,i.isLt]
  | packet v m T =>
    have ok := (ssc_d1_packet_binary d k v m).2.1 T tail
    simp [Ssc.D1.VertexRecord.write,Ssc.D1.VertexRecord.parse,List.append_assoc,Ssc.D1.TapeCodec.natural_exact _ _,ok]
