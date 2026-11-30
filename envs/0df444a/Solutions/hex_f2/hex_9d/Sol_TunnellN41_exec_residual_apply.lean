-- Prove2me | solution 1 for TunnellN41.exec_residual_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:12:21.086143+00:00
-- url     : https://prove2.me/submissions/086a671e-9e48-4213-bb79-f6bffd10b6fc

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution

set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution {n : ℤ} (hnpos : 0 < n) (hsq : Squarefree n)
    (fb : TunnellMap.AResidual n) (s : TunnellMap.BResidual n) (q : TunnellMap.BRep n)
    (hq : q.1 = s.1.1) :
    TunnellMap.paperTunnellMapExec hnpos hsq fb q =
      (TunnellMap.RecordDA.residualMapExec hnpos hsq fb s).1 := by
  have hodd : Odd s.1.1.z := s.1.2.2
  have hz : ¬ q.1.z % 2 = 0 := by
    rw [hq]
    obtain ⟨k, hk⟩ := hodd
    omega
  have hd : ¬ TunnellMap.SourceUsedTriple q.1 := by
    rw [hq]
    exact fun hc => s.2 ((TunnellMap.directSourceUsed_iff s.1).mpr hc)
  let qOdd : TunnellMap.BOddRep n := ⟨q.1, q.2, Int.odd_iff.mpr (by omega)⟩
  rw [TunnellMap.paperTunnellMapExec, dif_neg hz]
  change TunnellMap.oddMapExec hnpos hsq fb qOdd = _
  rw [TunnellMap.oddMapExec, dif_neg hd]
  congr 2
  exact Subtype.ext (Subtype.ext hq)
end TunnellN41
