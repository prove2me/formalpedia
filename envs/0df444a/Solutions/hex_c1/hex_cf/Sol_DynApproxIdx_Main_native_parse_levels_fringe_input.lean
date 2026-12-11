-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_fringe_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T10:59:52.597031+00:00
-- url     : https://prove2.me/submissions/dae8d5f1-77ed-4b39-b887-a30278e5b0ab

import Definitions.hex_f0.hex_2d.Def_DynApproxIdx_Main_NativeParseLevels

open DynApproxIdx.Main DynApproxIdx.Main.NativeParseLevels

theorem solution : NativeParseLevels.Spec := by
  intro ops arenas D H top U rows xs dones decs names s j i bo bn before after w side img hj a ctl hi hb ha bandO bandN bo3 bn3 dis wo wn edges
  obtain ⟨en,cap,lim,ht,ext,gap,pl,up,bot,st,dict,tr,rd,ms,fa⟩:=img.levels j hj
  exact ⟨ctl,en,hj,img.directory,img.sourceFloor,cap,lim,ht,pl,hi,hb,ha,ext,gap,up,bot,dict,tr,rd,ms,fa,
    bandO,bandN,bo3,bn3,dis,wo,wn,edges⟩
