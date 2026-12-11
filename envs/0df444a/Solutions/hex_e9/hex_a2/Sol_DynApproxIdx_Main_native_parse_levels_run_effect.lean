-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_run_effect
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T13:41:22.325486+00:00
-- url     : https://prove2.me/submissions/97e81b49-db98-4859-af27-11de76b54a54

import Definitions.hex_08.hex_15.Def_DynApproxIdx_Main_NativeParseLevelsRunEffect
import Theorems.hex_c1.hex_fc.Thm_DynApproxIdx_Main_native_parse_levels_effect

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeParseLevelsRunEffect
open DynApproxIdx.Main.NativeParseLevels (Image)
open DynApproxIdx.Main.DirectoryParseRepair (minSource highReady)
open DynApproxIdx.Main.NativeParseLevelsKeep (Separated)
open DynApproxIdx.Main.TemporarySideJournal (observe)
open DynApproxIdx.Main.NativeRunEditDirectory (Context)
open DynApproxIdx.Main.NativeRunEditDirectoryOrigin (Effect)

 theorem solution : NativeParseLevelsRunEffect.Spec := by
  intro w K N p W cache c d ops arenas D H U rows xs dones decs names j hi dec name image layout heffect
  rcases heffect with ⟨scan,execution,wo,wn,words,root,so,sn,L',L'',u,v,start,beforeCommit,commitOut,done,
    hscan,hcoin,hmem,hout,hframe,hdict,hd⟩
  have facts := layout scan execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done
  rcases facts with ⟨ready,separated,hj,mode,arena,pass,layers,table,row,old,cursor,room,uhi,scale,bases,oldwin,newwin,hso,hsn,packets,work,journal,log,faithful⟩
  have result := native_parse_levels_effect w N (NativeEditDirectoryStep.bodyAt K.pc p.op) p W cache K.P K.ω c
      (run K.P K.ω c scan) execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done
      ops arenas D H U rows xs dones decs names j hi dec name image hmem ready separated hj
      mode arena pass layers table row old cursor room uhi scale bases oldwin newwin hso hsn packets work journal log hout hframe faithful
  rcases result with ⟨im, high⟩
  refine ⟨scan,execution,wo,wn,words,root,so,sn,L',L'',u,v,start,beforeCommit,commitOut,done,hscan,hout,hframe,?_,high⟩
  have obs : observe d = observe (run K.P K.ω (run K.P K.ω c scan) execution) := by
    rw [hd]
    rfl
  rw [obs]
  exact im
