-- Prove2me | solution 1 for DynApproxIdx.Main.fixed_scale_native_edit_and_query_handlers
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T09:33:40.69687+00:00
-- url     : https://prove2.me/submissions/48a85e4c-85ba-4211-b480-4c12e3cb9432
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f1.hex_5a.Def_DynApproxIdx_Main_NativeFixedScaleHandlers
import Theorems.hex_71.hex_3d.Thm_DynApproxIdx_Main_native_good_path_support
import Theorems.hex_3f.hex_77.Thm_DynApproxIdx_Main_native_fallback_ledger_operations
import Theorems.hex_32.hex_85.Thm_DynApproxIdx_Main_native_fallback_ledger_stable

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.FixedScaleDispatch (startPc commitPc)
open DynApproxIdx.Main.NativeGoodPathSupport (combined)

theorem solution : NativeFixedScaleHandlers.UniformSupport := by
  obtain ⟨c,c1,e,hB⟩:=native_good_path_support
  refine ⟨c,c1,e,fun b hb=>?_⟩
  obtain ⟨levels,power,hB2⟩:=hB b hb
  refine ⟨levels,power,fun d₀ C₀ hC=>?_⟩
  obtain ⟨goodEdit,goodQuery,K,d,real⟩:=hB2 d₀ C₀ hC
  refine ⟨NativeInstallUpdateHandlers.updates (commitPc (startPc levels power)) goodEdit,
    fun hard=>NativeFixedScaleResidualHandler.handler NativeFallbackEditFrame.base hard (commitPc (startPc levels power)) goodQuery,
    K,d,?_⟩
  obtain ⟨K0,dd,dw,CK,rest⟩:=real
  refine ⟨K0,dd,dw,CK,fun k hk s σ hσ w hw=>?_⟩
  obtain ⟨h1,h2,h3,sc,M,X,E,N,C,good,goodImage,fits,room,ovh,meas,stab,init,ops⟩:=rest k hk s σ hσ w hw
  refine ⟨h1,h2,h3,good,fun η=>combined (goodImage η) (η∉good) sc M X E N C,meas,?_,?_,?_⟩
  · intro η es ts coins a a' h agree
    rcases h with g|⟨bad,fb⟩
    · exact Or.inl (stab η es ts coins a a' g agree)
    · exact Or.inr ⟨bad,native_fallback_ledger_stable w sc M X E N C es.length ts a a' fb agree⟩
  · intro η z hz hc
    exact Or.inl (init η z hz hc)
  · intro η i o v hσi inv
    have img := inv.2.2.2
    rcases img with g|⟨bad,fb⟩
    · exact ops η i o v hσi inv g
    · exact native_fallback_ledger_operations levels power goodEdit goodQuery k σ w sc M X E N C _ η (η∈good) _ _ i o v
        (fits i o hσi) bad (fun es ts coins m h=>Or.inr ⟨bad,h⟩) room ovh inv fb
