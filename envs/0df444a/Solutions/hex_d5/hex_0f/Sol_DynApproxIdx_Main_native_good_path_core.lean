-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_path_core
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T10:53:45.312169+00:00
-- url     : https://prove2.me/submissions/2e032269-f41e-42e6-8989-dbda86bca4d9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_91.hex_44.Def_DynApproxIdx_Main_NativeGoodPathCore
import Theorems.hex_57.hex_f6.Thm_DynApproxIdx_Main_native_good_handler_core
import Theorems.hex_28.hex_3b.Thm_DynApproxIdx_Main_native_fallback_reentry
import Theorems.hex_dc.hex_17.Thm_DynApproxIdx_Main_native_fallback_fits
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
import Theorems.hex_06.hex_1b.Thm_DynApproxIdx_Main_native_install_fixed_scale_update_handlers
import Theorems.hex_37.hex_c8.Thm_DynApproxIdx_Main_native_install_fixed_scale_residual_handlers

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc commitPc)
open DynApproxIdx.Main.FixedScaleController (observe)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell gateTime)
open DynApproxIdx.Main.NativeGoodHandlerCore (Step slotPc AfterGate Reentry)
open DynApproxIdx.Main.NativeAssembleFixedScale (RunHandler)

theorem runAdd {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (a b : ℕ) :
    run P η c (a+b)=run P η (run P η c a) b := by
  unfold run;rw [add_comm,Function.iterate_add_apply]

theorem leMono {x y : ℕ∞} {b : ℝ} (h : LeReal x b) (le : y ≤ x) : LeReal y b := by
  obtain ⟨m,rfl,hm⟩:=h
  have fin : y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) le
  obtain ⟨n,rfl⟩:=ENat.ne_top_iff_exists.mp fin
  exact ⟨n,rfl,le_trans (by exact_mod_cast (ENat.natCast_le_natCast.mp le)) hm⟩

theorem compose {w : ℕ} {R : Program} {η : ℕ→BitVec w} {I : ℕ → Config w → Prop} {bad good : Prop}
    {reentry : Config w → Prop} {i k : ℕ} {T : List ℕ} {o : DynApproxIdx.Main.Op} {space budget : ℝ} {u : Config w} {g : ℕ}
    (early : ∀ j<g,¬IsCompleted R (run R η u j)) (sp : ∀ j≤g,LeReal (usedCells (run R η u j)) space)
    (gt : g ≤ gateTime) (outg : (run R η u g).output=u.output)
    (st : Step R η I bad good reentry i k T o space (budget-gateTime) (run R η u g))
    (hand : ∀ c₁,(∀ j<c₁,¬IsCompleted R (run R η u j)) → (∀ j≤c₁,LeReal (usedCells (run R η u j)) space) →
      (run R η u c₁).output=u.output → bad → reentry (run R η u c₁) → RunHandler R η I i k T o space budget good u) :
    RunHandler R η I i k T o space budget good u := by
  obtain ⟨cost,e1,s1,br⟩:=st
  have at_ (j : ℕ) : run R η u (g+j)=run R η (run R η u g) j := runAdd _ _ _ _ _
  have earlyAll : ∀ j<g+cost,¬IsCompleted R (run R η u j) := by
    intro j hj
    by_cases h : j < g
    · exact early j h
    · obtain ⟨j',rfl⟩:=Nat.exists_eq_add_of_le (not_lt.mp h)
      rw [at_];exact e1 j' (by omega)
  have spAll : ∀ j≤g+cost,LeReal (usedCells (run R η u j)) space := by
    intro j hj
    by_cases h : j ≤ g
    · exact sp j h
    · obtain ⟨j',rfl⟩:=Nat.exists_eq_add_of_le (le_of_lt (not_le.mp h))
      rw [at_];exact s1 j' (by omega)
  rcases br with ⟨out,done,I1,o1,ok,tm⟩|⟨b,o1,re⟩
  · refine ⟨g+cost,out,by rw [at_];exact done,earlyAll,spAll,by rw [at_];exact I1,by rw [at_,o1,outg],ok,fun gd=>?_⟩
    have := tm gd
    have hg : (g : ℝ) ≤ gateTime := by exact_mod_cast gt
    push_cast;linarith
  · exact hand (g+cost) earlyAll spAll (by rw [at_,o1,outg]) b (by rw [at_];exact re)

theorem solution : NativeGoodPathCore.Spec := by
  obtain ⟨c,c1,e,hB⟩:=native_good_handler_core
  refine ⟨c,c1,e,fun b hb=>?_⟩
  obtain ⟨levels,power,hB2⟩:=hB b hb
  refine ⟨levels,power,fun d₀ C₀ hC=>?_⟩
  obtain ⟨goodEdit,goodQuery,K,d,real⟩:=hB2 d₀ C₀ hC
  refine ⟨goodEdit,goodQuery,K,d,?_⟩
  obtain ⟨K0,dd,dw,fw,CK,rest⟩:=real
  refine ⟨K0,dd,dw,fw,CK,fun k hk s σ hσ w hw=>?_⟩
  obtain ⟨h1,h2,h3,X,E,C,good,goodImage,room,ovh,meas,stab,init,flag0,ops⟩:=rest k hk s σ hσ w hw
  refine ⟨h1,h2,h3,X,E,C,good,goodImage,room,ovh,meas,stab,init,fun η i o v hσi inv gi=>?_⟩
  have fits := native_fallback_fits k s σ w d hk hσ fw hw i o hσi
  obtain ⟨dRoom,hops⟩:=ops η i o v hσi inv gi
  have flagV : (v.mem flagCell).toNat=0 := flag0 η _ _ _ _ gi
  obtain ⟨_,wpos,gateW,_⟩:=fits.width
  have flagCap : flagCell < cap (s+maxLen k σ+maxWord σ) := by
    unfold cap;exact lt_of_lt_of_le (by decide : flagCell < 3^8) (Nat.pow_le_pow_left (by omega) 8)
  let R:=NativeFallbackQueryOperation.machineOf levels power goodEdit goodQuery
  refine ⟨dRoom,?_,?_⟩
  · intro notQ u hand
    have dn : ∀ κ P,o=.qry κ P → directCount k (textAt σ i).length P.length κ=none :=
      fun κ P h=>absurd h (notQ κ P)
    obtain ⟨gRoom,step⟩:=hops u hand dn
    have codeU := (native_install_fixed_scale_update_handlers levels power goodEdit goodQuery).1
    have hu : u.pc=endPc (startPc levels power) ∧ (u.mem flagCell).toNat=0 := by
      obtain ⟨⟨_,_,_,rest⟩,_,_⟩:=hand
      cases o with
      | ins p a => exact ⟨rest.1,by rw [rest.2.2.2.2.2 flagCell (by decide)];exact flagV⟩
      | del p => exact ⟨rest.1,by rw [rest.2.2.2.2 flagCell (by decide)];exact flagV⟩
      | qry κ P => exact absurd rfl (notQ κ P)
    obtain ⟨g,gb,gpc,gin,gout,gmem,gearly,gpeak⟩:=native_select_rejected_query_path (s+maxLen k σ+maxWord σ) w flagCell
      (endPc (startPc levels power)) (NativeInstallUpdateHandlers.rejectedEntry (endPc (startPc levels power)) goodEdit)
      false R η u (observe u) (by decide) flagCap wpos gateW hu.1 codeU ⟨fun _ _=>rfl,rfl,rfl⟩ (by simpa [observe] using hu.2)
    have after : AfterGate u (run R η u g) (slotPc levels power goodEdit o) := by
      refine ⟨?_,gin,gout,(gpeak g le_rfl).1,gmem⟩
      cases o with
      | ins p a => simpa [slotPc,NativeInstallUpdateHandlers.goodEntry] using gpc
      | del p => simpa [slotPc,NativeInstallUpdateHandlers.goodEntry] using gpc
      | qry κ P => exact absurd rfl (notQ κ P)
    exact compose gearly (fun j hj=>leMono gRoom (gpeak j hj).2) gb gout (step _ after)
      (fun c₁ e1 s1 o1 bad re=>native_fallback_reentry levels power goodEdit goodQuery k σ w _ _ X E _ C _ η _ _ _ i o u
        (run R η u c₁) c₁ fits bad
        (fun es ts coins m h=>Or.inr ⟨bad,h⟩) room dn rfl e1 s1 o1 re.1 re.2.1 re.2.2)
  · intro κ P ho direct u hand
    subst ho
    have dn : ∀ κ' P',DynApproxIdx.Main.Op.qry κ P=.qry κ' P' → directCount k (textAt σ i).length P'.length κ'=none := by
      intro κ' P' h;cases h;exact direct
    obtain ⟨gRoom,step⟩:=hops u hand dn
    have codeQ := (native_install_fixed_scale_residual_handlers levels power NativeFallbackEditFrame.base
      (NativeInstallUpdateHandlers.updates (commitPc (startPc levels power)) goodEdit) goodQuery).gate
    have hu : u.pc=NativeFallbackQueryOperation.hardPc levels power goodEdit ∧ (u.mem flagCell).toNat=0 := by
      obtain ⟨⟨_,_,_,rest⟩,_,_⟩:=hand
      simp only [direct] at rest
      exact ⟨rest.1,by rw [rest.2.2.2.2 flagCell (by decide)];exact flagV⟩
    obtain ⟨g,gb,gpc,gin,gout,gmem,gearly,gpeak⟩:=native_select_rejected_query_path (s+maxLen k σ+maxWord σ) w flagCell
      (NativeFallbackQueryOperation.hardPc levels power goodEdit)
      (NativeFixedScaleResidualHandler.rejected (NativeFallbackQueryOperation.hardPc levels power goodEdit) goodQuery)
      false R η u (observe u) (by decide) flagCap wpos gateW hu.1 codeQ ⟨fun _ _=>rfl,rfl,rfl⟩ (by simpa [observe] using hu.2)
    have after : AfterGate u (run R η u g) (slotPc levels power goodEdit (.qry κ P)) :=
      ⟨by simpa [slotPc] using gpc,gin,gout,(gpeak g le_rfl).1,gmem⟩
    exact compose gearly (fun j hj=>leMono gRoom (gpeak j hj).2) gb gout (step _ after)
      (fun c₁ e1 s1 o1 bad re=>native_fallback_reentry levels power goodEdit goodQuery k σ w _ _ X E _ C _ η _ _ _ i _ u
        (run R η u c₁) c₁ fits bad
        (fun es ts coins m h=>Or.inr ⟨bad,h⟩) room dn rfl e1 s1 o1 re.1 re.2.1 re.2.2)
