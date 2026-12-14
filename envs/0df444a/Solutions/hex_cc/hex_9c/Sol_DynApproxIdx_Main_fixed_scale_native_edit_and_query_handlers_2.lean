-- Prove2me | solution 2 for DynApproxIdx.Main.fixed_scale_native_edit_and_query_handlers
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:28:59.414488+00:00
-- url     : https://prove2.me/submissions/2aecff61-7e0f-4638-a919-9b7f6cfc03c2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_94.hex_ee.Def_DynApproxIdx_Main_NativeGoodHandlerCoreWindow
import Theorems.hex_56.hex_57.Thm_DynApproxIdx_Main_native_good_handler_core_window
import Theorems.hex_28.hex_3b.Thm_DynApproxIdx_Main_native_fallback_reentry
import Theorems.hex_01.hex_6e.Thm_DynApproxIdx_Main_native_fallback_fits_bounded
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
import Theorems.hex_06.hex_1b.Thm_DynApproxIdx_Main_native_install_fixed_scale_update_handlers
import Theorems.hex_37.hex_c8.Thm_DynApproxIdx_Main_native_install_fixed_scale_residual_handlers
import Theorems.hex_3f.hex_77.Thm_DynApproxIdx_Main_native_fallback_ledger_operations
import Theorems.hex_32.hex_85.Thm_DynApproxIdx_Main_native_fallback_ledger_stable
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc commitPc)
open DynApproxIdx.Main.FixedScaleController (observe)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell gateTime)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (Step slotPc AfterGate Reentry)
open DynApproxIdx.Main.NativeAssembleFixedScale (RunHandler)

private theorem runAdd {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (a b : ℕ) :
    run P η c (a+b)=run P η (run P η c a) b := by
  unfold run;rw [add_comm,Function.iterate_add_apply]

private theorem leMono {x y : ℕ∞} {b : ℝ} (h : LeReal x b) (le : y ≤ x) : LeReal y b := by
  obtain ⟨m,rfl,hm⟩:=h
  have fin : y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) le
  obtain ⟨n,rfl⟩:=ENat.ne_top_iff_exists.mp fin
  exact ⟨n,rfl,le_trans (by exact_mod_cast (ENat.natCast_le_natCast.mp le)) hm⟩

private theorem compose {w : ℕ} {R : Program} {η : ℕ→BitVec w} {I : ℕ → Config w → Prop} {bad good : Prop}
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

open DynApproxIdx.Main.NativeFallbackLedger (FallbackAt counted)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory isEdit)
open DynApproxIdx.Main.FixedScaleDispatch (overhead)
open DynApproxIdx.Main.FixedScaleController (header)
open DynApproxIdx.Main.NativeFallbackImage (Fallback Fits windows outside)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.NativeLetterIngress (Edit)

private theorem leRealOf {x : ℕ∞} {n : ℕ} {b : ℝ} (h : x ≤ (n : ℕ∞)) (hb : (n : ℝ) ≤ b) : LeReal x b := by
  have fin : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  obtain ⟨m,rfl⟩:=ENat.ne_top_iff_exists.mp fin
  exact ⟨m,rfl,le_trans (by exact_mod_cast (ENat.natCast_le_natCast.mp h)) hb⟩

private theorem windowCard (U inv M : ℕ) : (windows U inv M).card ≤ 2*M+8 := by
  unfold windows
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (Finset.Ico (NativeEnterRejectedMode.pattern U inv) (NativeEnterRejectedMode.pattern U inv+M))
    (Finset.Ico (NativeEnterRejectedMode.snapshot U inv) (NativeEnterRejectedMode.snapshot U inv+M))
  simp [NativeRawSearchSpace.workspace] at this ⊢
  omega

/-- All nonzero cells: at most the registers, the counter, the windows and the counted cells. -/
private theorem usedBound {w : ℕ} (c : Config w) (U inv M : ℕ) :
    usedCells c ≤ cellsIn c.mem (counted U inv M)+((129+2*M+8 : ℕ) : ℕ∞) := by
  have split := (native_count_cells_by_frame.2.1 w c.mem (counted U inv M))
  unfold usedCells
  rw [split]
  have sub : {a | a∈(counted U inv M)ᶜ ∧ c.mem a ≠ 0} ⊆
      ((insert (header+2) (Finset.range 128 ∪ windows U inv M) : Finset ℕ) : Set ℕ) := by
    intro a ⟨h,_⟩
    simp only [counted,Set.mem_compl_iff,Set.mem_ofPred_eq,not_and,not_not] at h
    by_cases lo : 128 ≤ a
    · by_cases h2 : a=header+2
      · simp [h2]
      · simp [h lo h2]
    · simp;omega
  have hc : cellsIn c.mem (counted U inv M)ᶜ ≤ ((129+2*M+8 : ℕ) : ℕ∞) := calc
    cellsIn c.mem (counted U inv M)ᶜ ≤ ((insert (header+2) (Finset.range 128 ∪ windows U inv M) : Finset ℕ) : Set ℕ).encard :=
        Set.encard_le_encard sub
    _ = ((insert (header+2) (Finset.range 128 ∪ windows U inv M)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((129+2*M+8 : ℕ) : ℕ∞) := by
        have := (Finset.card_union_le (Finset.range 128) (windows U inv M)).trans
          (Nat.add_le_add (le_of_eq (Finset.card_range 128)) (windowCard U inv M))
        have := Finset.card_insert_le (header+2) (Finset.range 128 ∪ windows U inv M)
        exact_mod_cast (by omega : (insert (header+2) (Finset.range 128 ∪ windows U inv M)).card ≤ 129+2*M+8)
  exact add_le_add_right hc _


open DynApproxIdx.Main.NativeGoodPathSupport (combined)

private theorem fitsResidual {sc w M N k i : ℕ} {σ : List DynApproxIdx.Main.Op}
    {o : DynApproxIdx.Main.Op} (fits : NativeFallbackFitsBounded.Fits sc w M N k σ i o)
    (dn : ∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none) :
    NativeFallbackImage.Fits sc w M N k σ i o := by
  refine ⟨fits.index, fits.valid, fits.lengths, fits.letters, ?_, fits.threshold, fits.width⟩
  intro κ P ho
  obtain ⟨letters, paths, short⟩ := fits.query κ P ho
  refine ⟨short ?_, letters, paths⟩
  have residual := dn κ P ho
  cases κ <;> simp only [directCount] at residual <;> split_ifs at residual <;> first | contradiction | omega

private theorem dispatchSpace {sc M X E N C n w : ℕ} {T : List ℕ}
    {v : Config w} {space : ℝ} (fb : NativeFallbackLedger.FallbackAt sc M X E N C n T v.mem)
    (room : ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space) (ovh : overhead ≤ C) :
    LeReal (usedCells v+overhead) space := by
    obtain ⟨U,inv',B,top,t,L,old,_,iN,_,_,_,_,_,cells,_,_,_⟩:=fb
    refine leRealOf (n:=X+n*E+(129+2*M+8)+overhead) ?_ ?_
    · have u := usedBound v U inv' M
      have c2 : cellsIn v.mem (counted U inv' M) ≤ (X : ℕ∞)+(n : ℕ∞)*(E : ℕ∞) := by exact_mod_cast cells
      calc usedCells v+(overhead : ℕ∞) ≤ (X : ℕ∞)+(n : ℕ∞)*(E : ℕ∞)+((129+2*M+8 : ℕ) : ℕ∞)+(overhead : ℕ∞) :=
            add_le_add_left (u.trans (add_le_add_left c2 _)) _
        _ = ((X+n*E+(129+2*M+8)+overhead : ℕ) : ℕ∞) := by push_cast;ring
    · refine le_trans ?_ room
      have := Nat.mul_le_mul_right E iN
      exact_mod_cast (by omega : X+n*E+(129+2*M+8)+overhead ≤ 129+X+N*E+2*M+8+C)

theorem solution : NativeFixedScaleHandlers.UniformSupport := by
  obtain ⟨c,c1,e,hB⟩:=native_good_handler_core_window
  refine ⟨c,c1,e,fun b hb=>?_⟩
  obtain ⟨levels,power,hB2⟩:=hB b hb
  refine ⟨levels,power,fun d₀ C₀ hC=>?_⟩
  obtain ⟨goodEdit,goodQuery,K,d,real⟩:=hB2 d₀ C₀ hC
  refine ⟨NativeInstallUpdateHandlers.updates (commitPc (startPc levels power)) goodEdit,
    fun hard=>NativeFixedScaleResidualHandler.handler NativeFallbackEditFrame.base hard (commitPc (startPc levels power)) goodQuery,
    K,d,?_⟩
  obtain ⟨K0,dd,dw,fw,CK,rest⟩:=real
  refine ⟨K0,dd,dw,CK,fun k hk s σ hσ w hw=>?_⟩

  obtain ⟨h1,h2,h3,X,E,C,good,goodImage,room,ovh,meas,stab,init,flag0,ops⟩:=rest k hk s σ hσ w hw
  let sc:=s+maxLen k σ+maxWord σ
  let M:=maxLen k σ+k+1
  let N:=σ.length
  refine ⟨h1,h2,h3,good,fun η=>combined (goodImage η) (η∉good) sc M X E N C,meas,?_,?_,?_⟩
  · intro η es ts coins a a' h agree
    rcases h with g|⟨bad,fb⟩
    · exact Or.inl (stab η es ts coins a a' g agree)
    · exact Or.inr ⟨bad,native_fallback_ledger_stable w sc M X E N C es.length ts a a' fb agree⟩
  · intro η z hz hc
    exact Or.inl (init η z hz hc)

  intro η i o v hσi inv
  have fits := native_fallback_fits_bounded k s σ w d hk hσ fw hw i o hσi
  rcases inv.2.2.2 with gi | ⟨bad,fb⟩
  case inr =>
    refine ⟨dispatchSpace (v:=v) fb room ovh, ?_, ?_⟩
    · intro notQ
      have dn : ∀ κ P,o=.qry κ P → directCount k (textAt σ i).length P.length κ=none :=
        fun κ P h=>absurd h (notQ κ P)
      exact (native_fallback_ledger_operations levels power goodEdit goodQuery k σ w sc M X E N C
        _ η (η∈good) _ _ i o v (fitsResidual fits dn) bad
        (fun es ts coins m h=>Or.inr ⟨bad,h⟩) room ovh inv fb).edit notQ
    · intro κ P ho direct
      subst ho
      have dn : ∀ κ' P',DynApproxIdx.Main.Op.qry κ P=.qry κ' P' → directCount k (textAt σ i).length P'.length κ'=none := by
        intro κ' P' h;cases h;exact direct
      exact (native_fallback_ledger_operations levels power goodEdit goodQuery k σ w sc M X E N C
        _ η (η∈good) _ _ i _ v (fitsResidual fits dn) bad
        (fun es ts coins m h=>Or.inr ⟨bad,h⟩) room ovh inv fb).query κ P rfl direct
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
        (run R η u c₁) c₁ (fitsResidual fits dn) bad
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
        (run R η u c₁) c₁ (fitsResidual fits dn) bad
        (fun es ts coins m h=>Or.inr ⟨bad,h⟩) room dn rfl e1 s1 o1 re.1 re.2.1 re.2.2)
