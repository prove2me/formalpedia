-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_keep_others
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:07:15.631631+00:00
-- url     : https://prove2.me/submissions/e55fe080-3db8-4653-8504-794058b14b41

import Definitions.hex_95.hex_1b.Def_DynApproxIdx_Main_NativeParseLevelsKeep
import Theorems.hex_6d.hex_e0.Thm_DynApproxIdx_Main_native_lookup_ready_frame
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_63.hex_b4.Thm_DynApproxIdx_Main_native_transport_query_measured_health

open DynApproxIdx.Main DynApproxIdx.Main.NativeParseLevelsKeep
open DynApproxIdx.Main.FixedScaleController (rowAddress rowAt header)
open DynApproxIdx.Main.DirectoryParseRepair (minSource passCell)
open DynApproxIdx.Main.NativeParseLevels (arenaAt doneAt)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)

set_option maxRecDepth 100000 in
theorem regLow : ∀ c∈NativeMeasuredSplice.registers,c < 128 := by
  simp only [NativeMeasuredSplice.registers,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs];decide

set_option maxRecDepth 100000 in
theorem regsLow : ∀ c∈NativeReplacementTree.regs,c < 128 := by
  simp only [NativeReplacementTree.regs,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs];decide

theorem placedLo {B R top : ℕ} {m : ℕ → ℕ} {p : ℕ} {t : SignatureArena.Bin} (h : SignatureArena.placed B R top m p t) :
    128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> (rw [SignatureArena.placed] at h;exact ⟨h.1,h.2.1⟩)

theorem solution : NativeParseLevelsKeep.Spec := by
  classical
  intro ops arenas D H top U rows xs dones decs names s d j words x done img hj sep high fit highRoots out dones' l hl hne
  dsimp only
  have sepL := sep l hl j hj
  have sepJ := sep j hj l hl
  obtain ⟨sub,_,_,_,_,res,keepRows,frame⟩:=out
  obtain ⟨en,cap,lim,_,_,_,_,_,_,st,dict,tr,rd,ms,_⟩:=img.levels l hl
  obtain ⟨enj,_,limj,_,_,_,_,_,_,_,_,_,_,_,_⟩:=img.levels j hj
  have msD : minSource D H ≤ top := img.sourceFloor
  have hD : 160 ≤ D := img.directory
  set a:=arenaAt ops arenas l with ha
  set aj:=arenaAt ops arenas j with haj
  set dn:=doneAt ops dones' l with hdn
  have U128 : 128 ≤ U := by have := en.2.1;omega
  have Cl : a.limit ≤ a.C := en.2.2.1
  have Cj : aj.limit ≤ aj.C := enj.2.2.1
  have Jj := enj.2.2.2.1
  unfold minSource at msD
  have low : ∀ c,minSource D H ≤ c → c < top → d.mem c=s.mem c := by
    intro c h1 h2
    unfold minSource at h1
    refine frame c (by omega) (by unfold passCell;omega) (by simp [header];omega) (by unfold rowAddress;omega)
      (by unfold rowAddress;omega) ?_
    intro hc
    rcases hc with hc|hc|hc
    · rcases hc with hr|hr|hr|hr
      · have := regLow c hr;omega
      · omega
      · unfold base at hr;omega
      · unfold base at Jj;omega
    · have := regsLow c hc;omega
    · simp at hc;omega
  have comp : ∀ q k,q < a.limit → k < 32 →
      (NativeParseInfo.kind (ops l)=NativeParseInfo.kind (ops j) → q < top) →
      d.mem (base a.C q+k)=s.mem (base a.C q+k) := by
    intro q k hq hk same
    have big : U ≤ base a.C q+k := by unfold base;omega
    refine frame _ (by omega) (by unfold passCell;omega) (by simp [header];omega) (by unfold rowAddress;omega)
      (by unfold rowAddress;omega) ?_
    intro hc
    rcases hc with hc|hc|hc
    · rcases hc with hr|hr|hr|hr
      · have := regLow _ hr;omega
      · omega
      · by_cases hk' : NativeParseInfo.kind (ops l)=NativeParseInfo.kind (ops j)
        · have hA : a=aj := by rw [ha,haj];unfold arenaAt;rw [hk']
          have := same hk'
          rw [hA] at hr big hq;unfold base at hr;omega
        · rcases sepL.2 hk' with h|h
          · unfold base at h hr;omega
          · unfold base at h hr;omega
      · have := sepJ.1;unfold base at this hr;omega
    · have := regsLow _ hc;omega
    · simp at hc;omega
  have rowEq : d.mem (rowAddress D l)=s.mem (rowAddress D l) := by
    have h1 := keepRows l hl hne (rows l) st ⟨0,by norm_num⟩
    have h2 := st ⟨0,by norm_num⟩
    simp at h1 h2;rw [h1,h2]
  have frames : NativeSignatureReachabilityTransport.Frames s.mem d.mem (SignatureProvenance.optional s (rowAddress D l) (xs l)) := by
    intro p hp k hk
    have hlo := highRoots l hl p hp
    have hp' : p+13 ≤ top := by
      cases hx : xs l with
      | none => simp [hx,SignatureProvenance.optional] at hp
      | some t =>
        rw [hx] at hp dict
        exact ((native_transport_signature_reachable_records.2.1 _ _ _ _ _ _ dict) p hp).2
    exact low _ (by omega) (by omega)
  obtain ⟨placedD,optEq⟩:=native_transport_signature_reachable_records.2.2 _ _ top _ (top+words) _ _ s d (xs l) dict le_rfl
    (by omega) rowEq frames
  have doneEq : dn=if NativeParseInfo.kind (ops l)=NativeParseInfo.kind (ops j) then done else doneAt ops dones l := by
    rw [hdn];unfold doneAt
    by_cases h : NativeParseInfo.kind (ops l)=NativeParseInfo.kind (ops j)
    · simp [h,dones']
    · simp [h,dones',Function.update_of_ne h]
  have below : ∀ q∈doneAt ops dones l,q < a.limit ∧ q < top := by
    intro q hq
    obtain ⟨t,pl,_⟩:=tr.1 q hq
    have := placedLo pl;omega
  refine ⟨keepRows l hl hne (rows l) st,by omega,placedD,?_,?_,?_,optEq⟩
  · rw [doneEq]
    split_ifs with h
    · have hA : a=aj := by rw [ha,haj];unfold arenaAt;rw [h]
      rw [hA,h];exact res.2.2.2.1
    · exact native_transport_query_measured_health _ _ (minSource D H) top (top+words) _ s d tr (by omega) (by omega)
        (fun p hp=>high _ p hp) (fun c h1 h2=>low c h1 h2)
        (fun p hp k hk=>comp p k hp (by omega) (fun e=>absurd e h))
  · rw [doneEq]
    cases hx : xs l with
    | none => simp [NativeMeasuredSplice.rootReady]
    | some t =>
      rw [hx] at rd
      simp only [NativeMeasuredSplice.rootReady] at rd ⊢
      rw [rowEq]
      split_ifs with h
      · apply sub;unfold doneAt at rd ⊢;rw [← h];exact rd
      · exact rd
  · exact native_lookup_ready_frame _ _ top s.mem d.mem _ _ _ tr rd ms rowEq
      (fun q hq k hk=>comp q k (below q hq).1 hk (fun _=>(below q hq).2))
