-- Prove2me | solution 1 for QSampVerif.HNTest.NativeMeasurement.protocolNativeOriginalGraphProfile_of_lowTail
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-19T12:00:45.935627+00:00
-- url     : https://prove2.me/submissions/34a3af48-843b-4362-99c6-7a7ce552655e

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_b4.hex_22.Def_CVQC_GraphState_d34638edfd
import Definitions.hex_64.hex_c0.Def_CVQC_GraphState_3602eadd87
import Definitions.hex_f0.hex_90.Def_CVQC_Protocol_23bd4ba4ba
import Definitions.hex_de.hex_d2.Def_CVQC_GraphState_e397f42afe
import Definitions.hex_36.hex_1a.Def_CVQC_GraphState_f4c7adbe14
import Definitions.hex_44.hex_0f.Def_CVQC_GraphState_e96e83f9b5
import Theorems.hex_49.hex_b0.Thm_QSampVerif_HNTest_NativeMeasurement_protocolNativePristineCenteredAt_eventually_of_profileCells
import Definitions.hex_d4.hex_da.Def_CVQC_GraphState_94d82c45bb
import Definitions.hex_98.hex_4c.Def_CVQC_GraphState_308205cd9b
import Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768
import Definitions.hex_7c.hex_4a.Def_CVQC_GraphState_aefdb15c54
import Definitions.hex_56.hex_a5.Def_CVQC_GraphState_9fc9e224e6

set_option autoImplicit false
set_option maxHeartbeats 21000000
set_option maxRecDepth 14600
set_option cleanup.letToHave false

open QSampVerif QSampVerif.HNTest QSampVerif.HNTest.NativeMeasurement


open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation RealCompilerLayout
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape protocolPreparationJobs protocolPreparationCoinSlots commonInput TargetCircuit.encode

attribute [local irreducible] NativeFixedTranscript.Path protocolNativeGraphOriginalRecordedOutput
  mbqcPlanEdgeRounds protocolNativeOriginalGraph_geometryRoster

private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

theorem solution
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    {beforeCCZ : ClassicalVerifier} {setup config encodeSource bank context : Str → Str}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource pubFamily)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Question 9)
    (T : Finset (Fin (K lam C))) (hT : T.card < 8*protocolScale lam C.encode.length)
    (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9)
    :
    let width := (compiledTargetCircuit lam C).outW.length
    let target := (compiledTargetCircuit lam C).outputDist
    let μ := protocolScale lam C.encode.length
    let d := 8*μ
    let checks := protocolNativeCheckedBitCap lam C
    let distance := 3^Nat.clog 3 (μ^3)
    let error := 4*(16 : ℝ)^d*nativeFactorizableError (protocolPreparationJobs lam C).length checks distance (μ^3 : ℕ)
    ∀ (hRecorded : ∀ (roster : Roster lam C), ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b)
      (front := front) (prior := prior) (V := V) (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C
      (fun s => nativeOutputWord width (some s)) (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster)
      reference q True true true)
    (ready : ∀ tape : Str,
      let x := commonInput lam C
      let pub := pubFamily lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup pub b lam C (suffix x).length plans
      Nonempty (RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x)) ∧
        p.evalCode = sourceCircuit.code ∧
        SourcePacketsFit S p.security p.depth pub.packetSize pub.data pub.gates pub.reports ∧
        pub.reports ≤ V.msgBound x ∧ 9 ≤ V.msgBound x)
    (hLowTail : ProtocolNativeOriginalGraphLowTailSpec (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (family := pubFamily) hLayout lam C),
    ProtocolNativePristineRankedAttainedProfileCellWitnesses (S := S) (b := b) front prior V suffix offset pubFamily
      lam C P reference width T f majority q word target error := by
  intro width target μ d checks distance error hRecorded ready hLowTail
  have hError : 0 ≤ error :=
    mul_nonneg (by positivity) (nativeFactorizableError_nonneg _ _ _ _)
  unfold ProtocolNativePristineRankedAttainedProfileCellWitnesses nativePristineRankedProfileCellRequirements
  intro x boundary suffixCap source tape plans p valid fit hK sideInfo hSize N hModes hGeo hPlaced eq co F L read ref literal
    instF Cell Claim occurs profile attained cell hSmall
  let _ : NeZero (p profile).side := sideInfo profile
  let _ : Fintype (F profile) := instF profile
  have hCut : cell.minority ≤ cutoff lam C := by exact_mod_cast hSmall.le
  let sign := (cell.originalSector q).2.2
  obtain ⟨⟨advice⟩,hCode,hPackets,hReport,hNine⟩ := ready (tape profile)
  have rejects (neg : Bool) (hoff : ¬ cell.originalSectorPass (p profile).modes majority word neg q) :
      cell.eval (literal neg profile) = 0 :=
    protocolNativePristineRankedProfileRawReader_rejected (S := S) (V := V) hLayout P lam C (tape profile)
      (p profile) (hK profile) (hSize profile) rfl reference width T f majority q word neg profile True hRecorded
      advice hCode hPackets hReport hNine cell hCut hoff
  have hOther (neg : Bool) (h : neg ≠ sign) : cell.eval (literal neg profile) = 0 :=
    rejects neg (fun accept => h (cell.originalSectorPass_sign (p profile).modes majority word neg q accept).symm)
  have hRef (right : Bool) : 0 ≤ (2 : ℝ)^T.card * cell.eval (ref profile right) :=
    mul_nonneg (by positivity) (nativeSourcePristineGraphReferenceReader_cell_nonneg (S := S) P (p profile)
      (N profile) (K lam C) (mbqcVertexCount (protocolPreparationGeometry lam C)) (hK profile) (hSize profile)
      (hModes profile) (fun _ => default) reference (fun _ => 0) T f right cell)
  by_cases hp : cell.originalSectorPass (p profile).modes majority word sign q
  swap
  · refine ⟨OriginalPristineProfileCellBounds.of_rejected (fun neg => cell.eval (literal neg profile)) target error
      _ _ ?_ (hRef false) (hRef true)⟩
    intro neg
    by_cases h : neg = sign
    · subst neg
      exact rejects sign hp
    · exact hOther neg h
  let chosen := attained.choose
  let Active := {roster : Roster lam C // protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T roster = profile}
  let keyRoster : Active := ⟨chosen,attained.choose_spec⟩
  let tapeAt (roster : Roster lam C) := protocolNativePristineRankedRosterTape lam C boundary roster
  let plansAt (roster : Roster lam C) := protocolRosterPlansFromTape lam C boundary (tapeAt roster)
  let modesAt (roster : Roster lam C) := (protocolPreparationFrontSetup source b lam C suffixCap (plansAt roster)).modes
  have hLen (roster : Roster lam C) : (modesAt roster).length = K lam C := by
    have hg := protocolRosterPlansFromTape_geometry lam C boundary (tapeAt roster)
    have hr := (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap (plansAt roster) hg).1
    exact (protocolPreparationFrontSetup_valid source b lam C suffixCap (plansAt roster)).2.2.2.2.trans
      (congrArg (fun k : ℕ => k*k) hr).symm
  have hPass (roster : Roster lam C) : cell.originalSectorPass (modesAt roster) majority word sign q :=
    (cell.originalSectorPass_modeBook (p profile).modes (modesAt roster) (hModes profile) (hLen roster)
      majority word sign q).mp hp
  let certificate (roster : Active) := protocolNativePristineRankedRosterRawReader_admitted (S := S) (V := V) hLayout
    P lam C (tape profile) (p profile) (hK profile) (hSize profile) rfl reference width T f majority q word sign roster.val True
    (hRecorded roster.val) advice hCode hPackets hReport hNine cell hCut (hPass roster.val)
  have witnessed (roster : Active) := (certificate roster).2
  choose log w left right allowL allowR axisL axisR observe hSource hObserver hRepresents hAxis hCoeff hOutput using witnessed
  let bookAt (roster : Roster lam C) : RSPPublicSetup := {p profile with modes := modesAt roster}
  let count (roster : Roster lam C) : N profile =
      rspAttemptCount (bookAt roster).calibration (bookAt roster).modes.length (bookAt roster).defect :=
    congrArg (fun n => rspAttemptCount (p profile).calibration n (p profile).defect) (hLen roster).symm
  let place (roster : Roster lam C) : mbqcVertexCount (protocolPreparationGeometry lam C) = mbqcPlanVertices (plansAt roster) :=
    (congrArg mbqcVertexCount (protocolRosterPlansFromTape_geometry lam C boundary (tapeAt roster))).symm
  let moved (roster : Roster lam C) := (nativeSourcePristineGraphRawCell_originalBook (S := S) P (p profile)
    (count roster) (place roster) (hK profile) (hSize profile) (modesAt roster) (hLen roster) (fun _ _ => default) reference T f).toFun cell
  let charged (roster : Roster lam C) := mbqcOriginalActiveMarkedSlots (plansAt roster) ((place roster).symm.le.trans (hSize profile))
    (moved roster).originalMarkedPositions
  let mode (roster : Roster lam C) (j : Fin (mbqcPlanVertices (plansAt roster))) :=
    decide ((modesAt roster).getD j.val .computational = .computational)
  let e (roster : Roster lam C) := (charged roster).filter (fun j => mode roster j = false)
  let z (roster : Roster lam C) := (charged roster).filter (fun j => mode roster j = true)
  let describe (roster : Roster lam C) := mbqcOriginalRosterSourceDescriptions
    (mbqcOriginalGraphMarkedEmbedding (plansAt roster) (e roster))
    (mbqcOriginalGraphMarkedEmbedding (plansAt roster) (z roster))
  let LettersAt (a : Roster lam C) := (Fin (e a).card → ZMod 8) × (Fin (z a).card → ZMod 2)
  let callbackBooks (roster : Active) :
      OriginalPackedGraphSourceBook (moved roster.val) (modesAt roster.val) false (LettersAt roster.val) ×
      OriginalPackedGraphSourceBook (moved roster.val) (modesAt roster.val) true (LettersAt roster.val) := by
    let a := roster.val
    let Letters := (Fin (e a).card → ZMod 8) × (Fin (z a).card → ZMod 2)
    let Src := NativeSourcePristineGraphRawCell.OriginalSourceOperator (P := P) (p := bookAt a)
    let hl : Letters → (moved a).OriginalRawArm → Src := left roster
    let hr : Letters → (moved a).OriginalRawArm → Src := right roster
    let haL : Letters → Prop := allowL roster
    let haR : Letters → Prop := allowR roster
    let hAL : (Fin (mbqcPlanVertices (plansAt a)) → Axis) → (moved a).OriginalRawArm → Src := axisL roster
    let hAR : (Fin (mbqcPlanVertices (plansAt a)) → Axis) → (moved a).OriginalRawArm → Src := axisR roster
    let build := OriginalPackedGraphSourceBook.ofCallback (moved a) (modesAt a) (mbqcOriginalRosterInputKeysEquiv (plansAt a))
      (describe a) hl hr haL haR hAL hAR
    refine build ?_ ?_
    · exact hAxis roster
    · exact hCoeff roster
  let commonL (r : Active) : OriginalPackedGraphSourceBook cell (modesAt r.val) false (LettersAt r.val) :=
    (OriginalPackedGraphSourceBook.onCommonCell P (p profile) (count r.val) (place r.val)
      (hK profile) (hSize profile) (modesAt r.val) (hLen r.val) (fun _ _ => default) reference T f cell false (LettersAt r.val)).toFun (callbackBooks r).1
  let commonR (r : Active) : OriginalPackedGraphSourceBook cell (modesAt r.val) true (LettersAt r.val) :=
    (OriginalPackedGraphSourceBook.onCommonCell P (p profile) (count r.val) (place r.val)
      (hK profile) (hSize profile) (modesAt r.val) (hLen r.val) (fun _ _ => default) reference T f cell true (LettersAt r.val)).toFun (callbackBooks r).2
  have hProfile (r : Active) : originalGraphMarkedModeProfile T (modesAt keyRoster.val) =
      originalGraphMarkedModeProfile T (modesAt r.val) := keyRoster.property.trans r.property.symm
  have hTail (r : Active) : (modesAt keyRoster.val).drop (mbqcVertexCount (protocolPreparationGeometry lam C)) =
      (modesAt r.val).drop (mbqcVertexCount (protocolPreparationGeometry lam C)) :=
    (protocolNativePristineGraphSetup_modes b lam C source suffixCap boundary (tapeAt keyRoster.val) (tapeAt r.val)).2.2
  let fresh := ((nativeSourceLowWindowLabelsSplit P S (p profile).security (p profile).depth cell.windows reference cell.defects)
    (cell.originalBase (p profile).modes).raw).2
  have hSameL (r : Active) := OriginalPackedGraphSourceBook.agrees (cell := cell) (commonL keyRoster) (commonL r)
    (hLen keyRoster.val) (hLen r.val) (hTail r) (hProfile r) fresh fresh
  have hSameR (r : Active) := OriginalPackedGraphSourceBook.agrees (cell := cell) (commonR keyRoster) (commonR r)
    (hLen keyRoster.val) (hLen r.val) (hTail r) (hProfile r) fresh fresh
  have hMasterPlan : plans profile = plansAt keyRoster.val :=
    congrArg (protocolRosterPlansFromTape lam C boundary)
      (protocolNativePristineRankedProfileTape_attained source b lam C suffixCap boundary T profile attained)
  let actualMajority (a : Roster lam C) :=
    nativeSourceMajority (p profile).side (moved a).marked
      (nativeSourceCopiedOrientation (moved a).marked (moved a).originalCopied)
  have majorityEq (a : Roster lam C) : actualMajority a = majority := by
    have transferred := nativeSourcePristineGraphRawCell_originalBook_sector (S := S) P (p profile)
      (count a) (place a) (hK profile) (hSize profile) (modesAt a) (hLen a) (fun _ _ => default) reference T f cell
      majority word sign q
    exact (moved a).originalSectorPass_majority (modesAt a) majority
      (nativeSourceCastFamilyReply (hLen a).symm T f word) sign q (transferred.mpr (hPass a))
  let A := OriginalRecordedSelectedRows lam C
  let _ : Fintype A := originalRecordedSelectedRowsFintype lam C
  let O := Qubits width
  let workspace := Qubits P.n × (RSPTagVertex (p profile).side × Fin 8 → Bool)
  let prover := nativeRecordedGraphProver P majority
  let stop := 2*N profile
  let decode (s : Str) := nativeOutputWord width (some s)
  let priorLog (a : Roster lam C) := cell.originalGraphPriorLog (modesAt a)
  let selected (a : Roster lam C) :=
    protocolNativeOriginalGraph_selectedRows hLayout pubFamily b suffix lam C (tapeAt a)
  let columns (a : Roster lam C) := protocolRosterPlansFromTape_columns_pos lam C boundary (tapeAt a)
  let observer (a : Active) : NativeRecordedGraphObserver P (N profile) majority (plansAt a.val) A O :=
    (nativeRecordedGraphObserverEquiv P (plansAt a.val) A O (count a.val).symm (majorityEq a.val)).toFun (observe a)
  have observed (a : Active) : protocolNativeGraphOriginalRecordedObserverSupported
      (Ref := Qubits ((p profile).side*(p profile).side-mbqcPlanVertices (plansAt a.val)) × workspace)
      front prior V prover lam C stop (p profile).side decode (plansAt a.val) (columns a.val)
      (w a) (priorLog a.val) (selected a.val) (observer a) := by
    let actualLog := (moved a.val).originalGraphPriorLog (modesAt a.val)
    have sameLog : actualLog = priorLog a.val := nativeSourcePristineGraphRawCell_originalBook_priorLog (S := S)
      P (p profile) (count a.val) (place a.val) (hK profile) (hSize profile) (modesAt a.val) (hLen a.val) (fun _ _ => default)
      reference T f cell
    have supported := (protocolNativeGraphOriginalRecordedObserverSupported_transport
      (Ref := Qubits ((p profile).side*(p profile).side-mbqcPlanVertices (plansAt a.val)) × workspace)
      front prior V P lam C (count a.val).symm (majorityEq a.val) (p profile).side
      decode (plansAt a.val) (columns a.val) (w a) actualLog (selected a.val) (observe a)).mp (hObserver a)
    exact sameLog ▸ supported
  have represented (a : Active) : protocolNativeGraphOriginalRecordedObserverRepresents
      (Ref := Qubits ((p profile).side*(p profile).side-mbqcPlanVertices (plansAt a.val)) × workspace)
      front prior V prover lam C stop (p profile).side decode (plansAt a.val) (columns a.val)
      (w a) (priorLog a.val) (selected a.val) (observer a) := by
    let actualLog := (moved a.val).originalGraphPriorLog (modesAt a.val)
    have sameLog : actualLog = priorLog a.val := nativeSourcePristineGraphRawCell_originalBook_priorLog (S := S)
      P (p profile) (count a.val) (place a.val) (hK profile) (hSize profile) (modesAt a.val) (hLen a.val) (fun _ _ => default)
      reference T f cell
    have supported := (protocolNativeGraphOriginalRecordedObserverRepresents_transport
      (Ref := Qubits ((p profile).side*(p profile).side-mbqcPlanVertices (plansAt a.val)) × workspace)
      front prior V P lam C (count a.val).symm (majorityEq a.val) (p profile).side
      decode (plansAt a.val) (columns a.val) (w a) actualLog (selected a.val) (observe a)).mp (hRepresents a)
    exact sameLog ▸ supported
  have actualPadFamily (r : Active) := by
    let privateBook := bookAt r.val
    let actual := protocolPreparationFrontSetup source b lam C suffixCap (plansAt r.val)
    let tape := tapeAt r.val
    let Ref := Qubits ((p profile).side*(p profile).side-mbqcPlanVertices (plansAt r.val)) × workspace
    let _ : NeZero privateBook.side := sideInfo profile
    have hBook : privateBook = actual := protocolPreparationFrontSetup_onRosterModeBook source b lam C suffixCap
      (plans profile) (plansAt r.val) (hGeo profile) (protocolRosterPlansFromTape_geometry lam C boundary tape)
    have hCount : N profile = rspAttemptCount privateBook.calibration privateBook.modes.length privateBook.defect := count r.val
    let oldLog := (moved r.val).originalGraphPriorLog (modesAt r.val)
    have hLog : oldLog = priorLog r.val := nativeSourcePristineGraphRawCell_originalBook_priorLog (S := S)
      P (p profile) (count r.val) (place r.val) (hK profile) (hSize profile) (modesAt r.val) (hLen r.val) (fun _ _ => default)
      reference T f cell
    have hTransport := nativeRecordedGraphSourceWitness_transport (S := S) privateBook lam C (V.msgBound x) boundary
      (tape.drop boundary) (plansAt r.val) hCount.symm (log r) (w r) oldLog
    have hPhysical := hTransport.mp (hSource r)
    have hFinal := protocolNativeOriginalGraph_fourPadFamily_onCommonRecord hFront hAuth hLayout hCap hFrontCap
      hContext hNext (Ref := Ref) prover lam C tape privateBook (N profile) (priorLog r.val)
      hBook hCount (w r) (log r) (observer r) (hLog ▸ hPhysical) (observed r) (represented r)
    exact hFinal
  let square := cell.originalMarkedPositions
  let whereAt := originalGraphProfileOnSquare (hK profile) T profile
  let modeAt := originalGraphProfileEquatorial T profile
  let fitSq (a : Roster lam C) := (place a).symm.le.trans (hSize profile)
  let fitAt (a : Roster lam C) := (place a).symm.le.trans (protocolPreparationPublic_fits lam C)
  let SquareLetters (a : Roster lam C) := OriginalGraphSourceLabels (plansAt a) (fitSq a) square whereAt
  let masterFit := (hPlaced profile).trans (hK profile).le
  let MasterLetters := OriginalGraphSourceLabels (plans profile) masterFit square whereAt
  let toSquareWord (a : Roster lam C) := originalGraphSourceWord (plansAt a) (fitSq a) square whereAt
  let masterSquareWord := originalGraphSourceWord (plans profile) masterFit square whereAt
  have hLetters (a : Active) : ∃ E : SquareLetters a.val ≃ LettersAt a.val,
      ∀ key : Fin (mbqcPlanVertices (plansAt a.val)) → Key,
        (describe a.val) ((mbqcOriginalRosterInputKeysEquiv (plansAt a.val)).symm key) = E (toSquareWord a.val key) := by
    obtain ⟨_,_,chart,chartEq⟩ := nativeSourcePristineGraphRawCell_originalMarkedProfileCharts cell profile (plansAt a.val) (fitAt a.val)
    obtain ⟨_,_,physical,physicalEq⟩ := nativeSourceCanonicalRawCell_profileCharts
      (p := plansAt a.val) (q := plansAt a.val) rfl (fitAt a.val) (fitAt a.val)
      T f (hLen a.val) (hK profile) (modesAt a.val) profile a.property
    let E := chart.symm.trans physical
    refine ⟨E,fun key => ?_⟩
    have hKey := physicalEq key
    change describe a.val ((mbqcOriginalRosterInputKeysEquiv (plansAt a.val)).symm key) =
      physical (originalGraphSourceWord (plansAt a.val) (fitAt a.val) T modeAt key) at hKey
    exact hKey.trans (congrArg physical ((chart.symm_apply_apply _).symm.trans
      (congrArg chart.symm (chartEq key).symm)))
  choose letterSq hLetterSq using hLetters
  obtain ⟨frameSquare,hFrameSquare,letterMaster,hLetterMaster⟩ :=
    nativeSourcePristineGraphRawCell_originalMarkedProfileCharts cell profile (plans profile) (hPlaced profile)
  have sameGeo (a : Roster lam C) : (plans profile).map MBQCCopyPlan.dimensions = (plansAt a).map MBQCCopyPlan.dimensions :=
    (hGeo profile).trans (protocolRosterPlansFromTape_geometry lam C boundary (tapeAt a)).symm
  have hFrame (a : Active) := nativeSourceCanonicalRawCell_profileCharts (sameGeo a.val) (hPlaced profile) (fitAt a.val)
    T f (hLen a.val) (hK profile) (modesAt a.val) profile a.property
  choose frame frameEq letter letterEq using hFrame
  let masterLetters := letterMaster.symm.trans (letter keyRoster)
  let masterSize : mbqcVertexCount (protocolPreparationGeometry lam C) = mbqcPlanVertices (plans profile) :=
    (congrArg mbqcVertexCount (hGeo profile)).symm
  let LR (a : Active) := commonL a
  let RR (a : Active) := commonR a
  have keyL (a : Active) (key : Fin (mbqcVertexCount (protocolPreparationGeometry lam C)) → Key) :
      (LR a).word key = describe a.val ((mbqcOriginalRosterInputKeysEquiv (plansAt a.val)).symm
        (key ∘ (finCongr (place a.val)).symm)) := by
    exact (OriginalPackedGraphSourceBook.onCommonCell_fields P (p profile) (count a.val) (place a.val)
      (hK profile) (hSize profile) (modesAt a.val) (hLen a.val) (fun _ _ => default) reference T f cell false _
      (callbackBooks a).1).2.2 key
  have keyR (a : Active) (key : Fin (mbqcVertexCount (protocolPreparationGeometry lam C)) → Key) :
      (RR a).word key = describe a.val ((mbqcOriginalRosterInputKeysEquiv (plansAt a.val)).symm
        (key ∘ (finCongr (place a.val)).symm)) := by
    exact (OriginalPackedGraphSourceBook.onCommonCell_fields P (p profile) (count a.val) (place a.val)
      (hK profile) (hSize profile) (modesAt a.val) (hLen a.val) (fun _ _ => default) reference T f cell true _
      (callbackBooks a).2).2.2 key
  have keyIndices (a : Active) (key : Fin (mbqcPlanVertices (plans profile)) → Key) :
      (key ∘ (finCongr masterSize)) ∘ (finCongr (place a.val)).symm =
        key ∘ (finCongr (congrArg mbqcVertexCount (sameGeo a.val))).symm := by
    funext j
    exact congrArg key (Fin.ext rfl)
  have masterDescription (key : Fin (mbqcPlanVertices (plans profile)) → Key) :
      describe keyRoster.val ((mbqcOriginalRosterInputKeysEquiv (plansAt keyRoster.val)).symm
        ((key ∘ (finCongr masterSize)) ∘ (finCongr (place keyRoster.val)).symm)) =
          masterLetters (masterSquareWord key) := by
    let describeKey (k : Fin (mbqcPlanVertices (plansAt keyRoster.val)) → Key) :=
      describe keyRoster.val ((mbqcOriginalRosterInputKeysEquiv (plansAt keyRoster.val)).symm k)
    exact (congrArg describeKey (keyIndices keyRoster key)).trans
      ((letterEq keyRoster key).trans
        (congrArg (letter keyRoster).toFun ((letterMaster.symm_apply_apply _).symm.trans
          (congrArg letterMaster.symm.toFun (hLetterMaster key).symm))))
  let masterAllowL (n : MasterLetters) := (LR keyRoster).allow (masterLetters n)
  let masterAllowR (n : MasterLetters) := (RR keyRoster).allow (masterLetters n)
  let masterCoeffL (n : MasterLetters) := (LR keyRoster).coefficient (masterLetters n)
  let masterCoeffR (n : MasterLetters) := (RR keyRoster).coefficient (masterLetters n)
  let allowSqL (a : Active) (ν : SquareLetters a.val) := (LR a).allow (letterSq a ν)
  let allowSqR (a : Active) (ν : SquareLetters a.val) := (RR a).allow (letterSq a ν)
  let coeffSqL (a : Active) (ν : SquareLetters a.val) := (LR a).coefficient (letterSq a ν)
  let coeffSqR (a : Active) (ν : SquareLetters a.val) := (RR a).coefficient (letterSq a ν)
  have aligned (a : Active) (key : Fin (mbqcPlanVertices (plans profile)) → Key) :
      let Pν := masterSquareWord key
      let Qν := toSquareWord a.val (key ∘ (finCongr (congrArg mbqcVertexCount (sameGeo a.val))).symm)
      ((if masterAllowL Pν then masterCoeffL Pν else 0) = if allowSqL a Qν then coeffSqL a Qν else 0) ∧
      ((if masterAllowR Pν then masterCoeffR Pν else 0) = if allowSqR a Qν then coeffSqR a Qν else 0) := by
    intro Pν Qν
    let long := key ∘ (finCongr masterSize)
    have h1 := (hSameL a long).2
    have h2 := (hSameR a long).2
    change (if (LR keyRoster).allow ((LR keyRoster).word long) then (LR keyRoster).coefficient ((LR keyRoster).word long) else 0) =
      if (LR a).allow ((LR a).word long) then (LR a).coefficient ((LR a).word long) else 0 at h1
    change (if (RR keyRoster).allow ((RR keyRoster).word long) then (RR keyRoster).coefficient ((RR keyRoster).word long) else 0) =
      if (RR a).allow ((RR a).word long) then (RR a).coefficient ((RR a).word long) else 0 at h2
    have samePrivate : describe a.val ((mbqcOriginalRosterInputKeysEquiv (plansAt a.val)).symm
        (long ∘ (finCongr (place a.val)).symm)) = letterSq a Qν :=
      (congrArg (fun k => describe a.val ((mbqcOriginalRosterInputKeysEquiv (plansAt a.val)).symm k)) (keyIndices a key)).trans
        (hLetterSq a _)
    have hL₁ := congrArg (fun l => if (LR keyRoster).allow l then (LR keyRoster).coefficient l else 0)
      ((keyL keyRoster long).trans (masterDescription key))
    have hL₂ := congrArg (fun l => if (LR a).allow l then (LR a).coefficient l else 0)
      ((keyL a long).trans samePrivate)
    have hR₁ := congrArg (fun l => if (RR keyRoster).allow l then (RR keyRoster).coefficient l else 0)
      ((keyR keyRoster long).trans (masterDescription key))
    have hR₂ := congrArg (fun l => if (RR a).allow l then (RR a).coefficient l else 0)
      ((keyR a long).trans samePrivate)
    exact ⟨hL₁.symm.trans (h1.trans hL₂),hR₁.symm.trans (h2.trans hR₂)⟩
  let U := cell.OriginalGraphUnused
  let Ref := Qubits ((p profile).side*(p profile).side-mbqcVertexCount (protocolPreparationGeometry lam C)) × workspace
  let B := Outcome prover.steps[stop]?
  let Row := Σ i : Fin (plans profile).length, Fin ((plans profile).get i).shape.rows
  let Graph := mbqcOriginalRosterCuts (plans profile) Ref (front.msgBound x)
    (fun k => ((plans profile).get k).choice.mode) (fun k => nativePacketProverStep prover (stop+1+k))
  let Angles := MBQCOriginalCopyChoices (fun j => (Graph j).Angle) 0 (mbqcPlanEdgeRounds (plans profile))
  let frameTable (f : F profile) :=
    MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds (plans profile))
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds (plans profile)) f.val)
  let pass (a : B) := rspTagReplyAccepted (p profile).side (cell.originalGraphPriorLog (p profile).modes)
    ((reply prover.steps[stop]? a).take (V.msgBound x)) = true
  let fullActive (a : Roster lam C) := protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T a = profile
  let fullL (a : Roster lam C) (ν : SquareLetters a) (i : cell.OriginalRawArm) :=
    if h : fullActive a then coeffSqL ⟨a,h⟩ ν i else 0
  let fullR (a : Roster lam C) (ν : SquareLetters a) (i : cell.OriginalRawArm) :=
    if h : fullActive a then coeffSqR ⟨a,h⟩ ν i else 0
  let fullAllowL (a : Roster lam C) (ν : SquareLetters a) :=
    if h : fullActive a then allowSqL ⟨a,h⟩ ν else False
  let fullAllowR (a : Roster lam C) (ν : SquareLetters a) :=
    if h : fullActive a then allowSqR ⟨a,h⟩ ν else False
  let fullWitness (a : Roster lam C) : ((Fin (mbqcPlanVertices (plansAt a)) → Key) × Qubits (mbqcPlanVertices (plansAt a))) →
      Str × Transcript := if h : fullActive a then w ⟨a,h⟩ else fun _ => ([],[])
  let fullObserver (a : Roster lam C) : NativeRecordedGraphObserver P (N profile) majority (plansAt a) A O :=
    if h : fullActive a then observer ⟨a,h⟩ else fun _ _ _ _ => 0
  have fullTail (a : Roster lam C) : (p profile).modes.drop (mbqcVertexCount (protocolPreparationGeometry lam C)) =
      (modesAt a).drop (mbqcVertexCount (protocolPreparationGeometry lam C)) :=
    (protocolNativePristineGraphSetup_modes b lam C source suffixCap boundary (tape profile) (tapeAt a)).2.2
  let make (u : U) (a : B) (i : cell.OriginalRawArm) (angles : Angles) (τ : Row → ZMod 4)
      (ν ω : MasterLetters) (r : Roster lam C) :=
    let master := MBQCOriginalRankedGraphRecord.forPublicTapes (P := prover) (p := plans profile) (S := Ref)
      (cap := front.msgBound x) (start := stop+1) angles τ
    originalRankedGraphSourcePackedPair_valid (front := front) (prior := prior) (V := V) (decode := decode)
      cell source b lam C suffixCap (sameGeo r) masterSize (place r) majority q hCut u whereAt
      (hModes profile) (hLen r) (fullTail r) master a
      (fun ν => masterCoeffL ν i) (fun ω => masterCoeffR ω i) (fullL r · i) (fullR r · i)
      masterAllowL masterAllowR (fullAllowL r) (fullAllowR r) ν ω (columns r) (selected r)
      (decide (fullActive r)) (fullWitness r) (fullObserver r)
  let built (u : U) (a : B) (i : cell.OriginalRawArm) (angles : Angles) (τ : Row → ZMod 4)
      (ν ω : MasterLetters) (r : Roster lam C) := (make u a i angles τ ν ω r) (by
    intro hr
    have h : fullActive r := decide_eq_true_eq.mp hr
    simpa only [fullWitness,fullObserver,dif_pos h] using observed ⟨r,h⟩) (by
    intro hr key
    have h : fullActive r := decide_eq_true_eq.mp hr
    have agreement := aligned (⟨r,h⟩ : Active) key
    have leftEq := congrFun agreement.1 i
    have rightEq := congrFun agreement.2 i
    refine ⟨?_,?_⟩
    · simpa only [ite_apply,Pi.zero_apply,fullAllowL,fullL,dif_pos h] using leftEq
    · simpa only [ite_apply,Pi.zero_apply,fullAllowR,fullR,dif_pos h] using rightEq)
  have every (u : U) (a : B) (i : cell.OriginalRawArm) (angles : Angles) (τ : Row → ZMod 4)
      (ν ω : MasterLetters) (r : Roster lam C) := built u a i angles τ ν ω r
  choose gL gR EL ER activeBook longKeys packed using every
  let masterAt (angles : Angles) (τ : Row → ZMod 4) :=
    MBQCOriginalRankedGraphRecord.forPublicTapes (P := prover) (p := plans profile) (S := Ref)
      (cap := front.msgBound x) (start := stop+1) angles τ
  let sourceSpectator (u : U) := cell.originalGraphSpectator (p profile).modes (hModes profile) majority u
  let sourcePauli := nativeSourcePauliReadoutWord cell.originalGraphMinority (cell.originalGraphMinority_card.trans_le hCut) q
  let sourceBell (a : B) := responseKraus prover.steps[stop]?
    ((rspVerifierTagMessage (p profile).side (cell.originalGraphPriorLog (p profile).modes)).take (V.msgBound x)) a
  let sourceSide (u : U) (a : B) (plans : List MBQCCopyPlan)
      (h : mbqcVertexCount (protocolPreparationGeometry lam C) = mbqcPlanVertices plans) :=
    originalGraphSourceCommonSide plans h (hSize profile) square whereAt (sourceBell a) majority sourcePauli cell.minority
      (cutoff lam C) (sourceSpectator u)
  let leftIn (u : U) (a : B) (i : cell.OriginalRawArm) (ν : MasterLetters) :=
    (sourceSide u a (plans profile) masterSize) (fun k => if masterAllowL k then masterCoeffL k i else 0) ν
  let rightIn (u : U) (a : B) (i : cell.OriginalRawArm) (ν : MasterLetters) :=
    (sourceSide u a (plans profile) masterSize) (fun k => if masterAllowR k then masterCoeffR k i else 0) ν
  let branches (u : U) (a : B) (i : cell.OriginalRawArm) (angles : Angles) (τ : Row → ZMod 4)
      (ν ω : MasterLetters) (r : Roster lam C) : OriginalRankedGraphPairCell (masterAt angles τ) A O (plansAt r) :=
    let l := (sourceSide u a (plansAt r) (place r)) (gL u a i angles τ ν ω r) (EL u a i angles τ ν ω r ν)
    let b := (sourceSide u a (plansAt r) (place r)) (gR u a i angles τ ν ω r) (ER u a i angles τ ν ω r ω)
    let observe (raw : (masterAt angles τ).LiteralPhysicalPath) :=
      let t := (masterAt angles τ).literalPhysicalPathEquiv (sameGeo r) raw
      fullObserver r a t.1 t.2.2
    ⟨sameGeo r,l,b,selected r,columns r,decide (fullActive r),observe⟩
  have arms (u : U) (a : B) (i : cell.OriginalRawArm) (angles : Angles) (τ : Row → ZMod 4)
      (ν ω : MasterLetters) (r : Roster lam C) (arm : Bool) (frame : ℕ → Bool) :
      ((branches u a i angles τ ν ω r).arm arm frame).Valid front prior V lam C decode square (sourceSpectator u)
        (if arm then rightIn u a i ω else leftIn u a i ν) := by
    cases arm
    · exact (packed u a i angles τ ν ω r).2.2.2.1 frame |>.1
    · exact (packed u a i angles τ ν ω r).2.2.2.1 frame |>.2
  let privateRef (a : Roster lam C) :=
    Qubits ((p profile).side*(p profile).side-mbqcPlanVertices (plansAt a)) × workspace
  let privateProver (a : Roster lam C) := nativeRecordedGraphProver P (actualMajority a)
  let privateStop (a : Roster lam C) := 2*rspAttemptCount (bookAt a).calibration (bookAt a).modes.length (bookAt a).defect
  let privateLog (a : Roster lam C) := (moved a).originalGraphPriorLog (modesAt a)
  let privateHistory (a : Roster lam C) := (moved a).originalGraphHistory (modesAt a) rfl
  let privateOrient (a : Roster lam C) := if actualMajority a then
    (privateHistory a).graphBankOrientation (moved a).marked true else (privateHistory a).orientation (moved a).marked
  let privateMinor (a : Roster lam C) :=
    nativeSourceMinoritySites (p profile).side (moved a).marked (privateOrient a)
  have privateSmall (a : Roster lam C) : (privateMinor a).card ≤ cutoff lam C := by
    have hOrient := (moved a).originalGraphOrientation_eq_provider (modesAt a) rfl (actualMajority a)
    have hCount (a : Roster lam C) : (moved a).minority = cell.minority :=
      (nativeSourcePristineGraphRawCell_originalBook_eval (S := S) (Y := ℝ) P (p profile)
        (count a) (place a) (hK profile) (hSize profile) (modesAt a) (hLen a) (fun _ _ => default)
        reference T f cell).1
    have hEquiv := congrArg (fun s => (nativeSourceMinoritySites (p profile).side (moved a).marked s).card) hOrient
    exact (hEquiv.trans (((moved a).originalGraphMinority_count (modesAt a) rfl (actualMajority a)).trans (hCount a))).trans_le hCut
  let privatePauli (a : Roster lam C) := nativeSourcePauliReadoutWord (privateMinor a) (privateSmall a) q
  let privateLeft (a : Active) (ν : LettersAt a.val) (i : (moved a.val).OriginalRawArm) :=
    protocolNativeGraphSourceEntryCipher (plansAt a.val) (fitSq a.val) (actualMajority a.val)
      (privatePauli a.val) (privateMinor a.val).card (cutoff lam C) (left a ν i)
  let privateRight (a : Active) (ν : LettersAt a.val) (i : (moved a.val).OriginalRawArm) :=
    protocolNativeGraphSourceEntryCipher (plansAt a.val) (fitSq a.val) (actualMajority a.val)
      (privatePauli a.val) (privateMinor a.val).card (cutoff lam C) (right a ν i)
  let privateClear (a : Roster lam C) (u : Qubits (mbqcPlanVertices (plansAt a))) :=
    ∏ j : Fin (mbqcPlanVertices (plansAt a)), (computationSiteLabel (((modesAt a).getD j.val .computational).axis 0) false).unpadded (u j)
  let privateSpec (a : Roster lam C) (u : (moved a).OriginalGraphUnused) :=
    let tags := (moved a).2.2.2.2.2.2.2.2
    let label := nativeSourceGraphSpectatorLabelCompletion (fitSq a)
      ((privateHistory a).graphLabels (moved a).marked tags) ((moved a).originalGraphUnusedWord (modesAt a) u)
    let η := nativeSourceGraphSpectatorKet (fitSq a) (moved a).marked (privateOrient a) label (zeroState P.n)
    if actualMajority a then star η else η
  let equatorAt (a : Roster lam C) := mbqcOriginalGraphMarkedEmbedding (plansAt a) (e a)
  let compAt (a : Roster lam C) := mbqcOriginalGraphMarkedEmbedding (plansAt a) (z a)
  let literalBranch (a : Active) (u : (moved a.val).OriginalGraphUnused) :=
    protocolNativeGraphOriginalRecordedOutput (A := A) front (privateProver a.val) x (privateStop a.val)
      (V.msgBound x) (p profile).side (plansAt a.val) (columns a.val) (privateLog a.val)
      (mbqcOriginalRosterInputEquiv (plansAt a.val) (privateRef a.val)) (privateClear a.val) (privateClear a.val)
      (Matrix.replicateCol Unit (privateSpec a.val u)) (1 : Matrix (privateRef a.val) (privateRef a.val) ℂ)
      (equatorAt a.val) (compAt a.val) (equatorAt a.val) (compAt a.val)
      (privateLeft a) (privateRight a) (selected a.val) (allowL a) (allowR a) (observe a)
  let literalRoster (a : Roster lam C) := protocolNativePristineRankedRosterRawReader (S := S) front prior V source b lam C P
    suffixCap boundary (p profile) (hK profile) (hSize profile) reference width T f majority q word sign a
  let measured (a : Roster lam C) := Fintype.card (NativeSourcePristineSite (p profile).side (moved a).marked → Bool)
  let extra (a : Roster lam C) := (moved a).originalActiveSlots.card
  have rawRead (a : Active) (o : O) : cell.eval (literalRoster a.val) o =
      ((measured a.val : ℂ)*(2 : ℂ)^extra a.val) •
        ((Fintype.card (moved a.val).OriginalGraphUnused : ℂ)⁻¹ •
          ∑ u : (moved a.val).OriginalGraphUnused, literalBranch a u o) := by
    refine (hOutput a o).trans ?_
    rfl
  let rawIndex (a : Roster lam C) := nativeSourcePristineGraphRawCell_originalBook_rawArmEquiv P (p profile)
    (count a) (place a) (hK profile) (hSize profile) (modesAt a) (hLen a) (fun _ _ => default) reference T f cell
  let unusedIndex (a : Roster lam C) := nativeSourcePristineGraphRawCell_originalBook_unusedEquiv P (p profile)
    (count a) (place a) (hK profile) (hSize profile) (modesAt a) (hLen a) (fun _ _ => default) reference T f cell
  let transportedLeft (a : Active) (ν : LettersAt a.val) (i : cell.OriginalRawArm) := privateLeft a ν (rawIndex a.val i)
  let transportedRight (a : Active) (ν : LettersAt a.val) (i : cell.OriginalRawArm) := privateRight a ν (rawIndex a.val i)
  let carriedSpectator (a : Active) (u : U) := privateSpec a.val (unusedIndex a.val u)
  let carriedBranch (a : Active) (u : U) :=
    protocolNativeGraphOriginalRecordedOutput (A := A) front prover x stop (V.msgBound x) (p profile).side
      (plansAt a.val) (columns a.val) (priorLog a.val)
      (mbqcOriginalRosterInputEquiv (plansAt a.val) (privateRef a.val)) (privateClear a.val) (privateClear a.val)
      (Matrix.replicateCol Unit (carriedSpectator a u)) (1 : Matrix (privateRef a.val) (privateRef a.val) ℂ)
      (equatorAt a.val) (compAt a.val) (equatorAt a.val) (compAt a.val)
      (transportedLeft a) (transportedRight a) (selected a.val) (allowL a) (allowR a) (observer a)
  have carriedBranch_eq (a : Active) (u : U) : literalBranch a (unusedIndex a.val u) = carriedBranch a u := by
    let ψ := privateClear a.val
    let spectator := Matrix.replicateCol Unit (carriedSpectator a u)
    let one : Matrix (privateRef a.val) (privateRef a.val) ℂ := 1
    let E := mbqcOriginalRosterInputEquiv (plansAt a.val) (privateRef a.val)
    have hLog : privateLog a.val = priorLog a.val := nativeSourcePristineGraphRawCell_originalBook_priorLog (S := S)
      P (p profile) (count a.val) (place a.val) (hK profile) (hSize profile) (modesAt a.val) (hLen a.val) (fun _ _ => default)
      reference T f cell
    exact protocolNativeGraphOriginalRecordedOutput_onCommonCell front P x (count a.val).symm (majorityEq a.val)
      (V.msgBound x) (p profile).side (plansAt a.val) (columns a.val) (privateLog a.val) (priorLog a.val) hLog E ψ ψ spectator one
      (equatorAt a.val) (compAt a.val) (equatorAt a.val) (compAt a.val) (privateLeft a) (privateRight a)
      (selected a.val) (allowL a) (allowR a) (observe a) (rawIndex a.val)
  have carriedRead (a : Active) : cell.eval (literalRoster a.val) =
      cell.originalGraphRecordScale • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U, carriedBranch a u) := by
    have mass : ((measured a.val : ℝ)*(2 : ℝ)^extra a.val) = cell.originalGraphRecordScale :=
      nativeSourcePristineGraphRawCell_originalBook_scale (S := S) P (p profile) (count a.val) (place a.val)
        (hK profile) (hSize profile) (modesAt a.val) (hLen a.val) (fun _ _ => default) reference T f cell
    exact protocolNativeGraphRecordedReadout_reindexedMean (measured a.val) (extra a.val) (literalBranch a)
      (cell.eval (literalRoster a.val)) cell.originalGraphRecordScale (unusedIndex a.val) (carriedBranch a)
      (rawRead a) mass (carriedBranch_eq a)
  let Label := OriginalGraphSourceLabels (plans profile) (hPlaced profile) T modeAt
  let _ : Fintype Label := inferInstance
  let FramePair := F profile × Label
  let defaultAngles : Angles := MBQCOriginalCopyChoices.ofFunction
    (mbqcOriginalRosterCuts_defaultAngle (plans profile) Ref (front.msgBound x)
      (fun k => ((plans profile).get k).choice.mode) (fun k => nativePacketProverStep prover (stop+1+k)))
      0 (mbqcPlanEdgeRounds (plans profile))
  let base := masterAt defaultAngles (fun _ => 0)
  let paired (r : Roster lam C) (u : U) (a : B) (i : cell.OriginalRawArm) (θ : Angles) (τ : Row → ZMod 4)
      (l b : FramePair) := branches u a i θ τ (letterMaster l.2) (letterMaster b.2) r
  let row (r : Roster lam C) (l b : FramePair) (u : U) (a : B) (i : cell.OriginalRawArm) (θ : Angles) (τ : Row → ZMod 4) :=
    ∑ path : base.LiteralPhysicalPath,
      (paired r u a i θ τ l b).output (frameTable l.1) (frameTable b.1) (1 : Matrix Ref Ref ℂ) path
  let commonHistory (r : Roster lam C) := cell.originalGraphHistory (modesAt r) (hLen r)
  let commonMinor (r : Roster lam C) :=
    nativeSourceMinoritySites (p profile).side cell.marked
      (if majority then (commonHistory r).graphBankOrientation cell.marked true else (commonHistory r).orientation cell.marked)
  have minorityEq (r : Roster lam C) : privateMinor r = commonMinor r :=
    nativeSourcePristineGraphRawCell_originalBook_canonicalMinority P (p profile) (count r) (place r)
      (hK profile) (hSize profile) (modesAt r) (hLen r) (fun _ _ => default) reference T f cell
      majority (actualMajority r) (majorityEq r)
  let commonSmall (r : Roster lam C) : (commonMinor r).card ≤ cutoff lam C :=
    (congrArg Finset.card (minorityEq r)) ▸ privateSmall r
  let commonPauli (r : Roster lam C) := nativeSourcePauliReadoutWord (commonMinor r) (commonSmall r) q
  have pauliEq (r : Roster lam C) : commonPauli r = privatePauli r :=
    nativeSourcePauliReadoutWord_congr (commonSmall r) (privateSmall r) q (minorityEq r).symm
  let privateColumn (r : Roster lam C) (u : U) :=
    cell.originalGraphSpectator (modesAt r) (hLen r) majority u ∘
      (Equiv.cast (congrArg (fun k => Qubits ((p profile).side*(p profile).side-k) × workspace) (place r))).symm
  have columnEq (r : Active) (u : U) : privateColumn r.val u = carriedSpectator r u :=
    (nativeSourcePristineGraphRawCell_originalBook_canonicalProvider P (p profile) (count r.val) (place r.val)
      (hK profile) (hSize profile) (modesAt r.val) (hLen r.val) (fun _ _ => default) reference T f cell
      majority (actualMajority r.val) (majorityEq r.val) u).symm
  have slotEq (r : Active) :=
    originalGraphCanonicalRecordedSlots_eq (hK profile) T profile (plansAt r.val) (fitSq r.val) square
      (moved r.val).originalMarkedPositions
      (nativeSourceCanonicalRawCell_markedPositions (rfl : K lam C = K lam C) T f (hK profile))
      (nativeSourcePristineGraphRawCell_originalBook_markedPositions P (p profile) (count r.val) (place r.val) (hK profile)
        (hSize profile) (modesAt r.val) (hLen r.val) (fun _ _ => default) reference T f cell)
      (modesAt r.val) r.property
  let bellOn (r : Roster lam C) (a : B) :=
    responseKraus prover.steps[stop]? ((rspVerifierTagMessage (p profile).side (priorLog r)).take (V.msgBound x)) a
  have guardL (r : Active) (ν : SquareLetters r.val) : allowSqL r ν = allowL r (letterSq r ν) := by
    exact congrArg (fun g => g (letterSq r ν)) (OriginalPackedGraphSourceBook.onCommonCell_fields P (p profile)
      (count r.val) (place r.val) (hK profile) (hSize profile) (modesAt r.val) (hLen r.val)
      (fun _ _ => default) reference T f cell false _ (callbackBooks r).1).1
  have coefL (r : Active) (ν : SquareLetters r.val) (i : cell.OriginalRawArm) :
      coeffSqL r ν i = left r (letterSq r ν) (rawIndex r.val i) :=
    OriginalPackedGraphSourceBook.onCommonCell_apply P (p profile) (count r.val) (place r.val)
      (hK profile) (hSize profile) (modesAt r.val) (hLen r.val) (fun _ _ => default) reference T f cell
      false _ (callbackBooks r).1 (letterSq r ν) i
  have matrixL (r : Active) (a : B) (i : cell.OriginalRawArm) (ν : SquareLetters r.val) :
      (if allowSqL r ν then bellOn r.val a * protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val)
        majority (commonPauli r.val) (commonMinor r.val).card (cutoff lam C) (coeffSqL r ν i) else 0) =
      if allowL r (letterSq r ν) then bellOn r.val a * transportedLeft r (letterSq r ν) i else 0 := by
    have hCoeff := congrArg₂ (fun (q : RSPTagVertex (p profile).side → Fin 4) n =>
      protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val) majority q n (cutoff lam C))
      (pauliEq r.val) (congrArg Finset.card (minorityEq r.val).symm)
    have hCipher := (congrFun hCoeff (coeffSqL r ν i)).trans
      (congrArg (protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val) majority
        (privatePauli r.val) (privateMinor r.val).card (cutoff lam C)) (coefL r ν i))
    have hNormalized : protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val) majority
        (privatePauli r.val) (privateMinor r.val).card (cutoff lam C) (left r (letterSq r ν) (rawIndex r.val i)) =
        transportedLeft r (letterSq r ν) i :=
      congrArg (fun b => protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val) b
        (privatePauli r.val) (privateMinor r.val).card (cutoff lam C) (left r (letterSq r ν) (rawIndex r.val i)))
        (majorityEq r.val).symm
    exact if_congr (Iff.of_eq (guardL r ν)) (congrArg (bellOn r.val a * ·) (hCipher.trans hNormalized)) rfl
  have modelL (r : Active) (u : U) (a : B) (i : cell.OriginalRawArm) (ν : SquareLetters r.val) :=
    originalGraphCanonicalRecordedSide_matches (P := P) source b lam C suffixCap (plansAt r.val) (fitSq r.val)
      square whereAt (bellOn r.val a) (bellOn r.val a) majority (commonPauli r.val) (commonMinor r.val).card (cutoff lam C)
      (privateColumn r.val u) (carriedSpectator r u) (privateClear r.val) (coeffSqL r · i) (allowSqL r)
      (e r.val) (z r.val) (slotEq r).1 (slotEq r).2 (transportedLeft r · i) (allowL r)
      (letterSq r) (hLetterSq r)
      (fun v => congrArg (fun a' : ℂ =>
        privateClear r.val ((mbqcOriginalRosterInputEquiv (plansAt r.val) (privateRef r.val)) v).1 * a')
        (congrFun (columnEq r u) ((mbqcOriginalRosterInputEquiv (plansAt r.val) (privateRef r.val)) v).2))
      (matrixL r a i) ν
  have guardR (r : Active) (ν : SquareLetters r.val) : allowSqR r ν = allowR r (letterSq r ν) := by
    exact congrArg (fun g => g (letterSq r ν)) (OriginalPackedGraphSourceBook.onCommonCell_fields P (p profile)
      (count r.val) (place r.val) (hK profile) (hSize profile) (modesAt r.val) (hLen r.val)
      (fun _ _ => default) reference T f cell true _ (callbackBooks r).2).1
  have coefR (r : Active) (ν : SquareLetters r.val) (i : cell.OriginalRawArm) :
      coeffSqR r ν i = right r (letterSq r ν) (rawIndex r.val i) :=
    OriginalPackedGraphSourceBook.onCommonCell_apply P (p profile) (count r.val) (place r.val)
      (hK profile) (hSize profile) (modesAt r.val) (hLen r.val) (fun _ _ => default) reference T f cell
      true _ (callbackBooks r).2 (letterSq r ν) i
  have matrixR (r : Active) (a : B) (i : cell.OriginalRawArm) (ν : SquareLetters r.val) :
      (if allowSqR r ν then bellOn r.val a * protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val)
        majority (commonPauli r.val) (commonMinor r.val).card (cutoff lam C) (coeffSqR r ν i) else 0) =
      if allowR r (letterSq r ν) then bellOn r.val a * transportedRight r (letterSq r ν) i else 0 := by
    have hCoeff := congrArg₂ (fun (q : RSPTagVertex (p profile).side → Fin 4) n =>
      protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val) majority q n (cutoff lam C))
      (pauliEq r.val) (congrArg Finset.card (minorityEq r.val).symm)
    have hCipher := (congrFun hCoeff (coeffSqR r ν i)).trans
      (congrArg (protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val) majority
        (privatePauli r.val) (privateMinor r.val).card (cutoff lam C)) (coefR r ν i))
    have hNormalized : protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val) majority
        (privatePauli r.val) (privateMinor r.val).card (cutoff lam C) (right r (letterSq r ν) (rawIndex r.val i)) =
        transportedRight r (letterSq r ν) i :=
      congrArg (fun b => protocolNativeGraphSourceEntryCipher (S := workspace) (n := P.n) (plansAt r.val) (fitSq r.val) b
        (privatePauli r.val) (privateMinor r.val).card (cutoff lam C) (right r (letterSq r ν) (rawIndex r.val i)))
        (majorityEq r.val).symm
    exact if_congr (Iff.of_eq (guardR r ν)) (congrArg (bellOn r.val a * ·) (hCipher.trans hNormalized)) rfl
  have modelR (r : Active) (u : U) (a : B) (i : cell.OriginalRawArm) (ν : SquareLetters r.val) :=
    originalGraphCanonicalRecordedSide_matches (P := P) source b lam C suffixCap (plansAt r.val) (fitSq r.val)
      square whereAt (bellOn r.val a) (bellOn r.val a) majority (commonPauli r.val) (commonMinor r.val).card (cutoff lam C)
      (privateColumn r.val u) (carriedSpectator r u) (privateClear r.val) (coeffSqR r · i) (allowSqR r)
      (e r.val) (z r.val) (slotEq r).1 (slotEq r).2 (transportedRight r · i) (allowR r)
      (letterSq r) (hLetterSq r)
      (fun v => congrArg (fun a' : ℂ =>
        privateClear r.val ((mbqcOriginalRosterInputEquiv (plansAt r.val) (privateRef r.val)) v).1 * a')
        (congrFun (columnEq r u) ((mbqcOriginalRosterInputEquiv (plansAt r.val) (privateRef r.val)) v).2))
      (matrixR r a i) ν
  have letterMatches (r : Active) (E : MasterLetters ≃ SquareLetters r.val)
      (hE : ∀ key : Fin (mbqcPlanVertices (plans profile)) → Key,
        toSquareWord r.val (key ∘ (finCongr (congrArg mbqcVertexCount (sameGeo r.val))).symm) =
          E (masterSquareWord key)) (ν : Label) :
      letterSq r (E (letterMaster ν)) = letter r ν := by
    let useWord : (Fin (mbqcPlanVertices (plans profile)) → Key) → Label :=
      originalGraphSourceWord (plans profile) (hPlaced profile) T modeAt
    have onto : Function.Surjective useWord :=
      originalGraphSourceWord_surjective (plans profile) (hPlaced profile) T modeAt
    let key : Fin (mbqcPlanVertices (plans profile)) → Key := (onto ν).choose
    have keyWord : useWord key = ν := (onto ν).choose_spec
    let movedKey := key ∘ (finCongr (congrArg mbqcVertexCount (sameGeo r.val))).symm
    let canonicalKey := describe r.val ((mbqcOriginalRosterInputKeysEquiv (plansAt r.val)).symm movedKey)
    have keyOnMaster : masterSquareWord key = letterMaster ν :=
      (hLetterMaster key).trans (congrArg letterMaster.toFun keyWord)
    calc
      _ = letterSq r (E (masterSquareWord key)) := congrArg (fun n => letterSq r (E n)) keyOnMaster.symm
      _ = letterSq r (toSquareWord r.val movedKey) := congrArg (letterSq r).toFun (hE key).symm
      _ = canonicalKey := (hLetterSq r movedKey).symm
      _ = letter r ν := (letterEq r key).trans (congrArg (letter r).toFun keyWord)
  have accepts (r : Active) (a : B) :
      rspTagReplyAccepted (p profile).side (priorLog r.val) ((reply prover.steps[stop]? a).take (V.msgBound x)) = true ↔
        pass a :=
    Iff.of_eq (congrArg (fun s : Bool => s = true)
      ((cell.originalGraphBell_modeBook (p profile).modes (modesAt r.val) (hModes profile)
        (hLen r.val) majority (V.msgBound x) a).2.symm))
  have oneRosterRead (r : Active) : cell.eval (literalRoster r.val) =
      ∑ l : FramePair, ∑ b : FramePair, graphRecordedFrameMean cell.originalGraphRecordScale pass (row r.val l b) := by
    refine (carriedRead r).trans ?_
    apply protocolNativeGraphOriginalRecordedOutput_selectedCells (U := U) (A := A) (O := O) (S := workspace)
      (I := cell.OriginalRawArm) (F := F profile) (L := Label)
      front prover x stop (V.msgBound x) (p profile).side (sameGeo r.val) (place r.val) (columns r.val)
      (priorLog r.val) (privateClear r.val) (carriedSpectator r) (equatorAt r.val) (compAt r.val)
      (transportedLeft r) (transportedRight r) (selected r.val) (allowL r) (allowR r) (observer r)
      cell.originalGraphRecordScale (frame r) (letter r) (letter r) frameTable (fun l => (frameEq r l).symm)
      pass (accepts r) base (paired r.val)
    intro u a i θ τ l b _hpass
    let ν := letterMaster l.2
    let ω := letterMaster b.2
    have active : decide (fullActive r.val) = true := decide_eq_true_eq.mpr r.property
    have hCast := (packed u a i θ τ ν ω r.val).2.2.2.2.2.2.2.2 active
    have hKeys := longKeys u a i θ τ ν ω r.val
    have leftLabel := letterMatches r (EL u a i θ τ ν ω r.val) (fun k => (hKeys k).1) l.2
    have rightLabel := letterMatches r (ER u a i θ τ ν ω r.val) (fun k => (hKeys k).2) b.2
    have hActive : fullActive r.val := r.property
    refine ⟨active,rfl,?_,?_,?_⟩
    · have hReal := modelL r u a i (EL u a i θ τ ν ω r.val ν)
      let actual (l : LettersAt r.val) := mbqcOriginalRosterSourceFourierSide (equatorAt r.val) (compAt r.val)
        (fun j => if allowL r j then bellOn r.val a * transportedLeft r j i else 0)
        (fun v => privateClear r.val ((mbqcOriginalRosterInputEquiv (plansAt r.val) (privateRef r.val)) v).1 *
          carriedSpectator r u ((mbqcOriginalRosterInputEquiv (plansAt r.val) (privateRef r.val)) v).2) l
      have hAllow : fullAllowL r.val = allowSqL r := funext fun _ => dif_pos hActive
      have hCoeff : (fun k => fullL r.val k i) = (fun k => coeffSqL r k i) := funext fun _ => dif_pos hActive
      have hArm := hCast.1
      first
      | simp only [fullAllowL,fullL,dif_pos hActive] at hArm
        exact hArm.trans (hReal.trans (congrArg actual leftLabel))
      | rw [hAllow,hCoeff] at hArm
        exact hArm.trans (hReal.trans (congrArg actual leftLabel))
    · have hReal := modelR r u a i (ER u a i θ τ ν ω r.val ω)
      let actual (l : LettersAt r.val) := mbqcOriginalRosterSourceFourierSide (equatorAt r.val) (compAt r.val)
        (fun j => if allowR r j then bellOn r.val a * transportedRight r j i else 0)
        (fun v => privateClear r.val ((mbqcOriginalRosterInputEquiv (plansAt r.val) (privateRef r.val)) v).1 *
          carriedSpectator r u ((mbqcOriginalRosterInputEquiv (plansAt r.val) (privateRef r.val)) v).2) l
      have hAllow : fullAllowR r.val = allowSqR r := funext fun _ => dif_pos hActive
      have hCoeff : (fun k => fullR r.val k i) = (fun k => coeffSqR r k i) := funext fun _ => dif_pos hActive
      have hArm := hCast.2
      first
      | simp only [fullAllowR,fullR,dif_pos hActive] at hArm
        exact hArm.trans (hReal.trans (congrArg actual rightLabel))
      | rw [hAllow,hCoeff] at hArm
        exact hArm.trans (hReal.trans (congrArg actual rightLabel))
    · intro raw
      have hObserve : fullObserver r.val = observer r := dif_pos hActive
      let t := (masterAt θ τ).literalPhysicalPathEquiv (sameGeo r.val) raw
      exact congrFun (congrFun (congrFun hObserve a) t.1) t.2.2
  let completeRow (l b : FramePair) (u : U) (a : B) (i : cell.OriginalRawArm) (θ : Angles) (τ : Row → ZMod 4) :=
    (Fintype.card (Roster lam C) : ℝ)⁻¹ • ∑ r : Roster lam C, row r l b u a i θ τ
  have hRead : cell.eval (literal sign profile) =
      ∑ l : FramePair, ∑ b : FramePair, graphRecordedFrameMean cell.originalGraphRecordScale pass (completeRow l b) := by
    have gathered := protocolNativePristineRankedProfileRawReader_frameMeans
      (S := S) front prior V source b lam C P suffixCap boundary (p profile) (hK profile) (hSize profile)
      reference width T f majority q word sign profile cell.originalGraphRecordScale pass row cell
      (fun roster h => oneRosterRead ⟨roster,h⟩)
    refine gathered.trans ?_
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
    apply congrArg (graphRecordedFrameMean cell.originalGraphRecordScale pass)
    funext u a i θ τ
    refine congrArg ((Fintype.card (Roster lam C) : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun r _ => ?_)
    change (if fullActive r then row r l b u a i θ τ else 0) = _
    by_cases hr : fullActive r
    · exact if_pos hr
    · rw [if_neg hr]
      symm
      refine Finset.sum_eq_zero fun path _ => ?_
      have inactive : (paired r u a i θ τ l b).active = false :=
        decide_eq_false_iff_not.mpr hr
      exact (paired r u a i θ τ l b).output_inactive (frameTable l.1) (frameTable b.1) (1 : Matrix Ref Ref ℂ) path inactive
  let _ : Nonempty Angles := ⟨defaultAngles⟩
  have hModeBook : modesAt keyRoster.val = (p profile).modes :=
    congrArg (fun pl => (protocolPreparationFrontSetup source b lam C suffixCap pl).modes) hMasterPlan.symm
  have masterColumns : ∀ i : Fin (plans profile).length, 0 < ((plans profile).get i).shape.columns :=
    protocolRosterPlansFromTape_columns_pos lam C boundary (tape profile)
  have hKeyL (key : Fin (mbqcPlanVertices (plans profile)) → Key) :
      (LR keyRoster).word (key ∘ finCongr masterSize) = masterLetters (masterSquareWord key) :=
    (keyL keyRoster _).trans (masterDescription key)
  have hKeyR (key : Fin (mbqcPlanVertices (plans profile)) → Key) :
      (RR keyRoster).word (key ∘ finCongr masterSize) = masterLetters (masterSquareWord key) :=
    (keyR keyRoster _).trans (masterDescription key)
  let massL (a : F profile × Label) (u : U) (b : B) (i : cell.OriginalRawArm)
      (_ : Angles) (_ : Row → ZMod 4) :=
    nativeOriginalGraphIncomingMass cell (plans profile) masterSize (hModes profile) whereAt majority
      (V.msgBound x) q hCut (LR keyRoster) masterLetters (letterMaster a.2) u b i
  let massR (a : F profile × Label) (u : U) (b : B) (i : cell.OriginalRawArm)
      (_ : Angles) (_ : Row → ZMod 4) :=
    nativeOriginalGraphIncomingMass cell (plans profile) masterSize (hModes profile) whereAt majority
      (V.msgBound x) q hCut (RR keyRoster) masterLetters (letterMaster a.2) u b i
  have positiveL (a : F profile × Label) (u : U) (b : B) (i : cell.OriginalRawArm)
      (θ : Angles) (τ : Row → ZMod 4) : 0 ≤ massL a u b i θ τ :=
    nativeOriginalGraphIncomingMass_nonneg cell (plans profile) masterSize (hModes profile) whereAt majority
      (V.msgBound x) q hCut (LR keyRoster) masterLetters (letterMaster a.2) u b i
  have positiveR (a : F profile × Label) (u : U) (b : B) (i : cell.OriginalRawArm)
      (θ : Angles) (τ : Row → ZMod 4) : 0 ≤ massR a u b i θ τ :=
    nativeOriginalGraphIncomingMass_nonneg cell (plans profile) masterSize (hModes profile) whereAt majority
      (V.msgBound x) q hCut (RR keyRoster) masterLetters (letterMaster a.2) u b i
  have boundedL (frame : F profile) :
      (∑ ν : Label, graphRecordedFrameMean cell.originalGraphRecordScale pass (massL (frame,ν))) ≤
        (2 : ℝ)^T.card * cell.eval (ref profile false) := by
    let incoming := nativeOriginalGraphIncomingFrameMass (A:=Angles) (Q:=Row → ZMod 4) cell (plans profile)
      masterSize (hModes profile) whereAt majority (V.msgBound x) q hCut (LR keyRoster) masterLetters
    change (∑ ν : Label, incoming (letterMaster ν)) ≤ _
    refine (letterMaster.sum_comp incoming).le.trans ?_
    exact (LR keyRoster).incomingCommonFrameReference (A:=Angles) (Q:=Row → ZMod 4) cell (plans profile)
      masterSize (hModes profile) whereAt majority (V.msgBound x) (front.msgBound x) q hCut hModeBook
      masterLetters hKeyL masterColumns hp.2
  have boundedR (frame : F profile) :
      (∑ ν : Label, graphRecordedFrameMean cell.originalGraphRecordScale pass (massR (frame,ν))) ≤
        (2 : ℝ)^T.card * cell.eval (ref profile true) := by
    let incoming := nativeOriginalGraphIncomingFrameMass (A:=Angles) (Q:=Row → ZMod 4) cell (plans profile)
      masterSize (hModes profile) whereAt majority (V.msgBound x) q hCut (RR keyRoster) masterLetters
    change (∑ ν : Label, incoming (letterMaster ν)) ≤ _
    refine (letterMaster.sum_comp incoming).le.trans ?_
    exact (RR keyRoster).incomingCommonFrameReference (A:=Angles) (Q:=Row → ZMod 4) cell (plans profile)
      masterSize (hModes profile) whereAt majority (V.msgBound x) (front.msgBound x) q hCut hModeBook
      masterLetters hKeyR masterColumns hp.2
  refine ⟨OriginalPristineProfileCellBounds.of_recordedMeans (fun neg => cell.eval (literal neg profile)) target error
    ((2 : ℝ)^T.card * cell.eval (ref profile false)) ((2 : ℝ)^T.card * cell.eval (ref profile true))
    sign cell.originalGraphRecordScale cell.originalGraphRecordScale_nonneg pass hError completeRow massL massR hRead hOther
    boundedL boundedR (fun f u a i θ τ _ => positiveL f u a i θ τ)
    (fun f u a i θ τ _ => positiveR f u a i θ τ) ?_⟩
  intro l k u a i θ τ _hBell
  let master := masterAt θ τ
  let leftFrame := frameTable l.1
  let rightFrame := frameTable k.1
  let ν := letterMaster l.2
  let ω := letterMaster k.2
  let cells (r : Roster lam C) := paired r u a i θ τ l k
  let earlier := List.replicate boundary false
  have hPlans : plansAt = originalRankedGraphPlansFromExactCoins lam C earlier :=
    funext fun r => (originalRankedGraphPlansFromExactCoins_pristineRosterTape lam C boundary r).symm
  have hη : bornWeight (sourceSpectator u) = 1 :=
    cell.originalGraphSpectator_mass (p profile).modes (hModes profile) majority u
  have draw : ((Fintype.card (Roster lam C) : ℂ)⁻¹ •
      ∑ r : Roster lam C, ∑ path : master.LiteralPhysicalPath,
        (cells r).output leftFrame rightFrame (1 : Matrix Ref Ref ℂ) path) =
      completeRow l k u a i θ τ := by
    funext o
    simp only [completeRow,row,cells,leftFrame,rightFrame,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
      Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  have estimate := originalRankedGraphActualSigned_centered_ofPlans (A := A) (S := Ref)
    front prior V lam C decode earlier master masterColumns square (μ^3) d checks distance
    (leftIn u a i ν) (rightIn u a i ω) leftFrame rightFrame (sourceSpectator u) hη (1 : Matrix Ref Ref ℂ)
    plansAt hPlans cells (fun r => arms u a i θ τ ν ω r false leftFrame) (fun r => arms u a i θ τ ν ω r true rightFrame)
  have hSquareCard : square.card = T.card := by
    have hSquare : square = T.map (finCongr (hK profile)).toEmbedding :=
      nativeSourceCanonicalRawCell_markedPositions (rfl : K lam C = K lam C) T f (hK profile)
    exact (congrArg Finset.card hSquare).trans (Finset.card_map _)
  have hSquareSmall : square.card ≤ d := hSquareCard.trans_le hT.le
  have hSigned := estimate (by
    intro raw below
    exact originalRankedGraphSourceLowCell_centered (S := workspace) master raw masterColumns plansAt cells masterSize place
      (hSize profile) square whereAt (sourceBell a) majority sourcePauli cell.minority (cutoff lam C)
      (sourceSpectator u) (1 : Matrix Ref Ref ℂ) (gL u a i θ τ ν ω) (gR u a i θ τ ν ω)
      (fun r => EL u a i θ τ ν ω r ν) (fun r => ER u a i θ τ ν ω r ω)
      (leftIn u a i ν) (rightIn u a i ω) leftFrame rightFrame d hSquareSmall
      (fun o => (target o : ℂ)) (nativeFactorizableError 0 checks distance (μ^3 : ℕ))
      (nativeFactorizableError_nonneg 0 checks distance (μ^3 : ℕ))
      (fun _ => rfl) (fun _ => rfl)
      (fun r => (packed u a i θ τ ν ω r).2.2.2.2.1)
      (fun r => (packed u a i θ τ ν ω r).2.2.2.2.2.1)
      (fun r => (packed u a i θ τ ν ω r).2.2.2.2.2.2.1)
      (fun r => (packed u a i θ τ ν ω r).2.2.2.2.2.2.2.1)
      (frameSquare l.1) (frameSquare k.1) (hFrameSquare l.1).symm (hFrameSquare k.1).symm
      (by
        have hRosterObserver (h : Roster lam C) :
            (∀ p, (cells h).guardedObserver raw p = 0) ∨
            ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase pubFamily
              lam C prover (tapeAt h) ((cells h).guardedObserver raw) := by
          by_cases hh : fullActive h
          · let r : Active := ⟨h,hh⟩
            let t := master.literalPhysicalPathEquiv (sameGeo h) raw
            have hGuard : (cells h).active = true := decide_eq_true_eq.mpr hh
            have hObs : (cells h).guardedObserver raw = observer r a t.1 t.2.2 := by
              rw [OriginalRankedGraphPairCell.guardedObserver,if_pos hGuard]
              change fullObserver h a t.1 t.2.2 = observer r a t.1 t.2.2
              have hObserver : fullObserver h = observer r := dif_pos hh
              exact congrFun (congrFun (congrFun hObserver a) t.1) t.2.2
            rw [hObs]
            exact actualPadFamily r a t.1 t.2.2
          · have hGuard : (cells h).active = false := decide_eq_false_iff_not.mpr hh
            left
            intro p
            rw [OriginalRankedGraphPairCell.guardedObserver,if_neg (by rw [hGuard]; decide)]
            rfl
        have hLow (j : Fin (protocolPreparationJobs lam C).length) :
            originalRankedGraphMasterHigh master lam C j square (μ^3) raw = false :=
          Bool.eq_false_iff.mpr (fun high => below ⟨j,high⟩)
        have hMarkBound : square.card ≤ 2*(8*μ) := by
          change square.card ≤ 8*μ at hSquareSmall
          omega
        have low := hLowTail (P := prover) (Z := workspace) (p := plans profile)
          (cap := front.msgBound x) (start := stop+1) (r := (p profile).side)
          (m := mbqcVertexCount (protocolPreparationGeometry lam C)) master raw cells place
          (hSize profile) square hMarkBound whereAt (sourceBell a) majority sourcePauli cell.minority
          (cutoff lam C) (sourceSpectator u) leftFrame rightFrame (gL u a i θ τ ν ω) (gR u a i θ τ ν ω)
          (fun r => EL u a i θ τ ν ω r ν) (fun r => ER u a i θ τ ν ω r ω)
          (leftIn u a i ν) (rightIn u a i ω)
        refine low ?_ ?_ ?_ ?_ ?_ hRosterObserver hLow
        · intro r
          rfl
        · intro r
          rfl
        · intro r
          rfl
        · intro r
          exact (packed u a i θ τ ν ω r).2.2.2.2.2.2.1
        · intro r
          exact (packed u a i θ τ ν ω r).2.2.2.2.2.2.2.1))
  have hResult := hSigned
  simpa only [draw,massL,massR,nativeOriginalGraphIncomingMass,Matrix.one_mulVec] using hResult
