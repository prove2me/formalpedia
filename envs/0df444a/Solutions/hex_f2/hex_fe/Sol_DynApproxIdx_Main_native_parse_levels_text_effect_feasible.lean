-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_text_effect_feasible
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T04:05:58.168647+00:00
-- url     : https://prove2.me/submissions/4598dca5-216e-496d-ae47-ab34e9fd856f

import Definitions.hex_f7.hex_24.Def_DynApproxIdx_Main_NativeParseLevelsTextEffectFeasible
import Theorems.hex_c1.hex_fc.Thm_DynApproxIdx_Main_native_parse_levels_effect
import Theorems.hex_54.hex_a4.Thm_DynApproxIdx_Main_native_parse_levels_sound
import Theorems.hex_fa.hex_be.Thm_DynApproxIdx_Main_native_parse_levels_text_lift

open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextEffectFeasible DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open DynApproxIdx.Main.NativeParseLevelsEffect DynApproxIdx.Main.NativeParseLevelsSound DynApproxIdx.Main.NativeParseLevelsTextLift
open DynApproxIdx.Main.NativeRunEditDirectory DynApproxIdx.Main.NativeRunEditDirectoryOrigin DynApproxIdx.Main.NativeEditDirectoryStepOrigin
open DynApproxIdx.Main.NativeEditLayerMeaning DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeExecuteEditLayerFramed
open DynApproxIdx.Main.NativeExecuteEditLayerOrigin DynApproxIdx.Main.NativeParseLevelsAdvance DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeLazyParseSide (Cache)
open DynApproxIdx.Main.LocalParseSplice (applies)
open DynApproxIdx.Main.DirectoryParseRepair (highReady minSource)
open DynApproxIdx.Main.TemporarySideJournal (observe)
open DynApproxIdx.Main.MeasuredSequence
open Classical

theorem solution :
    DynApproxIdx.Main.NativeParseLevelsTextEffectFeasible.Spec := by
  intro w K N p W cache c d ops arenas D H U rows xs dones decs names j hi dec name edit before after
    hImage hj hop horiginal hdecode haligned happly hbefore hFits heffect
  rcases hImage with ⟨hParse, hSound⟩
  rcases heffect with ⟨scan, execution, wo, wn, words, root, so, sn, L', L'', u, v, start,
    beforeCommit, commitOut, done, hScan, hCoin, hMem, hOutcome, hFrame, hDict, hd⟩
  have hWitness : scan ≤ NativeSelectEditPass.budget ∧
      (run K.P K.ω c scan).coinPos = c.coinPos ∧
      (∀ i, 128 ≤ i → (run K.P K.ω c scan).mem i = c.mem i) ∧
      Outcome N (NativeEditDirectoryStep.bodyAt K.pc p.op) p W cache K.P K.ω
        (run K.P K.ω c scan) execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
      Frame p W cache K.ω (run K.P K.ω c scan) u v so sn L' L'' beforeCommit ∧
      NativeExecuteEditLayerOrigin.PublishedDictionary K.σ p wo wn root u v :=
    ⟨hScan, hCoin, hMem, hOutcome, hFrame, hDict⟩
  have facts := hFits scan execution wo wn words root so sn L' L'' u v start beforeCommit
    commitOut done hWitness
  rcases facts with ⟨hReady, hSeparated, hj', hMode, hArena, hPass, hLayers, hTable, hRow,
    hOld, hU, hRoom, hScale, hHiScale, hBases, hOldMid, hNewMid, hSo, hSn, hPackets,
    hWork, hJournal, hLog, hFaithful⟩
  have hImageResult := native_parse_levels_effect w N (NativeEditDirectoryStep.bodyAt K.pc p.op)
    p W cache K.P K.ω c (run K.P K.ω c scan) execution wo wn words root so sn L' L'' u v
    start beforeCommit commitOut done ops arenas D H U rows xs dones decs names j hi dec name
    hParse hMem hReady hSeparated hj' hMode hArena hPass hLayers hTable hRow hOld hU hRoom hScale
    hHiScale hBases hOldMid hNewMid hSo hSn hPackets hWork hJournal hLog hOutcome hFrame hFaithful
  rcases hImageResult with ⟨hImageBody, hHigh⟩
  have hObs : TemporarySideJournal.observe d =
      TemporarySideJournal.observe (run K.P K.ω (run K.P K.ω c scan) execution) := by
    rw [hd]
    rfl
  have hImageNext : Image ops arenas D H (p.current.top+wo+wn+words) U
      (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (commitOut.mem 54)
        (p.update wo wn).result))
      (Function.update xs j (p.update wo wn).result)
      (Function.update dones (NativeParseInfo.kind (ops j)) done)
      (Function.update decs j dec) (Function.update names j name)
      (TemporarySideJournal.observe d) := by
    rw [hObs]
    exact hImageBody
  have hSoundNext := native_parse_levels_sound H xs j p hSound hj horiginal
  have hResult : (p.update wo wn).result = p.current.result := by
    simp [Plan.update, NativeFinishEditPatch.RowUpdate.result]
  have hFamilyNext : NativeParseLevelsSound.Family H
      (Function.update xs j (p.update wo wn).result) := by
    simpa [hResult] using hSoundNext
  have hImageSoundNext : ImageWithSound ops arenas D H (p.current.top+wo+wn+words) U
      (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (commitOut.mem 54)
        (p.update wo wn).result))
      (Function.update xs j (p.update wo wn).result)
      (Function.update dones (NativeParseInfo.kind (ops j)) done)
      (Function.update decs j dec) (Function.update names j name)
      (TemporarySideJournal.observe d) := ⟨hImageNext, hFamilyNext⟩
  have hLift := native_parse_levels_text_lift ops arenas D H p.current.top U rows xs dones decs names
    (TemporarySideJournal.observe c) j p edit before after ⟨hParse, hSound⟩ hj hop horiginal hdecode
    haligned happly hbefore
  have hText : flatten (asMeasured p (p.update wo wn).result) = after := by
    have hCurrent : (p.update wo wn).result = p.current.result := hResult
    simpa [hCurrent] using hLift.1
  exact ⟨scan, execution, wo, wn, words, root, so, sn, L', L'', u, v, start, beforeCommit,
    commitOut, done, hScan, hOutcome, hFrame, hImageSoundNext, hHigh, hText⟩

