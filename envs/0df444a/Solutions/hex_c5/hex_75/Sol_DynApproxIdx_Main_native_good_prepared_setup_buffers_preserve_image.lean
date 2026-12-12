-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_setup_buffers_preserve_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T17:59:39.23548+00:00
-- url     : https://prove2.me/submissions/284e73c5-94e8-4930-bf7c-86295384bcc5

import Definitions.hex_b8.hex_4b.Def_DynApproxIdx_Main_NativeGoodPreparedSetupBuffersPreserveImage
import Theorems.hex_3b.hex_d3.Thm_DynApproxIdx_Main_native_good_standard_prepared_buffers_preserve_image
import Theorems.hex_02.hex_b8.Thm_DynApproxIdx_Main_native_standard_companions_below_edit_scratch
import Theorems.hex_33.hex_27.Thm_DynApproxIdx_Main_native_good_parse_image_memory_frame

open DynApproxIdx.Main
open NativeGoodPreparedSetupBuffersPreserveImage NativeGoodStandardPreparedBuffersPreserveImage
open NativeStandardCompanionsBelowEditScratch NativeGoodDistinctPointerInstall
open NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsInit
open NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair
open NativePrepareEditPatchBuffers OrderedNameTable DualPatchFringes MeasuredSpliceCompanion
open RangeTree.RAM

private theorem preparedSetupSeqInv {R : ℕ} {a b : Cmd} {s t : NatState} {n : ℕ}
    (h : BEval R (.seq a b) s n t) :
    ∃ m n' u, n=m+n' ∧ BEval R a s m u ∧ BEval R b u n' t := by
  cases h with
  | seq ha hb => exact ⟨_, _, _, rfl, ha, hb⟩

private theorem preparedSetupFrame (R bo bn U : ℕ) (s d : NatState)
    (h : BEval R (Cmd.seq (NativeGoodDistinctPointerInstall.program bo bn)
      (.store (.lit (FixedScaleController.header + 7)) (.lit U))) s 3 d) :
    ∀ j, 160 ≤ j → d.mem j = s.mem j := by
  unfold NativeGoodDistinctPointerInstall.program at h
  obtain ⟨m,n,u,hlen,hptr,hhead⟩ := preparedSetupSeqInv h
  obtain ⟨m1,m2,v,hptrlen,hfirst,hsecond⟩ := preparedSetupSeqInv hptr
  have hf : 1=m1 := by cases hfirst; rfl
  have hs : 1=m2 := by cases hsecond; rfl
  have hh : 1=n := by cases hhead; rfl
  have hm : m=2 := by omega
  have hn : n=1 := hh.symm
  subst m n
  have frame1 : ∀ j, j ≠ 149 → v.mem j = s.mem j := by
    intro j hj
    cases hfirst with
    | store ha he hv =>
      change Function.update s.mem 149 bo j = s.mem j
      rw [Function.update_of_ne]
      simpa using hj
  have frame2 : ∀ j, j ≠ 149 → j ≠ 150 → u.mem j = s.mem j := by
    intro j hj149 hj150
    cases hsecond with
    | store hb hf hw =>
      change Function.update v.mem 150 bn j = s.mem j
      rw [Function.update_of_ne]
      · exact frame1 j hj149
      · simpa using hj150
  intro j hj
  cases hhead with
  | store hc hi hv =>
    change Function.update u.mem (FixedScaleController.header + 7) U j = s.mem j
    rw [Function.update_of_ne]
    · exact frame2 j (by omega) (by omega)
    · norm_num [FixedScaleController.header]
      omega


theorem solution : DynApproxIdx.Main.NativeGoodPreparedSetupBuffersPreserveImage.Spec := by
  intro R B jobs U H ops arenas harenas D top rows xs dones decs names final d' dOut op i bo bn before after w side
  intro image hhigh hD hU htop hsetup hbo hbn hresult
  have setupFrame : ∀ j, 160 ≤ j → d'.mem j = final.mem j :=
    preparedSetupFrame R bo bn U final d' hsetup
  have directoryFrame : ∀ c, D ≤ c → c < top → d'.mem c = final.mem c := by
    intro c hcD hctop
    exact setupFrame c (by omega)
  have companionFrame : ∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      d'.mem (base (arenaAt ops arenas l).C q+k) =
        final.mem (base (arenaAt ops arenas l).C q+k) := by
    intro l hl q hq k hk
    rcases image.1.1.levels l hl with ⟨_, _, hlimit, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hqU : q < U := by simpa [hlimit] using hq
    have hlow := native_standard_companions_below_edit_scratch R B jobs U H ops arenas harenas hU l hl q hqU k hk
    exact setupFrame _ (by omega)
  have imagePrepared : ImageWithNoLetter ops arenas D H top U rows xs dones decs names d' :=
    native_good_parse_image_memory_frame ops arenas D H top U rows xs dones decs names final d'
      image hhigh directoryFrame companionFrame
  exact native_good_standard_prepared_buffers_preserve_image R B jobs U H ops arenas harenas
    D top rows xs dones decs names d' dOut op i bo bn before after w side
    imagePrepared hhigh hD hU htop hbo hbn hresult

