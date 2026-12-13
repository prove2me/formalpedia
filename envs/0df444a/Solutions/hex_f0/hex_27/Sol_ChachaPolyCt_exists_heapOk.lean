-- Prove2me | solution 1 for ChachaPolyCt.exists_heapOk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T16:51:37.431065+00:00
-- url     : https://prove2.me/submissions/30086aeb-5084-42a5-8dff-40c07efb6e59
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_30.hex_df.Thm_ChachaPolyCt_heapReach_mallocOk
import Theorems.hex_be.hex_54.Thm_ChachaPolyCt_heapReach_callocOk
import Theorems.hex_28.hex_73.Thm_ChachaPolyCt_heapReach_realloc_nullOk
import Theorems.hex_b2.hex_3a.Thm_ChachaPolyCt_heapReach_reallocOk
import Theorems.hex_c8.hex_b2.Thm_ChachaPolyCt_heapReach_free_nullOk
import Theorems.hex_29.hex_37.Thm_ChachaPolyCt_heapReach_freeOk

open ChachaPolyCt Arm64

namespace Q805

theorem metaReadable_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable
  unfold Mem.vmMeta at h
  split at h <;> split at h <;> simp_all

theorem heapLive_frame {env : HeapEnv} {L : Live} {s s' : State} (h : HeapLive env L s)
    (hf : HeapFrame env L s s') : HeapLive env L s' := by
  refine ⟨h.1, fun e he => ⟨(h.2 e he).1, fun a ha => ?_⟩⟩
  obtain ⟨⟨hp, hm⟩, ho, hi⟩ := (h.2 e he).2 a ha
  obtain ⟨hpa, hva⟩ := hf.1 a
  exact ⟨⟨hpa ▸ hp, (metaReadable_congr hva).trans hm⟩, ho, hi⟩

theorem heapReach_live {prog : Program} {env L R b n t s}
    (h : HeapReach prog env L R b n t s) : HeapLive env L s := by
  induction h with
  | init => exact ⟨List.Pairwise.nil, by simp⟩
  | frame _ hf ih => exact heapLive_frame ih hf
  | mono _ _ _ _ ih => exact ih
  | _ => assumption

theorem exists_heapOk_dev : ∀ k, KernelOk k → ∃ HInv, HeapOk (kernelProgram k) HInv := by
  intro k hk
  exact ⟨HeapReach (kernelProgram k),
    { init := fun env s R b n t I T h1 h2 h3 h4 h5 => HeapReach.init h1 h2 h3 h4 h5
      frame := fun env L R b n t s s' h hf => HeapReach.frame h hf
      mono := fun env L R b n t b' n' t' s h h1 h2 h3 => HeapReach.mono h h1 h2 h3
      live := fun env L R b n t s h => heapReach_live h
      malloc := heapReach_mallocOk k hk
      calloc := heapReach_callocOk k hk
      realloc_null := heapReach_realloc_nullOk k hk
      realloc := heapReach_reallocOk k hk
      free_null := heapReach_free_nullOk k hk
      free := heapReach_freeOk k hk }⟩

end Q805

open Q805 in
theorem solution : ∀ k, KernelOk k → ∃ HInv, HeapOk (kernelProgram k) HInv :=
  exists_heapOk_dev
