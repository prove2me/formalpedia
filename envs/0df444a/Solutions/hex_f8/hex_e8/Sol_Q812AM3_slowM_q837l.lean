-- Prove2me | solution 1 for Q812AM3.slowM_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T16:19:49.255241+00:00
-- url     : https://prove2.me/submissions/360fccdb-8377-4a88-b0b3-49291cdb6d4a

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_66.hex_cc.Thm_ChachaPolyCt_ml2_vaRoomGap
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_7b.hex_70.Thm_Q772_Wrote_mono_q837l
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_e6.hex_23.Thm_Q772_isRw_congr_q837l
import Theorems.hex_44.hex_b0.Thm_Q772_read64_congr_q837l
import Theorems.hex_14.hex_de.Thm_Q812AM3_AC_hal_q837l
import Theorems.hex_77.hex_e3.Thm_Q812AM3_AC_hlt_q837l
import Theorems.hex_21.hex_61.Thm_Q812AM3_AC_mb_q837l
import Theorems.hex_5e.hex_a3.Thm_Q812AM3_AC_os_q837l
import Theorems.hex_dd.hex_79.Thm_Q812AM3_AC_short_q837l
import Theorems.hex_2c.hex_3c.Thm_Q812AM3_AC_si_q837l
import Theorems.hex_02.hex_02.Thm_Q812AM3_AC_sp80_q837l
import Theorems.hex_98.hex_40.Thm_Q812AM3_AC_stk_q837l
import Theorems.hex_7a.hex_e0.Thm_Q812AM3_AC_w336Rw_q837l
import Theorems.hex_07.hex_3d.Thm_Q812AM3_AC_win336_q837l
import Theorems.hex_b4.hex_19.Thm_Q812AM3_ctxB_q837l
import Theorems.hex_6a.hex_73.Thm_Q812AM3_ctxF_q837l
import Theorems.hex_be.hex_d9.Thm_Q812AM3_ctxW_cases_q837l
import Theorems.hex_75.hex_a9.Thm_Q812AM3_ctxW_img_q837l
import Theorems.hex_cc.hex_27.Thm_Q812AM3_ctxW_mut_q837l
import Theorems.hex_26.hex_2f.Thm_Q812AM3_ctxW_toNat2_q837l
import Theorems.hex_7d.hex_5b.Thm_Q812AM3_ctx_image_q837l
import Theorems.hex_9b.hex_6e.Thm_Q812AM3_ctx_word_q837l
import Theorems.hex_63.hex_1a.Thm_Q812AM3_fB_nat_q837l
import Theorems.hex_28.hex_17.Thm_Q812AM3_fM_rd_q837l
import Theorems.hex_0e.hex_d2.Thm_Q812AM3_fM_rwN_q837l
import Theorems.hex_f9.hex_26.Thm_Q812AM3_fM_wrote_q837l
import Theorems.hex_91.hex_50.Thm_Q812AM3_fR_hi_q837l
import Theorems.hex_ce.hex_3d.Thm_Q812AM3_getElem_snoc_q837l
import Theorems.hex_41.hex_af.Thm_Q812AM3_inR_sub_q837l
import Theorems.hex_43.hex_3f.Thm_Q812AM3_inRange_add_q837l
import Theorems.hex_b6.hex_7e.Thm_Q812AM3_isRw_of_lazy_q837l
import Theorems.hex_e2.hex_96.Thm_Q812AM3_keepF64i_q837l
import Theorems.hex_13.hex_ae.Thm_Q812AM3_lazy_dflt_q837l
import Theorems.hex_87.hex_04.Thm_Q812AM3_mDirect_q837l
import Theorems.hex_8d.hex_38.Thm_Q812AM3_mRun_q837l
import Theorems.hex_86.hex_b1.Thm_Q812AM3_mz_out_q837l
import Theorems.hex_16.hex_82.Thm_Q812AM3_mz_perm_in_q837l
import Theorems.hex_7f.hex_20.Thm_Q812AM3_mz_rd_in_q837l
import Theorems.hex_d4.hex_2c.Thm_Q812AM3_mz_vm_in_q837l
import Theorems.hex_0b.hex_38.Thm_Q812AM3_nimg_page_q837l
import Theorems.hex_90.hex_03.Thm_Q812AM3_np_inMetaArea_q837l
import Theorems.hex_11.hex_8e.Thm_Q812AM3_pRun_q837l
import Theorems.hex_6a.hex_59.Thm_Q812AM3_pg_bytes_q837l
import Theorems.hex_83.hex_da.Thm_Q812AM3_rM1_rd_q837l
import Theorems.hex_8b.hex_d4.Thm_Q812AM3_rM1_u64_q837l
import Theorems.hex_ba.hex_34.Thm_Q812AM3_rM1_wrote_q837l
import Theorems.hex_4a.hex_16.Thm_Q812AM3_slowTail_q837l
import Theorems.hex_2d.hex_2c.Thm_Q812AM3_spnf_perm_q837l
import Theorems.hex_d6.hex_35.Thm_Q812AM3_spnf_rd_q837l
import Theorems.hex_7b.hex_fb.Thm_Q812AM3_spnf_vm_q837l
import Theorems.hex_35.hex_92.Thm_Q812AM3_sub_inR_q837l
import Theorems.hex_71.hex_63.Thm_Q812AM3_top_rw_q837l
import Theorems.hex_7d.hex_18.Thm_Q812AM3_u64_rwN_q837l
import Theorems.hex_53.hex_df.Thm_Q812AM3_u64_same_q837l
import Theorems.hex_66.hex_73.Thm_Q812AM3_uhi_q837l
import Theorems.hex_aa.hex_29.Thm_Q812AM3_valid_none_q837l
import Theorems.hex_9c.hex_8e.Thm_Q812AM3_win50_set_q837l
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_cb.hex_2f.Thm_Q812Fr2_len_leBytes32_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l
import Theorems.hex_2e.hex_42.Thm_Q812L2_valid_congr_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZF
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch's `TailH`

`bytes_tr'` (bytes kept with permissions and metadata kept on the read-write bytes),
`u64_same`, `ctxW_cases`, `inR_sub` / `sub_inR` (ranges against `(a - x).toNat`), `getElem_snoc`,
`mArgs` (the new page and reservation of the branch).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem bytes_tr' {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (hP : ∀ x, IsRw m x → m'.perm x = m.perm x) (hV : ∀ x, IsRw m x → m'.vmMeta x = m.vmMeta x)
    (hR : ∀ i, i < bs.length → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨Q772.isRw_congr_q837l ⟨hP _ (h i hi).1, hV _ (h i hi).1⟩ (h i hi).1, (hR i hi).trans (h i hi).2⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZG
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `mmap` branch with `ctx.brk = -1`

`slowM`: from `0x100bc10` (`SlowK`'s state) with `avail_meta_areas = 0` and `ctx.brk = -1`:
`pRun`, `mDirect`, `mRun` (the reservation `[x, x + 4096 * 2^(shift+1))` from `ml2_vaRoomGap`),
then `slowTail` with `mArgs p.st x`, `rs' = rs ++ [(x, 2^(shift+1))]`, `NR = [x, x + 4096 * N)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

set_option maxHeartbeats 4000000 in
theorem slowM_q837l_oai {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hav : p.st.availMetaAreas = 0) (hcb : p.st.ctxBrk = -1#64) {T : Bool → State}
    (hT : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) :
    TR k s T (QA env p s) := by
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have h80 := c.sp80_q837l
  have hstk := (c.stk_q837l false).1
  have hsp48 := (c.stk_q837l false).2.1
  unfold allocMetaStack at hstk
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have hmb := c.mb_q837l
  have hsep := (hmb false).2.1
  have habs := (hmb false).2.2.1
  -- windows
  have w40 : ∀ a, Win (fB (s false).sp) 0x40 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; rw [hBn] at h; omega
  have w50 : ∀ a, InRange (fB (s false).sp) 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold InRange at h; unfold Win; rw [hBn] at h; omega
  have w50' : ∀ a, Win (s false).sp 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; omega
  have winRw : ∀ b a, Win (s false).sp 336 a → IsRw (s b).mem a := fun b a h => (c.w336Rw_q837l b h).1
  have winNI : ∀ a, Win (s false).sp 336 a → ¬ InImage a := fun a h => (c.w336Rw_q837l false h).2
  have hms : metaShort p.st 1 = true := by simp [metaShort, hring, hc0]
  obtain ⟨-, -, hnr, hva⟩ := c.short_q837l false hms
  have hctx := fun b => (hmb b).1.1
  -- the reservation size
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ (p.st.metaAllocShift + 1) := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by
    rw [hN, Nat.pow_succ]; have := Nat.one_le_two_pow (n := p.st.metaAllocShift); omega
  have hnB : 4096 * N ≤ p.B := by rw [hN]; exact hnr
  obtain ⟨base0, hb0⟩ := ChachaPolyCt.ml2_vaRoomGap _ 0 p.B (4096 * N) hva (by omega) (by omega) hnB
  have hN48 : 4096 * N < 2 ^ 48 := by
    obtain ⟨-, -, h3, -, h5, -⟩ := hb0
    unfold MMAP_MIN_ADDR at h3; unfold USER_VA_LIMIT at h5; omega
  have hs64 : p.st.metaAllocShift < 64 := Nat.lt_of_not_le (fun hc => by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 65 ≤ p.st.metaAllocShift + 1 by omega)
    rw [← hN] at this; omega)
  -- the frame and the image words
  obtain ⟨VV, hVV⟩ : ∃ VV : Bool → BitVec 5 → BitVec 64, VV = fun b =>
      upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount) := ⟨_, rfl⟩
  have hT2 : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (VV b) none (s b).os := by subst hVV; exact hT
  have hBo : (fB (s false).sp).toNat + 0x50 < 2 ^ 64 := by rw [hBn]; omega
  have hfi : ∀ y, InRange (fB (s false).sp) 0x50 y → ¬ InImage y := fun y hy => winNI y (w50 y hy)
  have pgI : ∀ i, i < 8 → InImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have pgW : ∀ i, i < 8 → InWritableImage (0x1010fa8#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InWritableImage InRange
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; right; simp; omega
  have ctxI : ∀ c0, c0 + 8 ≤ 0x3a0 → ∀ i, i < 8 →
      InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun c0 hc i hi =>
    ctx_image_q837l (ctx_word_q837l c0 i (by omega))
  have hpgF : ∀ b, U64At (fM (s b) (fB (s false).sp)) 0x1010fa8#64 4096#64 := fun b =>
    keepF64i_q837l c b pgI (pg_bytes_q837l ((hmb b).2.2.2.2.2.2.2.2.2.2.2.2)
      (fun i hi => (c.eok b).2.1 _ (pgW i hi)))
  have u28F : ∀ b, U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + 0x28#64) 0#64 := fun b => by
    have := ctxF_q837l c b (c0 := 0x28) (by omega) (hctx b).2.2.2.2.2.2.1
    rwa [hav] at this
  have rM : ∀ b (x y : BitVec 64), (∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) →
      U64At (fM (s b) (fB (s false).sp)) x y →
      U64At (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)) x y := fun b x y hx h =>
    rM1_u64_q837l (by omega) (fun o ho => fM_rwN_q837l c b o ho) hfi hx h
  -- `0x100bc10` to `0x100bc34`
  refine pRun_q837l (B := fB (s false).sp) hT2 (fun b => c.hlt_q837l b) c.hal_q837l (by omega)
    (fun b o ho => fM_rwN_q837l c b o ho) hfi (fun b => by subst hVV; simp [upd]) hpgF u28F
    (fun T1 v1 h1' h24' hhi1 hT1 => ?_)
  -- `0x100bc34` to `0x100bc70`
  refine mDirect_q837l hT1 (fun b => c.hlt_q837l b) h1' (fun b => rM b _ _ (ctxI 0x398 (by omega)) (by
      have := ctxF_q837l c b (c0 := 0x398) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rwa [hcb, show (-1#64 : BitVec 64) = 0xffffffffffffffff#64 by decide] at this))
    (fun T2 hT2' => ?_)
  -- the memory at `0x100bc70`
  have W0 : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem
      (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)) := fun b =>
    ((fM_wrote_q837l c b).mono_q837l w50').trans_q837l ((rM1_wrote_q837l hBo (fun o ho => fM_rwN_q837l c b o ho)).mono_q837l w50)
  have hpo : (s false).os.physMemAvail = (s true).os.physMemAvail := by
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := c.os_q837l
    exact o11
  refine mRun_q837l (sh := p.st.metaAllocShift) (N := N) hk hT2' (fun b => c.hlt_q837l b) c.hal_q837l (by rw [hBn]; omega)
    (fun b a ha => (W0 b).isRw_q837l (winRw b a (w40 a ha))) (fun a ha => winNI a (w40 a ha))
    (fun b => by
      rw [upd, if_neg (by decide), hhi1 b 20#5 (by decide) (by decide)]
      subst hVV; simp [upd, fR])
    (fun b => by rw [upd, if_neg (by decide)]; exact h24' b)
    (fun b => u64_rwN_q837l (rM b _ _ (ctxI 0x28 (by omega)) (u28F b)))
    (fun b => rM b _ _ (ctxI 0x30 (by omega)) (ctxF_q837l c b (c0 := 0x30) (by omega) (hctx b).2.2.2.2.2.2.2.1))
    (fun b => u64_rwN_q837l (rM b _ _ (ctxI 0x48 (by omega))
      (ctxF_q837l c b (c0 := 0x48) (by omega) (hctx b).2.2.2.2.2.2.2.2.2.2.1)))
    (fun b => rM b _ _ pgI (hpgF b)) hN hs64 hN48
    ⟨base0, valid_congr_q837l (fun a => (W0 false).perm a) hb0⟩
    (fun a => by rw [(W0 false).perm, (W0 true).perm]; exact c.low.2.2.2.2.1 a)
    (fun a => by rw [(W0 false).vm, (W0 true).vm]; exact c.low.2.2.2.2.2.1 a) hpo
    (fun b => by have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this; omega)
    (fun T3 Mt x v3 hx Wt U28 U30 U48 hhi3 h20' h21' hT3 => ?_)
  -- the reservation
  obtain ⟨-, -, hxlo, hxal, hxhi, -⟩ := id hx
  unfold MMAP_MIN_ADDR at hxlo; unfold USER_VA_LIMIT at hxhi; unfold PAGE_SIZE at hxal
  have hv0 : ∀ b y, (y - x).toNat < 4096 * N → (s b).mem.perm y = none := fun b y h => by
    have h0 := valid_none_q837l hx h
    rw [(W0 false).perm] at h0
    cases b
    · exact h0
    · rw [← c.low.2.2.2.2.1 y]; exact h0
  have hvM : ∀ b y, (y - x).toNat < 4096 * N →
      (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).perm y = none := fun b y h => by
    rw [(W0 b).perm]; exact hv0 b y h
  have ePt : (x + 4096#64).toNat = x.toNat + 4096 := toNat_add_ofNat_q837l _ _ (by omega)
  have eAt : (x + 4096#64 + 4096#64).toNat = x.toNat + 8192 := by
    rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]
  have PinNR : ∀ y, InRange (x + 4096#64) 4096 y → InRange x (4096 * N) y := fun y h => by
    unfold InRange at h ⊢; rw [ePt] at h; omega
  have subP : ∀ y, (y - (x + 4096#64)).toNat < 4096 → InRange (x + 4096#64) 4096 y := fun y h =>
    sub_inR_q837l (by rw [ePt]; omega) h
  have subX : ∀ y, (y - x).toNat < 4096 * N → InRange x (4096 * N) y := fun y h =>
    sub_inR_q837l (by omega) h
  have nrNI : ∀ y, InRange x (4096 * N) y → ¬ InImage y := fun y h =>
    nimg_page_q837l (c.ld false) (c.eok false) (fun a ha => hv0 false a (inR_sub_q837l ha)) hxal (by omega) h
  have nmNR : ∀ b y, (s b).mem.perm y ≠ none → ¬ InRange x (4096 * N) y := fun b y hp h =>
    hp (hv0 b y (inR_sub_q837l h))
  have rwNR : ∀ b y, IsRw (s b).mem y → ¬ InRange x (4096 * N) y := fun b y h =>
    nmNR b y (by rw [h.1]; simp)
  have winNR : ∀ y, Win (s false).sp 336 y → ¬ InRange x (4096 * N) y := fun y h =>
    rwNR false y (winRw false y h)
  -- the final memory
  have PMo : ∀ b y, ¬ InRange x (4096 * N) y → (Mt b).perm y = (s b).mem.perm y := fun b y h => by
    rw [(Wt b).perm, spnf_perm_q837l, if_neg, (mz_out_q837l (fun h' => h (subX y h'))).1, (W0 b).perm]
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact h (PinNR y (subP y hc.1.1))
  have PMi : ∀ b y, InRange (x + 4096#64) 4096 y → (Mt b).perm y = some Perm.rw := fun b y h => by
    have hs := inR_sub_q837l (PinNR y h)
    rw [(Wt b).perm, spnf_perm_q837l, if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [mz_perm_in_q837l (hvM b y hs) hs]
    exact ⟨⟨inR_sub_q837l h, rfl⟩, rfl⟩
  have PMn : ∀ b y, InRange x (4096 * N) y → ¬ InRange (x + 4096#64) 4096 y →
      (Mt b).perm y = some Perm.protNone := fun b y h h' => by
    have hs := inR_sub_q837l h
    rw [(Wt b).perm, spnf_perm_q837l, if_neg, mz_perm_in_q837l (hvM b y hs) hs]
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact h' (subP y hc.1.1)
  have VMo : ∀ b y, ¬ InRange x (4096 * N) y → (Mt b).vmMeta y = (s b).mem.vmMeta y := fun b y h => by
    rw [(Wt b).vm, spnf_vm_q837l, (mz_out_q837l (fun h' => h (subX y h'))).2.1, (W0 b).vm]
  have VMi : ∀ b y, InRange x (4096 * N) y → (Mt b).vmMeta y = some VmMeta.defaultMeta :=
    fun b y h => by
      have hs := inR_sub_q837l h
      rw [(Wt b).vm, spnf_vm_q837l, mz_vm_in_q837l (hvM b y hs) hs]
  have LZi : ∀ b y, InRange x (4096 * N) y → (Mt b).isLazyFree y = false := fun b y h =>
    lazy_dflt_q837l (VMi b y h)
  have RD : ∀ b y, ¬ Win (s false).sp 336 y → ¬ CtxW y → ¬ InRange x (4096 * N) y →
      (Mt b).read8 y = (s b).mem.read8 y := fun b y h1 h2 h3 => by
    rw [(Wt b).rd y (fun h => h.elim (fun hw => h1 (w40 y hw)) h2), spnf_rd_q837l,
      (mz_out_q837l (fun h' => h3 (subX y h'))).2.2, (W0 b).rd y h1]
  have RDn : ∀ b y, InRange x (4096 * N) y → (Mt b).read8 y = 0#8 := fun b y h => by
    have hs := inR_sub_q837l h
    rw [(Wt b).rd y (fun h' => h'.elim (fun hw => winNR y (w40 y hw) h)
      (fun hc => nrNI y h (ctxW_img_q837l hc))), spnf_rd_q837l, mz_rd_in_q837l (hvM b y hs) hs]
  have rwT : ∀ b y, IsRw (s b).mem y → IsRw (Mt b) y := fun b y h =>
    Q772.isRw_congr_q837l ⟨PMo b y (rwNR b y h), VMo b y (rwNR b y h)⟩ h
  -- the frame
  have frOK : ∀ o, o + 8 ≤ 0x50 → ∀ i, i < 8 →
      ¬ Win (fB (s false).sp) 0x40 (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ CtxW (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange x (4096 * N) (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by
      have hin : InRange (fB (s false).sp) 0x50
          (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
        unfold InRange; rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega
      refine ⟨fun h => ?_, fun h => hfi _ hin (ctxW_img_q837l h), winNR _ (w50 _ hin)⟩
      unfold Win at h; rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)] at h; omega
  have rdR : ∀ b y, (¬ Win (fB (s false).sp) 0x40 y ∧ ¬ CtxW y ∧ ¬ InRange x (4096 * N) y) →
      (Mt b).read8 y = (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).read8 y :=
    fun b y h => by
      rw [(Wt b).rd y (fun h' => h'.elim h.1 h.2.1), spnf_rd_q837l, (mz_out_q837l (fun h' => h.2.2 (subX y h'))).2.2]
  have r64 : ∀ b o, o + 8 ≤ 0x50 →
      (Mt b).read64 (fB (s false).sp + BitVec.ofNat 64 o) =
        (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).read64
          (fB (s false).sp + BitVec.ofNat 64 o) := fun b o ho =>
    Q772.read64_congr_q837l (P := fun y => ¬ Win (fB (s false).sp) 0x40 y ∧ ¬ CtxW y ∧
      ¬ InRange x (4096 * N) y) (rdR b) _ (frOK o ho)
  have r640 : ∀ b, (Mt b).read64 (fB (s false).sp) =
      (rM1 (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)).read64 (fB (s false).sp) := fun b => by
    have := r64 b 0 (by omega)
    rwa [show fB (s false).sp + BitVec.ofNat 64 0 = fB (s false).sp by simp] at this
  have e18 : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  have e28 : fB (s false).sp + 0x20#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e38 : fB (s false).sp + 0x30#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x38 := by
    rw [BitVec.add_assoc]; rfl
  have RR := fun b => rM1_rd_q837l (fM (s b) (fB (s false).sp)) (VV b) (fB (s false).sp)
  have FR := fun b => fM_rd_q837l (s b) (fB (s false).sp)
  have vv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → VV b j = (s b).regs.read j :=
    fun b j h1 h2 h3 => by
      subst hVV
      show upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 _ j = _
      rw [uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1]
      exact fR_hi_q837l _ _ _ j h1 h2 h3
  -- context words
  have ctxImg : ∀ j, j < 0x3a0 → InImage (mallocCtxAddr + BitVec.ofNat 64 j) := fun j hj => by
    unfold InImage InRange mallocCtxAddr
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have ctxT : ∀ b (c0 : Nat), c0 + 8 ≤ 0x3a0 → (c0 + 8 ≤ 0x28 ∨ (0x38 ≤ c0 ∧ c0 + 8 ≤ 0x48) ∨
      0x50 ≤ c0) → ∀ {w : BitVec 64},
      U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U64At (Mt b) (mallocCtxAddr + BitVec.ofNat 64 c0) w := fun b c0 hc hd w h =>
    bytes_tr' (fun y hy => PMo b y (rwNR b y hy)) (fun y hy => VMo b y (rwNR b y hy))
      (fun i hi => by
        rw [len_leBytes64_q837l] at hi
        have hI : InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := by
          rw [add_ofNat_add_q837l]; exact ctxImg _ (by omega)
        refine RD b _ (fun hw => winNI _ hw hI) (fun hw => ?_) (fun hn => nrNI _ hn hI)
        have := ctxW_toNat2_q837l hw
        rw [ctxB_q837l c0 i (by omega)] at this; omega) h
  have ctxT32 : ∀ b (c0 : Nat), c0 + 4 ≤ 0x28 → ∀ {w : BitVec 32},
      U32At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U32At (Mt b) (mallocCtxAddr + BitVec.ofNat 64 c0) w := fun b c0 hc w h =>
    bytes_tr' (fun y hy => PMo b y (rwNR b y hy)) (fun y hy => VMo b y (rwNR b y hy))
      (fun i hi => by
        rw [len_leBytes32_q837l] at hi
        have hI : InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := by
          rw [add_ofNat_add_q837l]; exact ctxImg _ (by omega)
        refine RD b _ (fun hw => winNI _ hw hI) (fun hw => ?_) (fun hn => nrNI _ hn hI)
        have := ctxW_toNat2_q837l hw
        rw [ctxB_q837l c0 i (by omega)] at this; omega) h
  have ctx0T : ∀ b {w : BitVec 64}, U64At (s b).mem mallocCtxAddr w → U64At (Mt b) mallocCtxAddr w :=
    fun b w h => by
      have := ctxT b 0 (by omega) (Or.inl (by omega)) (w := w)
        (by rwa [show mallocCtxAddr + BitVec.ofNat 64 0 = mallocCtxAddr by simp])
      rwa [show mallocCtxAddr + BitVec.ofNat 64 0 = mallocCtxAddr by simp] at this
  -- regions
  have newR : ∀ y, InMRegion (npSt p.st (mArgs p.st x)) (p.rs ++ [(x, N)]) y →
      InMRegion p.st p.rs y ∨ InRange x (4096 * N) y := by
    intro y hy
    rcases hy with h | h | ⟨r, hr, h⟩ | h
    · exact Or.inl (Or.inl h)
    · rcases np_inMetaArea_q837l.mp h with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inr (PinNR y h')
    · rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨r, hr, h⟩)))
      · rw [List.mem_singleton] at hr; subst hr; exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  have hfl := (hmb false).2.2.2.2.2.2.2.2.2.2.1
  refine slowTail_q837l c hring hc0 hinit (a := mArgs p.st x) (rs' := p.rs ++ [(x, N)])
    (NR := InRange x (4096 * N)) (Mt := Mt) (O := fun b => mpOs (s b).os)
    { fr29 := fun b => by rw [r640, (RR b).2.2.2.2.1, (FR b).1]
      fr30 := fun b => by rw [r64 b 8 (by omega), (RR b).2.2.2.2.2.1, (FR b).2.1]
      fr19 := fun b => by rw [r64 b 0x10 (by omega), (RR b).2.2.2.2.2.2.1, (FR b).2.2.1]
      fr20 := fun b => by
        rw [e18, r64 b 0x18 (by omega), ← e18, (RR b).2.2.2.2.2.2.2, (FR b).2.2.2]
      fr21 := fun b => by
        rw [r64 b 0x20 (by omega), (RR b).1]
        exact vv b 21#5 (by decide) (by decide) (by decide)
      fr22 := fun b => by
        rw [e28, r64 b 0x28 (by omega), ← e28, (RR b).2.1]
        exact vv b 22#5 (by decide) (by decide) (by decide)
      fr23 := fun b => by
        rw [r64 b 0x30 (by omega), (RR b).2.2.1]
        exact vv b 23#5 (by decide) (by decide) (by decide)
      fr24 := fun b => by
        rw [e38, r64 b 0x38 (by omega), ← e38, (RR b).2.2.2.1]
        exact vv b 24#5 (by decide) (by decide) (by decide)
      fw := fun b o ho i hi => rwT b _ (winRw b _ (w50' _ (win50_set_q837l h80 o ho i hi)))
      u0 := fun b => ctx0T b (hctx b).1
      u8 := fun b => ctxT32 b 0x08 (by omega) (hctx b).2.1
      uc := fun b => ctxT32 b 0x0c (by omega) (hctx b).2.2.1
      u10 := fun b => by
        have := ctxT b 0x10 (by omega) (Or.inl (by omega)) (hctx b).2.2.2.1
        rw [hring] at this; exact this
      u28 := fun b => by
        show U64At _ _ (BitVec.ofNat 64 (2 ^ (p.st.metaAllocShift + 1) - 2 + 1))
        rw [← hN, show N - 2 + 1 = N - 1 by omega]; exact U28 b
      u30 := fun b => U30 b
      u38 := fun b => ctxT b 0x38 (by omega) (Or.inr (Or.inl (by omega)))
        (hctx b).2.2.2.2.2.2.2.2.1
      u40 := fun b => ctxT b 0x40 (by omega) (Or.inr (Or.inl (by omega)))
        (hctx b).2.2.2.2.2.2.2.2.2.1
      u398 := fun b => by
        have := ctxT b 0x398 (by omega) (Or.inr (Or.inr (by omega)))
          (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hcb, show (-1#64 : BitVec 64) = 0xffffffffffffffff#64 by decide] at this; exact this
      avb := rfl
      cnt := by show 2 ^ (p.st.metaAllocShift + 1) - 2 + 1 < 2 ^ 64; rw [← hN]; omega
      prw := fun b i hi => isRw_of_lazy_q837l (PMi b _ (inRange_add_q837l (by rw [ePt]; omega) hi))
        (LZi b _ (PinNR _ (inRange_add_q837l (by rw [ePt]; omega) hi)))
      pnr := fun i hi => PinNR _ (inRange_add_q837l (by rw [ePt]; omega) hi)
      pv := fun b y hy => ⟨PMo b y hy, VMo b y hy⟩
      rd := fun b y hy => RD b y (fun h => hy (Or.inl h)) (fun h => hy (Or.inr (Or.inl (ctxW_mut_q837l h))))
        (fun h => hy (Or.inr (Or.inr h)))
      nreg := fun y hy => Or.inr (Or.inr (Or.inl ⟨(x, N), by simp, hy⟩))
      nfp := fun b y hy => Or.inl ⟨hv0 b y (inR_sub_q837l hy), nrNI y hy⟩
      nfz := fun b y hy => Or.inl (hv0 b y (inR_sub_q837l hy))
      pAl := by show (x + 4096#64).toNat % 4096 = 0; rw [ePt]; omega
      pLo := by show 65536 ≤ (x + 4096#64).toNat; rw [ePt]; omega
      pHi := by show (x + 4096#64).toNat + 4096 ≤ 2 ^ 48; rw [ePt]; omega
      pe := fun y => by
        by_cases h : InRange x (4096 * N) y
        · by_cases h' : InRange (x + 4096#64) 4096 y
          · rw [PMi false y h', PMi true y h']
          · rw [PMn false y h h', PMn true y h h']
        · rw [PMo false y h, PMo true y h]; exact c.low.2.2.2.2.1 y
      ve := fun y => by
        by_cases h : InRange x (4096 * N) y
        · rw [VMi false y h, VMi true y h]
        · rw [VMo false y h, VMo true y h]; exact c.low.2.2.2.2.2.1 y
      ml := fun a ha => by
        by_cases hw : Win (s false).sp 336 a
        · exact absurd (Or.inr (c.win336_q837l false hw)) ha
        by_cases hc : CtxW a
        · obtain ⟨i, hi, e | e | e⟩ := ctxW_cases_q837l hc <;> subst e
          · exact u64_same_q837l (U28 false) (U28 true) hi
          · exact u64_same_q837l (U30 false) (U30 true) hi
          · exact u64_same_q837l (U48 false) (U48 true) hi
        by_cases hn : InRange x (4096 * N) a
        · rw [RDn false a hn, RDn true a hn]
        · rw [RD false a hw hc hn, RD true a hw hc hn]
          exact c.low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
      os := by
        obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := c.os_q837l
        exact ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, by simp only [mpOs]; rw [o11]⟩
      osf := fun b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ph := fun b => by
        have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this
        show (s b).os.physMemAvail - 4096 + 4096 = _; omega
      brk := fun b => (hmb b).1.2.2.2.2.2.1
      gr := fun y hy => by
        rcases hy with h | h | ⟨r, hr, h⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (np_inMetaArea_q837l.mpr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl ⟨r, List.mem_append_left _ hr, h⟩))
        · exact Or.inr (Or.inr (Or.inr h))
      new := fun b y hy => (newR y hy).elim Or.inl (fun h => Or.inr (hv0 b y (inR_sub_q837l h)))
      mg := fun b => ⟨[(x, 4096 * N)], by simp, by simpa using hnB, fun y hy => by
        by_cases h : InRange x (4096 * N) y
        · exact Or.inr ⟨_, List.mem_singleton_self _, h⟩
        · rw [PMo b y h] at hy; exact Or.inl hy⟩
      lz := fun b i hi => by
        have hi' : i < 4096 * (2 ^ (p.st.metaAllocShift + 1) - 2) := hi
        rw [← hN] at hi'
        show (Mt b).isLazyFree (x + 4096#64 + 4096#64 + BitVec.ofNat 64 i) = false
        rw [add_ofNat_add_q837l, add_ofNat_add_q837l]
        exact LZi b _ (inRange_add_q837l (by omega) (by omega))
      sep := by
        refine ⟨fun y hy => ?_, hsep.2.1, fun y ht => ?_, fun i j hi hj hij y h1 h2 => ?_,
          fun y hy hb => ?_, fun y h => ?_, ?_, fun k hk => ?_⟩
        · rcases newR y hy with h | h
          · exact hsep.1 y h
          · refine ⟨by unfold InRange at h; omega, by unfold InRange at h; omega, fun ho => ?_,
              nrNI y h⟩
            have := (hmb false).2.2.2.2.2.2.1 y ho
            rw [hv0 false y (inR_sub_q837l h)] at this; cases this
        · obtain ⟨h1, h2⟩ := hsep.2.2.1 y ht
          refine ⟨fun ⟨r, hr, h⟩ => ?_, h2⟩
          rcases List.mem_append.mp hr with hr | hr
          · exact h1 ⟨r, hr, h⟩
          · rw [List.mem_singleton] at hr; subst hr
            have := (top_rw_q837l (hmb false).1.2.2.2.1 ht).1
            rw [hv0 false y (inR_sub_q837l h)] at this; cases this
        · rw [getElem_snoc_q837l] at h1 h2
          by_cases hi' : i < p.rs.length <;> by_cases hj' : j < p.rs.length
          · rw [dif_pos hi'] at h1; rw [dif_pos hj'] at h2
            exact hsep.2.2.2.1 i j hi' hj' hij y h1 h2
          · rw [dif_pos hi'] at h1; rw [dif_neg hj'] at h2
            have := (hmb false).2.2.2.2.2.2.2.2.1 y (Or.inl ⟨_, List.getElem_mem hi', h1⟩)
            rw [hv0 false y (inR_sub_q837l h2)] at this; cases this
          · rw [dif_neg hi'] at h1; rw [dif_pos hj'] at h2
            have := (hmb false).2.2.2.2.2.2.2.2.1 y (Or.inl ⟨_, List.getElem_mem hj', h2⟩)
            rw [hv0 false y (inR_sub_q837l h1)] at this; cases this
          · simp at hi hj; omega
        · obtain ⟨r, hr, h⟩ := hy
          rcases List.mem_append.mp hr with hr | hr
          · exact hsep.2.2.2.2.1 y ⟨r, hr, h⟩ hb
          · rw [List.mem_singleton] at hr; subst hr
            have := (hmb false).2.2.2.2.2.2.2.2.1 y (Or.inr hb)
            rw [hv0 false y (inR_sub_q837l h)] at this; cases this
        · rcases np_inMetaArea_q837l.mp h with h | h
          · rcases hsep.2.2.2.2.2.1 y h with ⟨r, hr, h'⟩ | h'
            · exact Or.inl ⟨r, List.mem_append_left _ hr, h'⟩
            · exact Or.inr h'
          · exact Or.inl ⟨(x, N), by simp, PinNR y h⟩
        · show (p.rs ++ [(x, N)]).length = p.st.metaAllocShift + 1
          rw [List.length_append, hsep.2.2.2.2.2.2.1]; rfl
        · rw [getElem_snoc_q837l]
          by_cases hk' : k < p.rs.length
          · rw [dif_pos hk']; exact hsep.2.2.2.2.2.2.2 k hk'
          · rw [dif_neg hk']
            have : k = p.rs.length := by simp at hk; omega
            rw [this, hsep.2.2.2.2.2.2.1]; exact hN
      air := fun h => ⟨(x, N), by simp, by
        show x.toNat + 4096 ≤ (x + 4096#64 + 4096#64).toNat ∧
          (x + 4096#64 + 4096#64).toNat + 4096 * (2 ^ (p.st.metaAllocShift + 1) - 2) ≤ x.toNat + 4096 * N
        rw [eAt, ← hN]; omega⟩
      rmap := fun b y hy => by
        by_cases h : InRange x (4096 * N) y
        · by_cases h' : InRange (x + 4096#64) 4096 y
          · rw [PMi b y h']; rfl
          · rw [PMn b y h h']; rfl
        · rw [PMo b y h]
          refine (hmb b).2.2.2.2.2.2.2.2.1 y ?_
          rcases hy with ⟨r, hr, h'⟩ | h'
          · rcases List.mem_append.mp hr with hr | hr
            · exact Or.inl ⟨r, hr, h'⟩
            · rw [List.mem_singleton] at hr; subst hr; exact absurd h' h
          · exact Or.inr h'
      pnone := fun b i hi => by
        have hi' : i < 4096 * (2 ^ (p.st.metaAllocShift + 1) - 2) := hi
        rw [← hN] at hi'
        show (Mt b).perm (x + 4096#64 + 4096#64 + BitVec.ofNat 64 i) = _
        rw [add_ofNat_add_q837l, add_ofNat_add_q837l]
        refine PMn b _ (inRange_add_q837l (by omega) (by omega)) (fun h => ?_)
        unfold InRange at h; rw [ePt, toNat_add_ofNat_q837l _ _ (by omega)] at h; omega
      si1 := fun h => by
        show (x + 4096#64 + 4096#64).toNat % 4096 = 0 ∧ 65536 ≤ (x + 4096#64 + 4096#64).toNat ∧
          (x + 4096#64 + 4096#64).toNat + 4096 * (2 ^ (p.st.metaAllocShift + 1) - 2) ≤ 2 ^ 48
        rw [eAt, ← hN]; omega
      si2 := i11
      si3 := by show p.st.brkCur.toNat ≤ _; omega
      si4 := by show (0xffffffffffffffff#64 : BitVec 64) ≠ 0#64; decide
      si5 := fun h => absurd rfl h
      si6 := fun h => by
        show 2 ^ (p.st.metaAllocShift + 1 + 1) - 2 - 2 * (p.st.metaAllocShift + 1) ≤
          (p.st.metaAreas.filter MetaAreaDesc.fromMmap).length + (if true = true then 1 else 0) +
            (2 ^ (p.st.metaAllocShift + 1) - 2)
        simp only [if_true]
        rw [Nat.pow_succ 2 (p.st.metaAllocShift + 1), ← hN]
        by_cases hs0 : 0 < p.st.metaAllocShift
        · have := i28.1 hs0
          rw [← hN, hav] at this; omega
        · have : p.st.metaAllocShift = 0 := by omega
          rw [this] at hN; simp at hN; omega }
    hT3 h20' h21'
    (fun b j h25 h29 h30 => by
      rw [hhi3 b j h25 h30, upd, if_neg (fun e => by subst e; simp at h25),
        hhi1 b j (by omega) (fun e => by subst e; simp at h25)]
      exact vv b j (by omega) h29 h30)

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.slowM_q837l_oai := @Q812AM3.slowM_q837l_oai
