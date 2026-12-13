-- Prove2me | solution 1 for Q794N.exit512_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:34.452528+00:00
-- url     : https://prove2.me/submissions/d469372e-0e25-47bd-90ec-cb9d07804760

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_e4.hex_0d.Thm_Q772_Poly_cmpf_c_q809l
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_a0.hex_5a.Thm_Q772_Poly_ex_bcond_q809l
import Theorems.hex_08.hex_9f.Thm_Q772_Poly_ex_cmpi_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_15.hex_73.Thm_Q772_Wrote_rwN_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
import Theorems.hex_2a.hex_29.Thm_Q783_ChN_Cx_frw_q809l
import Theorems.hex_12.hex_9b.Thm_Q783_ChN_canRead_rwN_q809l
import Theorems.hex_cc.hex_d5.Thm_Q783_ChN_enc_len_q809l
import Theorems.hex_99.hex_34.Thm_Q783_ChN_ex_addsp_q809l
import Theorems.hex_c3.hex_9b.Thm_Q783_ChN_loop_q809l
import Theorems.hex_dc.hex_c5.Thm_Q794N_Cx_zx8_q809l
import Theorems.hex_04.hex_c4.Thm_Q794N_RaOutN_at_q809l
import Theorems.hex_1a.hex_a1.Thm_Q794N_RaOutN_seg_q809l
import Theorems.hex_68.hex_68.Thm_Q794N_addf_z_q809l
import Theorems.hex_9c.hex_76.Thm_Q794N_dec_mi_q809l
import Theorems.hex_5b.hex_eb.Thm_Q794N_epi5_q809l
import Theorems.hex_23.hex_d1.Thm_Q794N_ex_addsi_q809l
import Theorems.hex_e7.hex_61.Thm_Q794N_exb_q809l
import Theorems.hex_4d.hex_6a.Thm_Q794N_foldl_mi_q809l
import Theorems.hex_61.hex_40.Thm_Q794N_gadd_q809l
import Theorems.hex_2b.hex_12.Thm_Q794N_gal_q809l
import Theorems.hex_19.hex_93.Thm_Q794N_grw_q809l
import Theorems.hex_14.hex_c6.Thm_Q794N_gw128_q809l
import Theorems.hex_f2.hex_90.Thm_Q794N_inp_ns_q809l
import Theorems.hex_a4.hex_9d.Thm_Q794N_kldpD_q809l
import Theorems.hex_25.hex_91.Thm_Q794N_kmi_q809l
import Theorems.hex_4f.hex_c6.Thm_Q794N_kstpQ_q809l
import Theorems.hex_87.hex_52.Thm_Q794N_lb_ar_q809l
import Theorems.hex_57.hex_80.Thm_Q794N_lb_rb_q809l
import Theorems.hex_4f.hex_5b.Thm_Q794N_lb_rd64_q809l
import Theorems.hex_ae.hex_7e.Thm_Q794N_loop256_q809l
import Theorems.hex_b1.hex_37.Thm_Q794N_out_ns_q809l
import Theorems.hex_b9.hex_88.Thm_Q794N_reach_zx8_q809l
import Theorems.hex_cb.hex_e9.Thm_Q794N_rows_sub1_q809l
import Theorems.hex_c0.hex_77.Thm_Q794N_rv_r_q809l
import Theorems.hex_b3.hex_43.Thm_Q794N_setVr_vf_q809l
import Theorems.hex_00.hex_01.Thm_Q794N_sh_of_q809l
import Theorems.hex_bb.hex_10.Thm_Q794N_shv_r_q809l
import Theorems.hex_30.hex_dc.Thm_Q794N_subs3_ok_q809l
import Theorems.hex_30.hex_ee.Thm_Q794N_subs3_s_q809l
import Theorems.hex_ae.hex_ca.Thm_Q794N_subs3_v_q809l
import Theorems.hex_a3.hex_6f.Thm_Q794N_ushr2_ok_q809l
import Theorems.hex_b2.hex_19.Thm_Q794N_ushr2_s_q809l
import Theorems.hex_0a.hex_cc.Thm_Q794N_ushr2_v_q809l
import Theorems.hex_f7.hex_ab.Thm_Q794N_vshr_four_q809l
import Theorems.hex_e6.hex_3f.Thm_Q794N_zero6_ok_q809l
import Theorems.hex_f0.hex_59.Thm_Q794N_zero6_s_q809l
import Theorems.hex_b4.hex_0d.Thm_Q794N_zx8_read_q809l

section
-- module Solutions.Q809L.Q783.ChNohwEpi
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.code' (X : Cx E F lo out inp n) {b : Bool} {m : Memory}
    (w : Wrote (Ar F lo out n) (E b).mem m) : Code m :=
  code_wrote_q809l (X.code b) w (fun x hx => by
    rcases hx with h | h
    · exact X.rwo b x h
    · exact X.srw b x h)

end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q794N.Head256
/-!
# q794n: the 256-byte loop from its head `0x10093c0` to the branch `0x10097e0`

The setup of the scalar block and the three NEON blocks, the ten double rounds, the final additions.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem Sh.congr' {E0 : State} {F lo out inp : BitVec 64} {n : Nat} {key nonce P : List (BitVec 8)}
    {ctr : BitVec 32} {i : Nat} {V V' : Vw}
    (h : Sh E0 F lo out inp n key nonce P ctr i V) (hm : V'.m = V.m) (hsp : V'.sp = V.sp)
    (hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 15 → V'.v j = V.v j)
    (h0 : V'.r 0#5 = V.r 0#5) (h1 : V'.r 1#5 = V.r 1#5) (h29 : V'.r 29#5 = V.r 29#5)
    (h31 : V'.r 31#5 = V.r 31#5) : Sh E0 F lo out inp n key nonce P ctr i V' :=
  ⟨⟨h29.trans h.frm.x29, hsp.trans h.frm.sp, fun q hq => by rw [hm]; exact h.frm.sv q hq,
    h31.trans h.frm.r31, fun j a c => by rw [hv j a c]; exact h.frm.v j a c, by rw [hm]; exact h.frm.w⟩,
    h0.trans h.x0, h1.trans h.x1, h.lt, h.plen, h.nw, by rw [hm]; exact h.outm, by rw [hm]; exact h.inm⟩

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Exit512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: leaving the 512-byte loop (`0x100aadc ..`)

`adds x2, #0x200`; `d8..d15` reloaded (zero-extended); the stack rows wiped; then the epilogue
(no bytes left), the 256-byte loop (at least 192 left) or the scalar block loop. The runs after the
`ldp d` are taken from `zx8 E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 8000000 in
theorem exit512_q809l_oai (X : Cx E F lo out inp n) (raN : RaOutN E) (hlo : lo.toNat + 128 ≤ F.toNat)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (W : Bool → Vw)
    (hW : ∀ b, L5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (W b))
    (hlt : n - 64 * (i + 8) < 512) :
    Reach k E (fun b => mk (E b) (W b) 0x100aadc#64) (Fin' E F lo out n key nonce P ctr) := by
  refine reach_zx8_q809l ?_
  have X' := Cx.zx8_q809l X
  have raN' : RaOutN (fun b => zx8 (E b)) := raN
  have hR : Run E (fun b => zx8 (E b)) := ⟨X.hR.status, X.hR.dit⟩
  have hge : 512 ≤ n - 64 * i := (hW false).ge
  have hn := X.hn
  have hc : ∀ b, Code (W b).m := fun b => X.code' (hW b).w
  have Wsp : ∀ b, (W b).sp = F - 128#64 := fun b => (hW b).sp
  have rdF : ∀ b (c : Nat), c + 8 ≤ 160 → (W b).m.canRead (F + BitVec.ofNat 64 c) 8 = true :=
    fun b c h => canRead_rwN_q809l (X.frw_q809l (hW b).w c 8 h)
  have rdF8 : ∀ b (c : Nat), c + 16 ≤ 160 → (W b).m.canRead (F + BitVec.ofNat 64 c + 8#64) 8 = true :=
    fun b c h => by rw [Cx.fadd_q809l]; exact rdF b (c + 8) (by omega)
  -- adds x2, x2, #0x200
  refine kpure_q809l hR _ 0x100aadc#64 0x100aae0#64 0x9adc _ (by decide +kernel) hc (raN'.at_q809l _)
    (fun b => ex_addsi_q809l _ _ _ 2#5 2#5 0x200#12 rfl rfl) ?_
  -- ushr v0.4s, v31.4s, #2
  refine kmi_q809l hR ushr2 ushr2_ok_q809l 0x9ae0 0x100aae0#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hc (raN'.seg_q809l _ 1 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, ushr2_s_q809l, ushr2_v_q809l, List.foldl_nil]
  -- ldp d8..d15
  refine kldpD_q809l hR 0x100aae4#64 0x100aae8#64 0x9ae4 8#5 9#5 0x80#64 (F + BitVec.ofNat 64 0) (by decide +kernel) hc
    (raN'.at_q809l _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp]; exact gal_q809l X hlo)
    (fun b => by show (W b).sp + _ = _; rw [Wsp]; bv_omega)
    (fun b => rdF b 0 (by omega)) (fun b => rdF8 b 0 (by omega)) ?_
  refine kldpD_q809l hR 0x100aae8#64 0x100aaec#64 0x9ae8 10#5 11#5 0x90#64 (F + BitVec.ofNat 64 16) (by decide +kernel) hc
    (raN'.at_q809l _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp]; exact gal_q809l X hlo)
    (fun b => by show (W b).sp + _ = _; rw [Wsp]; bv_omega)
    (fun b => rdF b 16 (by omega)) (fun b => rdF8 b 16 (by omega)) ?_
  refine kldpD_q809l hR 0x100aaec#64 0x100aaf0#64 0x9aec 12#5 13#5 0xa0#64 (F + BitVec.ofNat 64 32) (by decide +kernel) hc
    (raN'.at_q809l _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp]; exact gal_q809l X hlo)
    (fun b => by show (W b).sp + _ = _; rw [Wsp]; bv_omega)
    (fun b => rdF b 32 (by omega)) (fun b => rdF8 b 32 (by omega)) ?_
  refine kldpD_q809l hR 0x100aaf0#64 0x100aaf4#64 0x9af0 14#5 15#5 0xb0#64 (F + BitVec.ofNat 64 48) (by decide +kernel) hc
    (raN'.at_q809l _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp]; exact gal_q809l X hlo)
    (fun b => by show (W b).sp + _ = _; rw [Wsp]; bv_omega)
    (fun b => rdF b 48 (by omega)) (fun b => rdF8 b 48 (by omega)) ?_
  -- stp q24, q31, [sp], [sp, #0x20], [sp, #0x40]
  have w0 : ∀ b, Wrote (Ar F lo out n) (E b).mem (W b).m := fun b => (hW b).w
  have grw16 : ∀ b (m : Memory), Wrote (Lb lo F) (W b).m m → ∀ c, c + 32 ≤ 288 →
      RwN m (F - 128#64 + BitVec.ofNat 64 c + 16#64) 16 := fun b m w c hc => by
    rw [gadd_q809l]; exact w.rwN_q809l (grw_q809l X hlo b (w0 b) (c + 16) 16 (by omega))
  refine kstpQ_q809l hR 0x100aaf4#64 0x100aaf8#64 0x9af4 24#5 31#5 0#64 (F - 128#64 + BitVec.ofNat 64 0) _
    (by decide +kernel) hc (raN'.at_q809l _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp]; exact gal_q809l X hlo)
    (fun b => by show (W b).sp + _ = _; rw [Wsp])
    (fun b => grw_q809l X hlo b (w0 b) 0 16 (by omega))
    (fun b => grw16 b _ (Wrote.refl_q809l _ _) 0 (by omega))
    (fun b => rfl) ?_
  have L1 : ∀ b (v v' : BitVec 128), Wrote (Lb lo F) (W b).m
      (((W b).m.write128 (F - 128#64 + BitVec.ofNat 64 0) v).write128 (F - 128#64 + BitVec.ofNat 64 0 + 16#64) v') :=
    fun b v v' => by
      rw [gadd_q809l]
      exact gw128_q809l X hlo b (w0 b) (gw128_q809l X hlo b (w0 b) (Wrote.refl_q809l _ _) 0 (by omega) _) 16 (by omega) _
  refine kstpQ_q809l hR 0x100aaf8#64 0x100aafc#64 0x9af8 24#5 31#5 0x20#64 (F - 128#64 + BitVec.ofNat 64 32) _
    (by decide +kernel) (fun b => X.code' (lb_ar_q809l (w0 b) (L1 b _ _))) (raN'.at_q809l _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp]; exact gal_q809l X hlo)
    (fun b => by show (W b).sp + _ = _; rw [Wsp])
    (fun b => (L1 b _ _).rwN_q809l (grw_q809l X hlo b (w0 b) 32 16 (by omega)))
    (fun b => grw16 b _ (L1 b _ _) 32 (by omega))
    (fun b => rfl) ?_
  have L2 : ∀ b (v v' u u' : BitVec 128), Wrote (Lb lo F) (W b).m
      (((((W b).m.write128 (F - 128#64 + BitVec.ofNat 64 0) v).write128 (F - 128#64 + BitVec.ofNat 64 0 + 16#64) v').write128
        (F - 128#64 + BitVec.ofNat 64 32) u).write128 (F - 128#64 + BitVec.ofNat 64 32 + 16#64) u') :=
    fun b v v' u u' => by
      rw [gadd_q809l 32 16]
      exact gw128_q809l X hlo b (w0 b) (gw128_q809l X hlo b (w0 b) (L1 b v v') 32 (by omega) _) 48 (by omega) _
  refine kstpQ_q809l hR 0x100aafc#64 0x100ab00#64 0x9afc 24#5 31#5 0x40#64 (F - 128#64 + BitVec.ofNat 64 64) _
    (by decide +kernel) (fun b => X.code' (lb_ar_q809l (w0 b) (L2 b _ _ _ _))) (raN'.at_q809l _)
    (fun b => by show ((W b).sp &&& _) = _; rw [Wsp]; exact gal_q809l X hlo)
    (fun b => by show (W b).sp + _ = _; rw [Wsp])
    (fun b => (L2 b _ _ _ _).rwN_q809l (grw_q809l X hlo b (w0 b) 64 16 (by omega)))
    (fun b => grw16 b _ (L2 b _ _ _ _) 64 (by omega))
    (fun b => rfl) ?_
  have L3 : ∀ b (v v' u u' t t' : BitVec 128), Wrote (Lb lo F) (W b).m
      (((((((W b).m.write128 (F - 128#64 + BitVec.ofNat 64 0) v).write128 (F - 128#64 + BitVec.ofNat 64 0 + 16#64) v').write128
        (F - 128#64 + BitVec.ofNat 64 32) u).write128 (F - 128#64 + BitVec.ofNat 64 32 + 16#64) u').write128
        (F - 128#64 + BitVec.ofNat 64 64) t).write128 (F - 128#64 + BitVec.ofNat 64 64 + 16#64) t') :=
    fun b v v' u u' t t' => by
      rw [gadd_q809l 64 16]
      exact gw128_q809l X hlo b (w0 b) (gw128_q809l X hlo b (w0 b) (L2 b v v' u u') 64 (by omega) _) 80 (by omega) _
  -- the state at the `b.eq`
  have nr : n - 64 * (i + 8) < 2 ^ 64 := by omega
  have x2v : ∀ b, (W b).r 2#5 + (0x200#12).zeroExtend 64 = BitVec.ofNat 64 (n - 64 * (i + 8)) := fun b => by
    rw [(hW b).x2, BitVec.sub_add_cancel]; congr 1
  suffices H : ∀ Y : Bool → Vw, (∀ b, Wrote (Lb lo F) (W b).m (Y b).m ∧ (Y b).sp = F - 128#64 ∧
      (Y b).r 2#5 = BitVec.ofNat 64 (n - 64 * (i + 8)) ∧ (∀ j : BitVec 5, j ≠ 2#5 → (Y b).r j = (W b).r j) ∧
      (Y b).ps.z = decide (n - 64 * (i + 8) = 0) ∧
      (Y b).v 0#5 = P4 1#32 0#32 0#32 0#32 ∧
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 15 → (Y b).v j = (zx8 (E b)).vregs.read j) ∧
      (∀ j : BitVec 5, j ∈ [24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 31#5] → (Y b).v j = (W b).v j)) →
      Reach k (fun b => zx8 (E b)) (fun b => mk (E b) (Y b) 0x100ab00#64)
        (Fin (fun b => zx8 (E b)) F lo out n key nonce P ctr) by
    refine H _ (fun b => ⟨L3 b _ _ _ _ _ _, Wsp b, ?_, fun j hj => ?_, ?_, ?_, fun j h1 h2 => ?_, fun j hj => ?_⟩)
    · simp (config := { decide := true }) only [setPs_r, setR_r, Poly.set, if_true, setM_r, setM_v, setM_m, setVr_r, setVr_m, setR_m, setPs_m, ↓reduceIte, BitVec.ofNat_eq_ofNat]
      exact x2v b
    · simp only [setPs_r, setR_r, Poly.set, hj, if_false, setM_r, setM_v, setM_m, setVr_r, setVr_m, setR_m, setPs_m, ↓reduceIte, BitVec.ofNat_eq_ofNat]
    · show (AddWithCarry64 _ _ false).2.z = _
      rw [addf_z_q809l, x2v b]
      apply decide_eq_decide.mpr
      constructor
      · intro e; have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr] at this; exact this
      · intro e; rw [e]
    · simp (config := { decide := true }) only [setVr_vf_q809l, setPs_v, setR_v, vrun, List.foldl, VOp.f, vupd,
        if_true, if_false, setM_r, setM_v, setM_m, setVr_r, setVr_m, setR_m, setPs_m, ↓reduceIte, BitVec.ofNat_eq_ofNat]
      rw [(hW b).one, vshr_four_q809l]
    · have hq : ∃ q, q < 8 ∧ j = BitVec.ofNat 5 (8 + q) := ⟨j.toNat - 8, by omega, by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega⟩
      obtain ⟨q, hq, rfl⟩ := hq
      rw [zx8_read_q809l _ _ h1 h2, ← (hW b).dsv q hq]
      obtain _|_|_|_|_|_|_|_|q := q
      all_goals first
        | omega
        | (simp (config := { decide := true }) only [setVr_vf_q809l, setPs_v, setR_v, vrun, List.foldl, VOp.f, vupd,
            if_true, if_false, Nat.reduceAdd, Nat.reduceMul, setM_r, setM_v, setM_m, setVr_r, setVr_m, setR_m, setPs_m, ↓reduceIte, BitVec.ofNat_eq_ofNat]
           try first | rfl | (rw [Cx.fadd_q809l]))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp (config := { decide := true }) only [setVr_vf_q809l, setPs_v, setR_v, vrun, List.foldl, VOp.f, vupd,
          if_true, if_false, setM_r, setM_v, setM_m, setVr_r, setVr_m, setR_m, setPs_m, ↓reduceIte, BitVec.ofNat_eq_ofNat]
  intro Y hY
  have Yc : ∀ b, Code (Y b).m := fun b => X.code' (lb_ar_q809l (w0 b) (hY b).1)
  have Yw : ∀ b, Wrote (Ar F lo out n) (E b).mem (Y b).m := fun b => lb_ar_q809l (w0 b) (hY b).1
  have Ysv : ∀ b q, q < 12 → (Y b).m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav (E b) q := fun b q hq => by
    rw [lb_rd64_q809l X (hY b).1 _ (by omega)]; exact (hW b).sv q hq
  have Yr : ∀ b (j : BitVec 5), j ≠ 2#5 → (Y b).r j = (W b).r j := fun b => (hY b).2.2.2.1
  by_cases h0 : n - 64 * (i + 8) = 0
  · -- the epilogue
    refine kpure_q809l hR (fun b => Y b) 0x100ab00#64 0x100ab38#64 0x9b00 _ (by decide +kernel) Yc (raN'.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x38#64 _ .EQ true (by
        show (Y b).ps.z = true; rw [(hY b).2.2.2.2.1]; simp [h0]) rfl) ?_
    refine epi5_q809l X' raN' Y (fun b => ⟨(Yr b 29#5 (by decide)).trans (hW b).x29, rfl, Ysv b,
      (Yr b 31#5 (by decide)).trans (hW b).r31, fun j h1 h2 => (hY b).2.2.2.2.2.2.1 j h1 h2, Yw b⟩)
      (fun b => (hY b).2.1)
      (fun b m => readBytes m out n = chacha20Encrypt (key b) ctr (nonce b) (P b)) (fun b => ?_)
    have h := (hW b).outm
    rw [show 64 * (i + 8) = n by omega] at h
    rw [lb_rb_q809l X (hY b).1 (out_ns_q809l X (Nat.le_refl n)), h]
    refine List.take_of_length_le ?_
    rw [enc_len_q809l, (hW b).plen]
  -- the rest
  refine kpure_q809l hR (fun b => Y b) 0x100ab00#64 0x100ab04#64 0x9b00 _ (by decide +kernel) Yc (raN'.at_q809l _)
    (fun b => ex_bcond_q809l _ _ _ 0x38#64 _ .EQ false (by
      show (Y b).ps.z = false; rw [(hY b).2.2.2.2.1]; simp [h0]) rfl) ?_
  -- cmp x2, #0xc0
  refine kpure_q809l hR _ 0x100ab04#64 0x100ab08#64 0x9b04 _ (by decide +kernel) Yc (raN'.at_q809l _)
    (fun b => ex_cmpi_q809l _ _ _ 2#5 0x0c0#12 rfl) ?_
  refine kmi_q809l hR subs3 subs3_ok_q809l 0x9b08 0x100ab08#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) Yc (raN'.seg_q809l _ 3 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, subs3_s_q809l, subs3_v_q809l, List.foldl_nil]
  -- add sp, sp, #0x80
  have spF : ∀ b, (Y b).sp + (0x080#12).zeroExtend 64 = F := fun b => by
    rw [(hY b).2.1, show ((0x080#12).zeroExtend 64 : BitVec 64) = 128#64 from rfl]
    bv_omega
  refine kpure_q809l hR _ 0x100ab14#64 0x100ab18#64 0x9b14 (.addSubImm .W64 .ADD .sp .sp 0x080#12 false) (by decide +kernel) Yc (raN'.at_q809l _)
    (fun b => Q783.ChN.ex_addsp_q809l _ _ _ _) ?_ (by decide) (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b h => by
      show ((Y b).sp + (0x080#12).zeroExtend 64).toNat ≤ (E b).sp.toNat
      rw [spF b, X.sp b, toNat_add_of_q809l F 160 (by have := X.fsz; omega)]
      omega)
  have psc : ∀ b, (cmpf ((Y b).r 2#5) ((0x0c0#12).zeroExtend 64)).c = decide (192 ≤ n - 64 * (i + 8)) := fun b => by
    rw [cmpf_c_q809l, (hY b).2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nr]; rfl
  -- facts for both continuations
  have lt : 64 * (i + 8) < n := by omega
  have SH : ∀ b, Sh (zx8 (E b)) F lo out inp n (key b) (nonce b) (P b) ctr (i + 8)
      (shv out inp (rv (zx8 (E b)) F) (i + 8) (Y b).m) := fun b =>
    sh_of_q809l (E := zx8 (E b)) (Yw b) (Ysv b) lt (hW b).plen (hW b).nw
      (by rw [lb_rb_q809l X (hY b).1 (out_ns_q809l X (by omega))]; exact (hW b).outm)
      (by rw [lb_rb_q809l X (hY b).1 (inp_ns_q809l X (by omega))]; exact (hW b).inm)
  have stq : ∀ b q (hq : q < 8), (Y b).r (sreg[q]'(by simp [sreg]; omega)) =
      sw (initState (key b) (ctr + BitVec.ofNat 32 (i + 8)) (nonce b)) q := fun b q hq => by
    rw [Yr b _ (by obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | simp [sreg])]
    exact (hW b).st lt q hq
  by_cases h192 : 192 ≤ n - 64 * (i + 8)
  · refine kpure_q809l hR _ 0x100ab18#64 0x10093c0#64 0x9b18 _ (by decide +kernel) Yc (raN'.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0xffffffffffffe8a8#64 _ .CS true (by
        show (cmpf ((Y b).r 2#5) ((0x0c0#12).zeroExtend 64)).c = true; rw [psc]; simp [h192]) rfl) ?_
    refine loop256_q809l X' raN' key nonce P ctr (i + 8) _ (fun b => ⟨?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_⟩)
    · refine Sh.congr' (SH b) rfl (spF b) (fun j h1 h2 => ?_) ?_ ?_ ?_ ?_
      · show vrun [.sub 27 27 0, .sub 28 28 0, .sub 29 29 0] (Y b).v j = (zx8 (E b)).vregs.read j
        have : j ≠ 27#5 ∧ j ≠ 28#5 ∧ j ≠ 29#5 := by
          refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> (subst e; simp at h2)
        simp only [vrun, List.foldl, VOp.f, vupd, show (27 : BitVec 5) = 27#5 from rfl,
          show (28 : BitVec 5) = 28#5 from rfl, show (29 : BitVec 5) = 29#5 from rfl, this.1, this.2.1, this.2.2,
          if_false]
        exact (hY b).2.2.2.2.2.2.1 j h1 h2
      · show (Y b).r 0#5 = _; rw [Yr b _ (by decide), (hW b).x0]; exact (shv_r_q809l out inp _ (i + 8) (Y b).m).1.symm
      · show (Y b).r 1#5 = _; rw [Yr b _ (by decide), (hW b).x1]; exact (shv_r_q809l out inp _ (i + 8) (Y b).m).2.1.symm
      · show (Y b).r 29#5 = _; rw [Yr b _ (by decide), (hW b).x29]; exact ((shv_r_q809l out inp _ (i + 8) (Y b).m).2.2.1.trans (rv_r_q809l (zx8 (E b)) F).1).symm
      · show (Y b).r 31#5 = _; rw [Yr b _ (by decide), (hW b).r31]
        exact ((shv_r_q809l out inp _ (i + 8) (Y b).m).2.2.2.trans (rv_r_q809l (zx8 (E b)) F).2.1).symm
    · exact (hY b).2.2.1
    · exact stq b q hq
    · simp (config := { decide := true }) only [setSp_v, setPs_v, setR_v, vrun, List.foldl, VOp.f, vupd, if_true, if_false, setM_r, setM_v, setM_m, setVr_r, setVr_m, setR_m, setPs_m, ↓reduceIte, BitVec.ofNat_eq_ofNat]
      rw [(hY b).2.2.2.2.2.2.2 24#5 (by simp), (hY b).2.2.2.2.2.2.2 25#5 (by simp),
        (hY b).2.2.2.2.2.2.2 26#5 (by simp), (hY b).2.2.2.2.2.2.2 27#5 (by simp), (hY b).2.2.2.2.2.1]
      exact rows_sub1_q809l ((hW b).d 0 (by omega)) (by omega)
    · simp (config := { decide := true }) only [setSp_v, setPs_v, setR_v, vrun, List.foldl, VOp.f, vupd, if_true, if_false, setM_r, setM_v, setM_m, setVr_r, setVr_m, setR_m, setPs_m, ↓reduceIte, BitVec.ofNat_eq_ofNat]
      rw [(hY b).2.2.2.2.2.2.2 24#5 (by simp), (hY b).2.2.2.2.2.2.2 25#5 (by simp),
        (hY b).2.2.2.2.2.2.2 26#5 (by simp), (hY b).2.2.2.2.2.2.2 28#5 (by simp), (hY b).2.2.2.2.2.1]
      exact rows_sub1_q809l ((hW b).d 1 (by omega)) (by omega)
    · simp (config := { decide := true }) only [setSp_v, setPs_v, setR_v, vrun, List.foldl, VOp.f, vupd, if_true, if_false, setM_r, setM_v, setM_m, setVr_r, setVr_m, setR_m, setPs_m, ↓reduceIte, BitVec.ofNat_eq_ofNat]
      rw [(hY b).2.2.2.2.2.2.2 24#5 (by simp), (hY b).2.2.2.2.2.2.2 25#5 (by simp),
        (hY b).2.2.2.2.2.2.2 26#5 (by simp), (hY b).2.2.2.2.2.2.2 29#5 (by simp), (hY b).2.2.2.2.2.1]
      exact rows_sub1_q809l ((hW b).d 2 (by omega)) (by omega)
    · simp (config := { decide := true }) only [setSp_v, setPs_v, setR_v, vrun, List.foldl, VOp.f, vupd, if_true, if_false, setM_r, setM_v, setM_m, setVr_r, setVr_m, setR_m, setPs_m, ↓reduceIte, BitVec.ofNat_eq_ofNat]
      rw [(hY b).2.2.2.2.2.2.2 31#5 (by simp)]; exact (hW b).one
  · refine kpure_q809l hR _ 0x100ab18#64 0x100ab1c#64 0x9b18 _ (by decide +kernel) Yc (raN'.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0xffffffffffffe8a8#64 _ .CS false (by
        show (cmpf ((Y b).r 2#5) ((0x0c0#12).zeroExtend 64)).c = false; rw [psc]; simp [h192]) rfl) ?_
    refine kmi_q809l hR zero6 zero6_ok_q809l 0x9b1c 0x100ab1c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
      (by decide) Yc (raN'.seg_q809l _ 6 (by decide) (by decide)) ?_
    simp only [foldl_mi_q809l, zero6_s_q809l, List.foldl_nil]
    refine kpure_q809l hR _ 0x100ab34#64 0x1009018#64 0x9b34 (.b 0xffffffffffffe4e4#64) (by decide +kernel) Yc
      (raN'.at_q809l _) (fun b => (exb_q809l _ _ _ _).trans rfl) ?_
    refine loop_q809l X' key nonce P ctr (i + 8) _ (fun b => ⟨?_, ?_, fun q hq => ?_⟩)
    · refine Sh.congr' (SH b) rfl (spF b) (fun j h1 h2 => ?_) ?_ ?_ ?_ ?_
      · show vrun (MI.vops zero6) (vrun [.sub 27 27 0, .sub 28 28 0, .sub 29 29 0] (Y b).v) j =
          (zx8 (E b)).vregs.read j
        rw [show MI.vops zero6 = [.eor 25 25 25, .eor 26 26 26, .eor 27 27 27, .eor 28 28 28, .eor 29 29 29,
          .eor 30 30 30] by decide +kernel]
        have : j ≠ 25#5 ∧ j ≠ 26#5 ∧ j ≠ 27#5 ∧ j ≠ 28#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by
          refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
            (subst e; simp at h2)
        simp only [vrun, List.foldl, VOp.f, vupd, show (25 : BitVec 5) = 25#5 from rfl,
          show (26 : BitVec 5) = 26#5 from rfl, show (30 : BitVec 5) = 30#5 from rfl,
          show (27 : BitVec 5) = 27#5 from rfl,
          show (28 : BitVec 5) = 28#5 from rfl, show (29 : BitVec 5) = 29#5 from rfl, this.1, this.2.1,
          this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2, if_false]
        exact (hY b).2.2.2.2.2.2.1 j h1 h2
      · show (Y b).r 0#5 = _; rw [Yr b _ (by decide), (hW b).x0]; exact (shv_r_q809l out inp _ (i + 8) (Y b).m).1.symm
      · show (Y b).r 1#5 = _; rw [Yr b _ (by decide), (hW b).x1]; exact (shv_r_q809l out inp _ (i + 8) (Y b).m).2.1.symm
      · show (Y b).r 29#5 = _; rw [Yr b _ (by decide), (hW b).x29]; exact ((shv_r_q809l out inp _ (i + 8) (Y b).m).2.2.1.trans (rv_r_q809l (zx8 (E b)) F).1).symm
      · show (Y b).r 31#5 = _; rw [Yr b _ (by decide), (hW b).r31]
        exact ((shv_r_q809l out inp _ (i + 8) (Y b).m).2.2.2.trans (rv_r_q809l (zx8 (E b)) F).2.1).symm
    · exact (hY b).2.2.1
    · exact stq b q hq

end

end Q794N
end

theorem solution : type_of% @Q794N.exit512_q809l_oai := @Q794N.exit512_q809l_oai
