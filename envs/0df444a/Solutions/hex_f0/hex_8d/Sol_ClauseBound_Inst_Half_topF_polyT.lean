-- Prove2me | solution 1 for ClauseBound.Inst.Half.topF_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:04:36.37119+00:00
-- url     : https://prove2.me/submissions/25ce0e67-3d68-463e-91e3-8b66536ecc29

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_99.hex_6f.Def_ClauseBound_Inst_HalfTab
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_5d.hex_6e.Def_ClauseBound_Inst_CertHalfTab
import Theorems.hex_b9.hex_51.Thm_ClauseBound_Inst_Half_erase_polyT
import Theorems.hex_02.hex_0d.Thm_ClauseBound_Inst_Half_count_unary
import Theorems.hex_a5.hex_27.Thm_ClauseBound_Inst_Half_betF_polyT
import Theorems.hex_62.hex_04.Thm_ClauseBound_Inst_Half_lookT_polyT
import Theorems.hex_ad.hex_45.Thm_ClauseBound_Inst_Half_nopE_polyT
import Theorems.hex_3a.hex_99.Thm_ClauseBound_Inst_Half_oneT_polyT
import Theorems.hex_95.hex_b4.Thm_ClauseBound_Inst_Half_tabOp_polyT
import Theorems.hex_af.hex_b9.Thm_ClauseBound_Inst_Half_kfInit_polyT
import Theorems.hex_48.hex_f7.Thm_ClauseBound_Inst_Half_kfStep_polyT
import Theorems.hex_fa.hex_05.Thm_ClauseBound_Inst_Half_tabKF_polyT
import Theorems.hex_c3.hex_b1.Thm_ClauseBound_Inst_Half_zzF_polyT
import Theorems.hex_09.hex_3e.Thm_ClauseBound_Inst_Half_chooseZ_nat_polyT
import Theorems.hex_14.hex_ec.Thm_ClauseBound_Inst_Rec_ccF_polyT
import Theorems.hex_f8.hex_60.Thm_ClauseBound_Inst_Rec_chooseZ_polyT
import Theorems.hex_1b.hex_35.Thm_ClauseBound_Inst_Rec_factN_polyT
import Theorems.hex_4b.hex_ea.Thm_ClauseBound_Inst_Rec_fallZ_polyT
import Theorems.hex_f9.hex_5e.Thm_ClauseBound_Inst_Rec_linF_polyT
import Theorems.hex_4b.hex_1d.Thm_ClauseBound_Inst_Rec_muF_polyT
import Theorems.hex_6f.hex_c0.Thm_ClauseBound_Inst_Rec_muF_unary
import Theorems.hex_6f.hex_97.Thm_ClauseBound_Inst_Rec_nbF_polyT
import Theorems.hex_df.hex_90.Thm_ClauseBound_Inst_Rec_nbF_unary
import Theorems.hex_10.hex_60.Thm_ClauseBound_Inst_Rec_nblk_polyT
import Theorems.hex_ea.hex_1b.Thm_ClauseBound_Inst_Rec_nblk_unary
import Theorems.hex_0c.hex_58.Thm_ClauseBound_Inst_Rec_phiF_polyT
import Theorems.hex_12.hex_a2.Thm_ClauseBound_Inst_Rec_powZ_polyT
import Theorems.hex_08.hex_e0.Thm_ClauseBound_Inst_Rec_qqF_polyT
import Theorems.hex_f6.hex_81.Thm_ClauseBound_Inst_Rec_sgnZ_polyT
import Theorems.hex_0b.hex_45.Thm_ClauseBound_Inst_Rec_sumR_polyT
import Theorems.hex_e1.hex_c4.Thm_ClauseBound_Inst_Rec_unary_min_right
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_59.hex_74.Thm_Groundwork_PolyT_any
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_87.hex_51.Thm_Groundwork_PolyT_contains
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
import Theorems.hex_89.hex_c0.Thm_Groundwork_PolyT_countP
import Theorems.hex_b7.hex_1b.Thm_Groundwork_PolyT_decide_mem
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_be.hex_1b.Thm_Groundwork_PolyT_div
import Theorems.hex_19.hex_d9.Thm_Groundwork_PolyT_div_pow
import Theorems.hex_fd.hex_6b.Thm_Groundwork_PolyT_dropWhile
import Theorems.hex_c6.hex_24.Thm_Groundwork_PolyT_elem
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_c4.hex_a6.Thm_Groundwork_PolyT_filterMap
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_df.hex_ff.Thm_Groundwork_PolyT_idxOf
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_36.hex_ba.Thm_Groundwork_PolyT_mod
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_81.hex_72.Thm_Groundwork_PolyT_optionElim
import Theorems.hex_4d.hex_f9.Thm_Groundwork_PolyT_pow_const
import Theorems.hex_85.hex_f5.Thm_Groundwork_PolyT_prodMk
import Theorems.hex_60.hex_b3.Thm_Groundwork_PolyT_product
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_0a.hex_8c.Thm_Groundwork_PolyT_sprod
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
import Theorems.hex_36.hex_72.Thm_Groundwork_PolyT_sumElim
import Theorems.hex_19.hex_1d.Thm_Groundwork_PolyT_takeWhile
import Theorems.hex_21.hex_44.Thm_Groundwork_PolyT_testBit
import Theorems.hex_b6.hex_87.Thm_Groundwork_Prog_NetE_Pc_polyT
import Theorems.hex_b3.hex_93.Thm_Groundwork_Prog_NetE_betaC_polyT
import Theorems.hex_da.hex_cd.Thm_Groundwork_Prog_NetE_capWord_polyT
import Theorems.hex_1e.hex_93.Thm_Groundwork_Prog_NetE_cap_polyT
import Theorems.hex_1f.hex_c2.Thm_Groundwork_Prog_NetE_col_polyT
import Theorems.hex_79.hex_49.Thm_Groundwork_Prog_NetE_lAt_polyT
import Theorems.hex_10.hex_d3.Thm_Groundwork_Prog_NetE_labOf_polyT
import Theorems.hex_3b.hex_7c.Thm_Groundwork_Prog_NetE_lbLen_polyT
import Theorems.hex_dc.hex_3c.Thm_Groundwork_Prog_NetE_lbLens_polyT
import Theorems.hex_77.hex_13.Thm_Groundwork_Prog_NetE_members_polyT
import Theorems.hex_33.hex_8d.Thm_Groundwork_Prog_NetE_n_polyT
import Theorems.hex_56.hex_ce.Thm_Groundwork_Prog_NetE_prs_polyT
import Theorems.hex_fd.hex_14.Thm_Groundwork_Prog_NetE_stLens_polyT
import Theorems.hex_80.hex_ea.Thm_Groundwork_Prog_NetE_zA_polyT
import Theorems.hex_2a.hex_40.Thm_Groundwork_Prog_NetE_zAt_polyT
import Theorems.hex_76.hex_45.Thm_Groundwork_Prog_NetE_zOf_polyT
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
import Theorems.hex_a4.hex_74.Thm_P2M_Groundwork_PolyT_chunks__bc5b8682856d
import Theorems.hex_c4.hex_6c.Thm_P2M_Groundwork_PolyT_cond__4c673073da15
import Theorems.hex_f7.hex_fc.Thm_P2M_Groundwork_PolyT_cons__3a60f43a3b86
import Theorems.hex_a0.hex_24.Thm_P2M_Groundwork_PolyT_find__e812ffd764ea
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_88.hex_8b.Thm_P2M_Groundwork_PolyT_inl__78f4b62d65a1
import Theorems.hex_79.hex_df.Thm_P2M_Groundwork_PolyT_inr__53ca1f30b2d3
import Theorems.hex_d2.hex_e5.Thm_P2M_Groundwork_PolyT_ite__226169acf219
import Theorems.hex_3f.hex_d1.Thm_P2M_Groundwork_PolyT_log2__935ea318e2e8
import Theorems.hex_7a.hex_a9.Thm_P2M_Groundwork_PolyT_ofWord__0eb069943014
import Theorems.hex_6f.hex_03.Thm_P2M_Groundwork_PolyT_size__c8c8eb1b342f
import Theorems.hex_cc.hex_6e.Thm_P2M_Groundwork_PolyT_some__e6a32bd6af45
import Theorems.hex_19.hex_98.Thm_PaddedDescent_F_cap_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.ccF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.chooseZ_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.factN_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.fallZ_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.linF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.muF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.muF_unary
attribute [local fun_prop] ClauseBound.Inst.Rec.nbF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.nbF_unary
attribute [local fun_prop] ClauseBound.Inst.Rec.nblk_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.nblk_unary
attribute [local fun_prop] ClauseBound.Inst.Rec.phiF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.powZ_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.qqF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.sgnZ_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.unary_min_right
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.any
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.contains
attribute [local fun_prop] Groundwork.PolyT.count
attribute [local fun_prop] Groundwork.PolyT.countP
attribute [local fun_prop] Groundwork.PolyT.decide_mem
attribute [local fun_prop] Groundwork.PolyT.dedup
attribute [local fun_prop] Groundwork.PolyT.div
attribute [local fun_prop] Groundwork.PolyT.div_pow
attribute [local fun_prop] Groundwork.PolyT.dropWhile
attribute [local fun_prop] Groundwork.PolyT.elem
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.filterMap
attribute [local fun_prop] Groundwork.PolyT.flatMap
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.idxOf
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.mod
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] Groundwork.PolyT.optionElim
attribute [local fun_prop] Groundwork.PolyT.pow_const
attribute [local fun_prop] Groundwork.PolyT.prodMk
attribute [local fun_prop] Groundwork.PolyT.product
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] Groundwork.PolyT.sprod
attribute [local fun_prop] Groundwork.PolyT.sum
attribute [local fun_prop] Groundwork.PolyT.sumElim
attribute [local fun_prop] Groundwork.PolyT.takeWhile
attribute [local fun_prop] Groundwork.PolyT.testBit
attribute [local fun_prop] Groundwork.Prog.NetE.Pc_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.betaC_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.capWord_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.cap_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.col_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.labOf_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lbLen_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lbLens_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.members_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.n_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.prs_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.stLens_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zA_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zOf_polyT
attribute [local fun_prop] P2M_Groundwork_PolyT_chunks__bc5b8682856d
attribute [local fun_prop] P2M_Groundwork_PolyT_cond__4c673073da15
attribute [local fun_prop] P2M_Groundwork_PolyT_cons__3a60f43a3b86
attribute [local fun_prop] P2M_Groundwork_PolyT_find__e812ffd764ea
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] P2M_Groundwork_PolyT_inl__78f4b62d65a1
attribute [local fun_prop] P2M_Groundwork_PolyT_inr__53ca1f30b2d3
attribute [local fun_prop] P2M_Groundwork_PolyT_ite__226169acf219
attribute [local fun_prop] P2M_Groundwork_PolyT_log2__935ea318e2e8
attribute [local fun_prop] P2M_Groundwork_PolyT_ofWord__0eb069943014
attribute [local fun_prop] P2M_Groundwork_PolyT_size__c8c8eb1b342f
attribute [local fun_prop] P2M_Groundwork_PolyT_some__e6a32bd6af45
attribute [local fun_prop] PaddedDescent.F.cap_polyT


attribute [local fun_prop] ClauseBound.Inst.Half.erase_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.count_unary
attribute [local fun_prop] ClauseBound.Inst.Half.betF_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.lookT_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.nopE_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.oneT_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.tabOp_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.kfInit_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.kfStep_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.tabKF_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.zzF_polyT

set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Groundwork PaddedDescent.F ClauseBound.Inst.Rec
variable {α : Type} [Enc α]
namespace ClauseBound.Inst.Half
theorem _root_.solution {pad : α → U} {W h i : α → ℕ} {flat : α → List (List ℕ)} {μ π σ : α → List ℕ} {r : α → ℤ} (hp : PolyT pad) (hW : Unary W)
    (hf : PolyT flat) (hh : Unary h) (hμ : PolyT μ) (hi : PolyT i) (hr : PolyT r) (hπ : PolyT π) (hσ : PolyT σ) :
    PolyT fun x => topF (pad x) (W x) (flat x) (h x) (μ x) (i x) (r x) (π x) (σ x) := by
  have := hh.poly
  have hc : PolyT fun p : α × ℕ => chooseZ (((min p.2 (h p.1 + 1) : ℕ) : ℤ) + (h p.1 : ℤ)) (i p.1) := by
    have h1 := chooseZ_nat_polyT (α := α × ℕ) (a := fun p => min p.2 (h p.1 + 1) + h p.1) (i := fun p => i p.1) (by fun_prop) (by fun_prop)
    exact h1.congr fun p => by push_cast; rfl
  have hs : PolyT fun x => sumR (h x + 1) fun w =>
      chooseZ ((w : ℤ) + h x) (i x) * lookT (flat x) ((tabKF (pad x) (W x) (flat x) (h x) (μ x)).getD w []) (π x) (σ x) :=
    sumR_polyT (w := fun x => h x + 1) (f := fun x w =>
      chooseZ ((w : ℤ) + h x) (i x) * lookT (flat x) ((tabKF (pad x) (W x) (flat x) (h x) (μ x)).getD w []) (π x) (σ x)) (by fun_prop)
      (PolyT.mulZ hc (by fun_prop))
  unfold topF; fun_prop
end ClauseBound.Inst.Half
