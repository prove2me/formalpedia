-- Prove2me | solution 1 for ClauseBound.Alg.CertEnum.enumF_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:54:55.447224+00:00
-- url     : https://prove2.me/submissions/c34629bf-6034-4cac-abfd-7673e6ce1fe0

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cc.Def_ClauseBound_Alg_Interfaces
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_1a.hex_22.Def_ToTuring_Poly_Digits
import Definitions.hex_c2.hex_c4.Def_ToTuring_Poly_Words
import Definitions.hex_bb.hex_df.Def_ClauseBound_Alg_CertEnum
import Theorems.hex_53.hex_f1.Thm_ClauseBound_Alg_CertEnum_enumBits_unary
import Theorems.hex_8b.hex_a4.Thm_ClauseBound_Alg_CertEnum_chunkCut_polyT
import Theorems.hex_df.hex_b1.Thm_ClauseBound_Alg_CertEnum_enumCut_eq
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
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
import Theorems.hex_20.hex_b8.Thm_Groundwork_PolyT_pow_unary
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
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
import Theorems.hex_aa.hex_0a.Thm_Groundwork_block_polyT
import Theorems.hex_33.hex_d3.Thm_Groundwork_digit_polyT
import Theorems.hex_6d.hex_3a.Thm_Groundwork_query0_polyT
import Theorems.hex_c7.hex_60.Thm_Groundwork_tri_polyT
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
import Theorems.hex_2f.hex_6b.Thm_P2M_Groundwork_PolyT_toWord__1c2f60d1d666
import Theorems.hex_8e.hex_c1.Thm_PaddedDescent_F_CertNet_Pc2
import Theorems.hex_15.hex_44.Thm_PaddedDescent_F_CertNet_UcU
import Theorems.hex_c6.hex_49.Thm_PaddedDescent_F_CertNet_betaC2
import Theorems.hex_97.hex_7d.Thm_PaddedDescent_F_CertNet_betaCU
import Theorems.hex_a6.hex_80.Thm_PaddedDescent_F_CertNet_capP
import Theorems.hex_c2.hex_7d.Thm_PaddedDescent_F_CertNet_capU
import Theorems.hex_ca.hex_98.Thm_PaddedDescent_F_CertNet_col2
import Theorems.hex_96.hex_1f.Thm_PaddedDescent_F_CertNet_goodB2
import Theorems.hex_24.hex_69.Thm_PaddedDescent_F_CertNet_isOne2
import Theorems.hex_d2.hex_24.Thm_PaddedDescent_F_CertNet_isPsi2
import Theorems.hex_63.hex_3f.Thm_PaddedDescent_F_CertNet_isW2
import Theorems.hex_f7.hex_79.Thm_PaddedDescent_F_CertNet_keepsU
import Theorems.hex_9a.hex_e9.Thm_PaddedDescent_F_CertNet_lAt2
import Theorems.hex_1f.hex_18.Thm_PaddedDescent_F_CertNet_labOf2
import Theorems.hex_ee.hex_7c.Thm_PaddedDescent_F_CertNet_lbLen2
import Theorems.hex_e3.hex_2e.Thm_PaddedDescent_F_CertNet_lbLens2
import Theorems.hex_e7.hex_51.Thm_PaddedDescent_F_CertNet_look_polyT
import Theorems.hex_76.hex_1c.Thm_PaddedDescent_F_CertNet_members2
import Theorems.hex_9c.hex_7f.Thm_PaddedDescent_F_CertNet_nLab2
import Theorems.hex_c1.hex_ce.Thm_PaddedDescent_F_CertNet_nP
import Theorems.hex_fb.hex_47.Thm_PaddedDescent_F_CertNet_nStates2
import Theorems.hex_4b.hex_09.Thm_PaddedDescent_F_CertNet_nU
import Theorems.hex_4c.hex_13.Thm_PaddedDescent_F_CertNet_prs2
import Theorems.hex_36.hex_be.Thm_PaddedDescent_F_CertNet_qF2
import Theorems.hex_c7.hex_fa.Thm_PaddedDescent_F_CertNet_qP12
import Theorems.hex_87.hex_a0.Thm_PaddedDescent_F_CertNet_qP22
import Theorems.hex_be.hex_6e.Thm_PaddedDescent_F_CertNet_qW2
import Theorems.hex_8f.hex_f2.Thm_PaddedDescent_F_CertNet_rowSumU
import Theorems.hex_09.hex_e7.Thm_PaddedDescent_F_CertNet_stLenU
import Theorems.hex_3d.hex_97.Thm_PaddedDescent_F_CertNet_stLens2
import Theorems.hex_a8.hex_ab.Thm_PaddedDescent_F_CertNet_validB2
import Theorems.hex_2c.hex_8e.Thm_PaddedDescent_F_CertNet_zA2
import Theorems.hex_48.hex_51.Thm_PaddedDescent_F_CertNet_zAt2
import Theorems.hex_fc.hex_a0.Thm_PaddedDescent_F_CertNet_zOf2
import Theorems.hex_19.hex_98.Thm_PaddedDescent_F_cap_polyT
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
attribute [local fun_prop] Groundwork.block_polyT
attribute [local fun_prop] Groundwork.digit_polyT
attribute [local fun_prop] Groundwork.query0_polyT
attribute [local fun_prop] Groundwork.tri_polyT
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
attribute [local fun_prop] PaddedDescent.F.CertNet.Pc2
attribute [local fun_prop] PaddedDescent.F.CertNet.UcU
attribute [local fun_prop] PaddedDescent.F.CertNet.betaC2
attribute [local fun_prop] PaddedDescent.F.CertNet.betaCU
attribute [local fun_prop] PaddedDescent.F.CertNet.capP
attribute [local fun_prop] PaddedDescent.F.CertNet.capU
attribute [local fun_prop] PaddedDescent.F.CertNet.col2
attribute [local fun_prop] PaddedDescent.F.CertNet.goodB2
attribute [local fun_prop] PaddedDescent.F.CertNet.isOne2
attribute [local fun_prop] PaddedDescent.F.CertNet.isPsi2
attribute [local fun_prop] PaddedDescent.F.CertNet.isW2
attribute [local fun_prop] PaddedDescent.F.CertNet.lAt2
attribute [local fun_prop] PaddedDescent.F.CertNet.labOf2
attribute [local fun_prop] PaddedDescent.F.CertNet.lbLen2
attribute [local fun_prop] PaddedDescent.F.CertNet.lbLens2
attribute [local fun_prop] PaddedDescent.F.CertNet.look_polyT
attribute [local fun_prop] PaddedDescent.F.CertNet.members2
attribute [local fun_prop] PaddedDescent.F.CertNet.nLab2
attribute [local fun_prop] PaddedDescent.F.CertNet.nP
attribute [local fun_prop] PaddedDescent.F.CertNet.nStates2
attribute [local fun_prop] PaddedDescent.F.CertNet.nU
attribute [local fun_prop] PaddedDescent.F.CertNet.prs2
attribute [local fun_prop] PaddedDescent.F.CertNet.qF2
attribute [local fun_prop] PaddedDescent.F.CertNet.qP12
attribute [local fun_prop] PaddedDescent.F.CertNet.qP22
attribute [local fun_prop] PaddedDescent.F.CertNet.qW2
attribute [local fun_prop] PaddedDescent.F.CertNet.rowSumU
attribute [local fun_prop] PaddedDescent.F.CertNet.stLenU
attribute [local fun_prop] PaddedDescent.F.CertNet.stLens2
attribute [local fun_prop] PaddedDescent.F.CertNet.validB2
attribute [local fun_prop] PaddedDescent.F.CertNet.zA2
attribute [local fun_prop] PaddedDescent.F.CertNet.zAt2
attribute [local fun_prop] PaddedDescent.F.CertNet.zOf2
attribute [local fun_prop] PaddedDescent.F.cap_polyT



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Alg ClauseBound.Alg.CertEnum
open Groundwork Groundwork.Prog PaddedDescent.F PaddedDescent.F.CertNet
variable {α : Type} [Enc α] {C : Type} [Enc C] {F : FNet C}
namespace ClauseBound.Alg.CertEnum
theorem _root_.solution (hF : FKeeps F) {pad : α → U} {g : α → ℕ} {c : α → C} (hp : PolyT pad) (hg : Unary g) (hc : PolyT c) :
    PolyT fun t => enumF (pad t) (g t) F (c t) := by
  have h := keepsU hF
  have hW := hF.W
  have hf := hF.f
  have hgp := hg.poly
  have hB : Unary fun t => enumBits (g t) F (c t) := enumBits_unary hF hg hc
  have hn : Unary fun p : α × ℕ => F.n (c p.1) p.2 := nU h (c := fun p : α × ℕ => c p.1) (a := fun p => p.2) (by fun_prop) (by fun_prop)
  -- the state word of the node a
  have hz : PolyT fun q : α × ℕ × ℕ => toWord (F.n (c q.1) q.2.1) q.2.2 :=
    PolyT.toWord' (hn.comp (h := fun q : α × ℕ × ℕ => (q.1, q.2.1)) (by fun_prop)) (by fun_prop)
  -- the argument is ((((x, t), a), zi), b): input, number of the word of all labels, node, number
  -- of its state, second node
  have hch : PolyT fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      chunkCut (g q.1.1.1.1) F (c q.1.1.1.1) (min q.1.1.2 q.2 * g q.1.1.1.1 + max q.1.1.2 q.2)
        (toWord (enumBits (g q.1.1.1.1) F (c q.1.1.1.1)) q.1.1.1.2) :=
    chunkCut_polyT hF (by fun_prop) (by fun_prop) (by fun_prop)
      (PolyT.toWord' (hB.comp (h := fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) (by fun_prop)) (by fun_prop))
  have hz4 : PolyT fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => toWord (F.n (c q.1.1.1.1) q.1.1.2) q.1.2 :=
    PolyT.comp (g := fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => (q.1.1.1.1, q.1.1.2, q.1.2)) hz (by fun_prop)
  have h1 : PolyT fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      if q.2 = q.1.1.2 then (1 : ℤ)
      else F.f (c q.1.1.1.1, ((q.1.1.2, q.2), (toWord (F.n (c q.1.1.1.1) q.1.1.2) q.1.2,
        chunkCut (g q.1.1.1.1) F (c q.1.1.1.1) (min q.1.1.2 q.2 * g q.1.1.1.1 + max q.1.1.2 q.2)
          (toWord (enumBits (g q.1.1.1.1) F (c q.1.1.1.1)) q.1.1.1.2)))) := by
    fun_prop
  have h2 : PolyT fun q : ((α × ℕ) × ℕ) × ℕ =>
      F.W (c q.1.1.1, (q.1.2, toWord (F.n (c q.1.1.1) q.1.2) q.2)) * prodL (g q.1.1.1) fun b =>
        if b = q.1.2 then (1 : ℤ)
        else F.f (c q.1.1.1, ((q.1.2, b), (toWord (F.n (c q.1.1.1) q.1.2) q.2,
          chunkCut (g q.1.1.1) F (c q.1.1.1) (min q.1.2 b * g q.1.1.1 + max q.1.2 b)
            (toWord (enumBits (g q.1.1.1) F (c q.1.1.1)) q.1.1.2)))) := by
    refine PolyT.mulZ (PolyT.comp hW ?_) (prodL_polyT (by fun_prop) h1)
    have : PolyT fun q : ((α × ℕ) × ℕ) × ℕ => toWord (F.n (c q.1.1.1) q.1.2) q.2 :=
      PolyT.comp (g := fun q : ((α × ℕ) × ℕ) × ℕ => (q.1.1.1, q.1.2, q.2)) hz (by fun_prop)
    fun_prop
  have h3 : PolyT fun q : (α × ℕ) × ℕ => sumF (2 ^ F.n (c q.1.1) q.2) (pad q.1.1) fun zi =>
      F.W (c q.1.1, (q.2, toWord (F.n (c q.1.1) q.2) zi)) * prodL (g q.1.1) fun b =>
        if b = q.2 then (1 : ℤ)
        else F.f (c q.1.1, ((q.2, b), (toWord (F.n (c q.1.1) q.2) zi,
          chunkCut (g q.1.1) F (c q.1.1) (min q.2 b * g q.1.1 + max q.2 b) (toWord (enumBits (g q.1.1) F (c q.1.1)) q.1.2)))) :=
    sumF_polyT (PolyT.pow_unary (by fun_prop) (hn.comp (h := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))) (by fun_prop) h2
  have h4 : PolyT fun q : α × ℕ => prodL (g q.1) fun a => sumF (2 ^ F.n (c q.1) a) (pad q.1) fun zi =>
      F.W (c q.1, (a, toWord (F.n (c q.1) a) zi)) * prodL (g q.1) fun b =>
        if b = a then (1 : ℤ)
        else F.f (c q.1, ((a, b), (toWord (F.n (c q.1) a) zi,
          chunkCut (g q.1) F (c q.1) (min a b * g q.1 + max a b) (toWord (enumBits (g q.1) F (c q.1)) q.2)))) :=
    prodL_polyT (by fun_prop) h3
  have h5 : PolyT fun t => enumCut (pad t) (g t) F (c t) := sumF_polyT (PolyT.pow_unary (by fun_prop) hB) hp h4
  exact h5.congr fun t => enumCut_eq _ _ _ _
end ClauseBound.Alg.CertEnum
