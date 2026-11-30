-- Prove2me | solution 1 for SparsifyThenCount.planD_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:49:25.615273+00:00
-- url     : https://prove2.me/submissions/a201fb8e-24fd-4588-9d33-c0b9906773c6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6e.hex_31.Def_SparsifyThenCount_Defs
import Definitions.hex_bb.hex_a8.Def_VariableBound_Cert_Top
import Definitions.hex_4b.hex_5b.Def_UniformInK_Cert_Top
import Definitions.hex_9a.hex_03.Def_ClauseBound_ParityChecks_CertTopOL
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_ed.hex_34.Def_SparsifyThenCount_CertTop
import Theorems.hex_b2.hex_72.Thm_ClauseBound_Alg_Decode_stCertDecM
import Theorems.hex_45.hex_29.Thm_ClauseBound_ParityChecks_CertLib_QU_comp
import Theorems.hex_0a.hex_dc.Thm_ClauseBound_TopN_Cert_root17_polyT
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_dc.hex_f5.Thm_Groundwork_Unary_of_length
import Theorems.hex_4b.hex_09.Thm_PaddedDescent_F_CertNet_nU
import Theorems.hex_0c.hex_ab.Thm_VariableBound_CertTop_planAtD_polyT
attribute [local fun_prop] ClauseBound.TopN.Cert.root17_polyT
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] PaddedDescent.F.CertNet.nU



set_option autoImplicit false
section
section
open SparsifyThenCount
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop PaddedDescent.F.CertEval CountKSatRate CountKSatRate.Cert ClauseBound.Alg ClauseBound.Alg.CertTop
open ClauseBound.TopN ClauseBound.TopN.Cert ClauseBound.ParityChecks UniformInK UniformInK.CertTop VariableBound VariableBound.CertTop SparsificationLemma
namespace SparsifyThenCount
theorem _root_.solution {Idx : Type} [Enc Idx] (S : Solver Idx) (hP : S.Poly) {pick : U → U × Idx} {slU : U → U} (hpick : PolyT pick) (hsl : PolyT slU) :
    PolyT (planD S pick slU) := by
  have hd0 : PolyT fmlOf := Decode.stCertDecM.2
  have hk0 : Unary kU := Unary.of_length Decode.stCertDecM.1
  have hn0 : Unary nU := Unary.of_length hd0.fst
  have hlv0 : PolyT fun x : List Bool => pick (root17 (nU x)) := PolyT.comp hpick (root17_polyT hn0)
  exact planAtD_polyT S hP hk0 hn0 hlv0.snd (Unary.of_length (PolyT.comp hsl hlv0.fst))
end SparsifyThenCount
