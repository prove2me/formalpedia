-- Prove2me | solution 1 for Enumerate.stSameTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:43:51.541465+00:00
-- url     : https://prove2.me/submissions/8d074779-6205-43c2-a2a6-6400dafce294

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_f6.Def_Enumerate_Defs
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_64.hex_d6.Def_SparsificationLemma_Len
import Definitions.hex_42.hex_20.Def_SparsificationLemma_Geo_Thr
import Definitions.hex_b4.hex_82.Def_SparsificationLemma_Geo_Tau
import Definitions.hex_aa.hex_21.Def_SparsificationLemma_Geo_Eps
import Definitions.hex_1b.hex_0d.Def_UniformInK_Spars_Thresholds
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_d6.hex_1e.Thm_SparsificationLemma_stUnchanged
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Enumerate
open Finset Groundwork Groundwork.Prog Groundwork.Stepped Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate UniformInK PaddedDescent SparsificationLemma SparsificationLemma.Geo
namespace Enumerate
theorem _root_.solution : StSameTree := fun τ n φ => (stUnchanged (thetaU τ) 3 (depth τ n) (rootP φ) (taut (List.replicate n ()).length)).symm
end Enumerate
