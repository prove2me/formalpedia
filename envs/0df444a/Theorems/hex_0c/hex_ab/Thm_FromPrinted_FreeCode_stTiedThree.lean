-- Prove2me | Theorems.hex_0c.hex_ab.Thm_FromPrinted_FreeCode_stTiedThree
-- name    : FromPrinted.FreeCode.stTiedThree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:19:11.426426+00:00
-- url     : https://prove2.me/theorems/0cabec42-37ba-4d45-a525-c6212192f237
-- title:
--   Free Code: st Tied Three
-- statement:
--   **«Theorem 2 gives s_3 = 0»**, for the code that does not depend on k, tied to the machine of
--   Theorem 2 in its decision form behind the reader: for every δ > 0 there are a polynomial-time reader
--   of the code, ℓ and τ such that `core3 ℓ τ` behind the reader itself has polynomial-time steps and
--   decides 3-SAT with the exponent δ, a Turing machine with finite alphabets simulates it with
--   polynomial overhead, and that Turing machine decides 3-SAT within ⌊c·2^{δn}⌋ steps. This is the
--   statement `FromPrinted.FreeCode.StTiedThree`. In the proof the named machine has the exponent δ/2.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/FreeCode.lean#L53-L56
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/FromPrinted/FreeCode.lean#L53-L56

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_67.Def_FromPrinted_SatDefs
import Definitions.hex_8e.hex_7e.Def_FromPrinted_Core
import Definitions.hex_26.hex_0e.Def_FreeCode_Reader
import Definitions.hex_74.hex_a1.Def_FreeCode_ReaderCert
import Definitions.hex_e0.hex_59.Def_FreeCode_Random
import Definitions.hex_e2.hex_30.Def_FreeCode_Tied
import Definitions.hex_91.hex_3d.Def_FreeCode_Main
import Definitions.hex_8c.hex_0c.Def_SplitSat_Walk
import Definitions.hex_ac.hex_83.Def_SplitSat_Cert
import Definitions.hex_ab.hex_97.Def_SplitSat_Main
import Definitions.hex_a7.hex_41.Def_SparsifyWidthK_Poly_Sparsify
import Mathlib.Tactic
import Definitions.hex_82.hex_3b.Def_FromPrinted_FreeCode
import Theorems.hex_52.hex_51.Thm_FreeCode_stTiedThree
import Theorems.hex_cb.hex_04.Thm_SplitSat_endFrom
import Theorems.hex_fd.hex_0c.Thm_SplitSat_eth_and_seth_false
import Theorems.hex_be.hex_28.Thm_SplitSat_stSATsplit
import Theorems.hex_b3.hex_8a.Thm_SplitSat_stTiedTM
import Theorems.hex_10.hex_ef.Thm_SplitSat_stTiedThreeTM

set_option autoImplicit false
section
section
open Groundwork Groundwork.Prog WidthK.Prog UniformInK Paper FreeCode SatFree
open SplitSat hiding core3 StCore3Eq StCore3 SATsplit StSATsplit StTiedTM StTiedThreeTM ThreeSatStatement stSATsplit stTiedTM stTiedThreeTM endFrom eth_and_seth_false
open FromPrinted.SplitSat
open scoped NNReal ENNReal
open FromPrinted FromPrinted.FreeCode

theorem FromPrinted.FreeCode.stTiedThree : StTiedThree := by sorry
