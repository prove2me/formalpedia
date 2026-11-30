-- Prove2me | Theorems.hex_1b.hex_19.Thm_LiCriterion_xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity
-- name    : LiCriterion.xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:53.281536+00:00
-- url     : https://prove2.me/theorems/1b19b9f9-50ee-4307-9ba5-78e0091eda73
-- title:
--   Li Criterion: xi Multiplicity E1 Prod eq xi E1 Prod With Multiplicity
-- statement:
--   The Li Criterion construction uses the xi Multiplicity E1 Prod eq xi E1 Prod With Multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/HadamardBridge.lean#L61-L63
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/HadamardBridge.lean#L61-L63

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_3b.hex_92.Def_Hadamard_General
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
set_option autoImplicit false
open Complex
open LiCriterion

theorem LiCriterion.xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity (s : ℂ) :
    xiMultiplicityE1Prod s = xiE1ProdWithMultiplicity s := by sorry

attribute [defeq] LiCriterion.xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity
