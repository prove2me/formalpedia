-- Prove2me | Theorems.hex_16.hex_09.Thm_QEC_Coding_TannerLiftedProduct_lpsChi4E2DilateModularForm_apply
-- name    : QEC.Coding.TannerLiftedProduct.lpsChi4E2DilateModularForm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T22:27:35.012956+00:00
-- url     : https://prove2.me/theorems/16097a53-ebe5-4fcf-ae48-d755d0651371
-- title:
--   Tanner Lifted Product: lps Chi4 E2 Dilate Modular Form apply
-- statement:
--   The Tanner Lifted Product construction uses the lps Chi4 E2 Dilate Modular Form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSModularDilation.lean#L208-L209
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSModularDilation.lean#L208-L209

import Definitions.hex_1c.hex_1b.Def_QEC_Coding_ExpanderCodes_LPSIteratedEisenstein
import Definitions.hex_ca.hex_4b.Def_QEC_Coding_ExpanderCodes_LPSEisensteinDifference
import Definitions.hex_dc.hex_31.Def_QEC_Coding_ExpanderCodes_LPSModularDilation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped UpperHalfPlane ModularForm MatrixGroups Manifold

theorem QEC.Coding.TannerLiftedProduct.lpsChi4E2DilateModularForm_apply (m : ℕ) (hm : 0 < m) (z : ℍ) :
    lpsChi4E2DilateModularForm m hm z=lpsChi4E2Dilate m hm z := by sorry
