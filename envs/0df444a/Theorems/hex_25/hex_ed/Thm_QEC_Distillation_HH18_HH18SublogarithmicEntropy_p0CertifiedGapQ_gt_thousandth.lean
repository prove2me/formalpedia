-- Prove2me | Theorems.hex_25.hex_ed.Thm_QEC_Distillation_HH18_HH18SublogarithmicEntropy_p0CertifiedGapQ_gt_thousandth
-- name    : QEC.Distillation.HH18.HH18SublogarithmicEntropy.p0CertifiedGapQ_gt_thousandth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T16:02:27.329425+00:00
-- url     : https://prove2.me/theorems/25ed683e-0b1d-44e7-a140-91379ec5a6be
-- title:
--   HH18 Sublogarithmic Entropy: p0 Certified Gap Q gt thousandth
-- statement:
--   The HH18 Sublogarithmic Entropy construction uses the p0 Certified Gap Q gt thousandth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Sublogarithmic/Entropy.lean#L426-L427
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Sublogarithmic/Entropy.lean#L426-L427

import Definitions.hex_53.hex_96.Def_QEC_Distillation_LowOverheadProtocol_Sublogarithmic_BinomialTailAsymptotics
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_89.hex_68.Def_QEC_Distillation_LowOverheadProtocol_Sublogarithmic_Entropy
set_option autoImplicit false
open scoped BigOperators
open QEC QEC.Distillation QEC.Distillation.HH18 QEC.Distillation.HH18.HH18SublogarithmicEntropy
open Filter Topology
noncomputable section

theorem QEC.Distillation.HH18.HH18SublogarithmicEntropy.p0CertifiedGapQ_gt_thousandth : (1 / 1000 : ℚ) < p0CertifiedGapQ := by sorry
