-- Prove2me | Theorems.hex_0e.hex_e2.Thm_GlobalTheory_NormRatio_fockIp_self_re_pos
-- name    : GlobalTheory.NormRatio.fockIp_self_re_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:19.45057+00:00
-- url     : https://prove2.me/theorems/0ee2460a-a0d1-5179-8371-a8f3acb09c14
-- title:
--   Norm Ratio: fock Ip self re pos
-- statement:
--   The Norm Ratio construction uses the fock Ip self re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockIpSelfRePos.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockIpSelfRePos.lean#L12-L19

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_db.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenKLeFockStab
import Definitions.hex_18.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockIpSelfRePos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum GlobalTheory.NormRatio
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NormRatio

theorem GlobalTheory.NormRatio.fockIp_self_re_pos {ι : Type} {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    0 < (GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.fockIp p p).re := by sorry
