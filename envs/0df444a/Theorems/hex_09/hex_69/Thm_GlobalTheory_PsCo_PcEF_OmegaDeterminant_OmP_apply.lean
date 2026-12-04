-- Prove2me | Theorems.hex_09.hex_69.Thm_GlobalTheory_PsCo_PcEF_OmegaDeterminant_OmP_apply
-- name    : GlobalTheory.PsCo.PcEF.OmegaDeterminant.OmP_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:31.8975+00:00
-- url     : https://prove2.me/theorems/0969b267-e83a-5032-8117-68b8cf5003b1
-- title:
--   Omega Determinant: Om P apply
-- statement:
--   The Omega Determinant construction uses the Om P apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L23-L32

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_93.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModeMatrixDetEqAdjointDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev OmP Mode dM dZ barM sg)
open ReciprocityTheory.ChartRestriction.DS.TRGap (physDet IsPhys)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.OmegaDeterminant
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.OmegaDeterminant.OmP_apply (ε : Fin n → Bool) (x y : Mode ε) :
    OmP ε x y = (if x.1.2 = y.1.2 then MvPolynomial.X (Sum.inr (y.1.1, x.1.1)) else 0) -
      (if x.1.1 = y.1.1 then MvPolynomial.X (Sum.inr (x.1.2, y.1.2)) else 0) := by sorry
