-- Prove2me | Theorems.hex_0b.hex_ac.Thm_GlobalTheory_PsCo_PcEF_OmegaDeterminant_ev_X_inl
-- name    : GlobalTheory.PsCo.PcEF.OmegaDeterminant.ev_X_inl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:35.30601+00:00
-- url     : https://prove2.me/theorems/0bacb99d-d10c-50b1-b211-7af52336d15d
-- title:
--   Omega Determinant: ev X inl
-- statement:
--   The Omega Determinant construction uses the ev X inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean#L17-L18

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

theorem GlobalTheory.PsCo.PcEF.OmegaDeterminant.ev_X_inl (k : Mat n) (p : Fin n × Fin n) : ev k (MvPolynomial.X (Sum.inl p)) = k p.1 p.2 := by sorry
