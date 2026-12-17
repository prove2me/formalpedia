-- Prove2me | Theorems.hex_38.hex_32.Thm_GlobalTheory_MixDens_ThetaFrame_chg_neg_mul
-- name    : GlobalTheory.MixDens.ThetaFrame.chg_neg_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:45:17.075501+00:00
-- url     : https://prove2.me/theorems/383283ca-9069-519b-b624-380f75bd072e
-- title:
--   Theta Frame: chg neg mul
-- statement:
--   The Theta Frame construction uses the chg neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDiagonalEntryConjugate.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDiagonalEntryConjugate.lean#L46-L51

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernOneEqNegDdcLogDet
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_29.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LminorMapConj
import Definitions.hex_d8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalEntryConjugate
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.MixDens GlobalTheory.MixDens.ThetaFrame
open ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf

theorem GlobalTheory.MixDens.ThetaFrame.chg_neg_mul {m : ℕ} (G F B : Matrix (Fin m) (Fin m) ℂ) (h : chg B G = 1) :
    chg B (-(Fᵀ * G)) = -(B⁻¹ * F * B)ᵀ := by sorry
