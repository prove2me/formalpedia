-- Prove2me | Theorems.hex_18.hex_97.Thm_GlobalTheory_LogPole_CellNear_isUnit_of_isUnit_prod_univ
-- name    : GlobalTheory.LogPole.CellNear.isUnit_of_isUnit_prod_univ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:20:21.510803+00:00
-- url     : https://prove2.me/theorems/1897087d-4909-5eb2-9446-84c9b5b8d184
-- title:
--   Cell Near: is Unit of is Unit prod univ
-- statement:
--   The Cell Near construction uses the is Unit of is Unit prod univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBigCellChartFrameEigenbasis.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBigCellChartFrameEigenbasis.lean#L74-L76

import Mathlib
import Definitions.hex_4f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCellOfIsFrameMat
import Definitions.hex_78.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationPreservedByBaseChange
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermutationLeadingMinors
import Definitions.hex_19.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCellOfLeadingMinors
import Definitions.hex_43.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorIsCombinationEigenbasisFlagSpacePointStatement
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetFrameEigenbasisBlockAtPointStatement
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBigCellChartFrameEigenbasis
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
open GlobalTheory GlobalTheory.LogPole GlobalTheory.LogPole.CellNear

theorem GlobalTheory.LogPole.CellNear.isUnit_of_isUnit_prod_univ {R ι : Type} [CommRing R] [Fintype ι] (f : ι → R) (h : IsUnit (∏ i, f i))
    (i : ι) : IsUnit (f i) := by sorry
