-- Prove2me | Theorems.hex_1f.hex_d1.Thm_GlobalTheory_PSpaceDeg_ringKrullDim_eq_one
-- name    : GlobalTheory.PSpaceDeg.ringKrullDim_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:54:17.56742+00:00
-- url     : https://prove2.me/theorems/1fd115ec-ed65-5595-bed1-1273ffe9b602
-- title:
--   PSpace Deg: ring Krull Dim eq one
-- statement:
--   The PSpace Deg construction uses the ring Krull Dim eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveSpaceOrderArithVarietyFubiniStudyDegre.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveSpaceOrderArithVarietyFubiniStudyDegre.lean#L23-L27

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_1a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjSpaceStandardChartFubiniStudy
import Definitions.hex_2a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFubiniStudyDensityEqOne
import Definitions.hex_39.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyHessianDeterminantRealPart
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormula
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_7b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSpaceOrderArithVarietyFubiniStudyDegre
import Theorems.hex_5e.hex_44.Thm_GlobalTheory_NormIntegers_ringKrullDim_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PSpaceDeg

theorem GlobalTheory.PSpaceDeg.ringKrullDim_eq_one (k : Type) [CommRing k] [IsDomain k] [CharZero k] [Module.Finite ℤ k] :
    ringKrullDim k = 1 := by sorry
