-- Prove2me | Theorems.hex_3a.hex_da.Thm_GlobalTheory_ChainPts_PtDesc_mem_intO_of_isIntegral
-- name    : GlobalTheory.ChainPts.PtDesc.mem_intO_of_isIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:21:33.260292+00:00
-- url     : https://prove2.me/theorems/3adaf903-0d40-572a-9853-d744a729bd4d
-- title:
--   Pt Desc: mem int O of is Integral
-- statement:
--   The Pt Desc construction uses the mem int O of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelLettersPullback.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelLettersPullback.lean#L31-L36

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_6b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevel
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPullback
import Theorems.hex_25.hex_5e.Thm_GlobalTheory_IntegralOfPointValues_mem_intO_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.PtDesc
open GlobalTheory.VB (IsFrame IsVB)
open GlobalTheory.ChainPts.PullHT

theorem GlobalTheory.ChainPts.PtDesc.mem_intO_of_isIntegral (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (x : C)
    (hx : IsIntegral (intO C) x) : x ∈ intO C := by sorry
