-- Prove2me | Theorems.hex_18.hex_56.Thm_GlobalTheory_GrassTopDim_pointPoly_isWeightedHomogeneous
-- name    : GlobalTheory.GrassTopDim.pointPoly_isWeightedHomogeneous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:23:52.410629+00:00
-- url     : https://prove2.me/theorems/18567158-328a-51f2-b623-527460494826
-- title:
--   Grass Top Dim: point Poly is Weighted Homogeneous
-- statement:
--   The Grass Top Dim construction uses the point Poly is Weighted Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductTopDegreeEqSmulPointClass.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductTopDegreeEqSmulPointClass.lean#L37-L51

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_d6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormEqMulPointClassValueStatement
import Definitions.hex_1f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductTopDegreeEqSmulPointClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
open GlobalTheory GlobalTheory.GrassTopDim
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem GlobalTheory.GrassTopDim.pointPoly_isWeightedHomogeneous (H : Host E) (Dw : Datum H) :
    IsWeightedHomogeneous Prod.snd (pointPoly H Dw) (Fintype.card (GlobalTheory.AllWt.Psi H) * (Dw.p * Dw.q)) := by sorry
