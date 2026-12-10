-- Prove2me | Theorems.hex_01.hex_ab.Thm_GlobalTheory_SecJet_Orders_topCoeff_eq
-- name    : GlobalTheory.SecJet.Orders.topCoeff_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:23:48.229432+00:00
-- url     : https://prove2.me/theorems/01ab5312-a5c7-5b6c-afb3-cf33cda6178c
-- title:
--   Orders: top Coeff eq
-- statement:
--   The Orders construction uses the top Coeff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombination.lean#L105-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombination.lean#L105-L137

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_32.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombination
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SecJet GlobalTheory.SecJet.Orders
open MvPolynomial
variable {R : Type} [CommRing R]

theorem GlobalTheory.SecJet.Orders.topCoeff_eq {k : ℕ} (u z : EpsAlg R k) (d : R) (hz : (lineMap 0 z).fst = 0)
    (hd : ∀ a, (lineMap (Pi.single a 1) z).snd = d) :
    topCoeff R k (u * z ^ k) = (lineMap 0 u).fst * d ^ k * k.factorial := by sorry
