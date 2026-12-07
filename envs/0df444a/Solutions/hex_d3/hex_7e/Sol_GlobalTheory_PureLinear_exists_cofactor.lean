-- Prove2me | solution 1 for GlobalTheory.PureLinear.exists_cofactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:22:18.732753+00:00
-- url     : https://prove2.me/submissions/7f99fc4b-e573-4180-a2b4-de05722038a0

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlacePropertiesStatement
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtHeisenbergMatrixCoeffRealLineSkewStatement
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaLocalFactorsStableHeisenbergAwayStatement
import Definitions.hex_3e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorPureTensorPlaceByPlaceStatement
import Definitions.hex_00.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorLinearInFactorAndHeisenbergDerivReal
import Theorems.hex_1d.hex_f1.Thm_GlobalTheory_PureLinear_finite_of_eq_off
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
open GlobalTheory GlobalTheory.PureLinear
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PureLinear
theorem _root_.solution {ι : Type} {a : ι → ℂ} (q : ι) (ha : (Function.mulSupport a).Finite) :
    ∃ C : ℂ, ∀ b : ι → ℂ, (∀ p, p ≠ q → b p = a p) → ∏ᶠ p, b p = b q * C := by
  refine ⟨∏ᶠ (p) (_ : p ≠ q), a p, fun b hb => ?_⟩
  rw [← mul_finprod_cond_ne q (finite_of_eq_off q ha hb)]
  congr 1
  exact finprod_congr fun p => finprod_congr fun hp => hb p hp
end GlobalTheory.PureLinear
