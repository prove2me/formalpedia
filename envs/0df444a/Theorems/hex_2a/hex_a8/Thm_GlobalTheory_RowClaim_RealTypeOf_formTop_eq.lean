-- Prove2me | Theorems.hex_2a.hex_a8.Thm_GlobalTheory_RowClaim_RealTypeOf_formTop_eq
-- name    : GlobalTheory.RowClaim.RealTypeOf.formTop_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:10:58.047499+00:00
-- url     : https://prove2.me/theorems/2aa81040-c2c0-58fd-9144-2bb9648fe478
-- title:
--   Real Type Of: form Top eq
-- statement:
--   The Real Type Of construction uses the form Top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealModelSq.lean#L223-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealModelSq.lean#L223-L262

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDataStabilizer
import Definitions.hex_85.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZero
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealModelSq
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowClaim GlobalTheory.RowClaim.RealTypeOf
open GlobalTheory.CoefModel
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}

theorem GlobalTheory.RowClaim.RealTypeOf.formTop_eq (ch : Choice R) (hc : R.cX.Is)
    (j : VV ℂ (listedWt ch.G (.grid 0 D.R.m)) →ₗ[ℂ] R.cX.W) (hj : ∀ w, j (ch.S.co w) = w) (t : T) (y : (R.HX t).H)
    (g : GA D (ch.G.V (.grid 0 D.R.m))) :
    formTop ch t y g = R.prX (j (rhoK (listedWt ch.G (.grid 0 D.R.m)) (realGL ch.W.θ (ch.G.V (.grid 0 D.R.m)) g⁻¹)
      (ch.S.formC t y (GlobalTheory.IndefiniteRowSideFullHecke.BasisPolynomialParabolics.fp (ch.G.V (.grid 0 D.R.m)) g)))) ch.cv.v := by sorry
