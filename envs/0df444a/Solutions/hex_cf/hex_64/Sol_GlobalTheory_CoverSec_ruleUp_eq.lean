-- Prove2me | solution 1 for GlobalTheory.CoverSec.ruleUp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:37:53.839527+00:00
-- url     : https://prove2.me/submissions/63fa33dd-48fa-43dd-8ffa-6b52ada7945d

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetIntegralOfDefinite
import Definitions.hex_24.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtRedPf
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Theorems.hex_be.hex_76.Thm_GlobalTheory_CoverSec_frOver_unique
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.CoverSec
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
namespace GlobalTheory.CoverSec
theorem _root_.solution (d : DeltaDat Xo c n) (f : Rul Xo c) (p : TRing d.c₂.F) (y₂ : FrPt d.Xo₂ d.c₂ p.R) :
    letI := algBelow d p.R
    ∀ y : FrPt Xo c p.R, FrOver d y₂ y → ruleUp d f p y₂ = evR Xo c f y := by
  letI := algBelow d p.R
  intro y h
  have hx : ∃ y : FrPt Xo c p.R, FrOver d y₂ y := ⟨y, h⟩
  have e : ruleUp d f p y₂ = evR Xo c f hx.choose := dif_pos hx
  rw [e, frOver_unique d GlobalTheory.abelianSchemeLaws_all.1.globalFns hx.choose_spec h]
end GlobalTheory.CoverSec
