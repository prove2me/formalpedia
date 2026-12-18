-- Prove2me | solution 1 for GlobalTheory.VertDegProj.isVertical_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:51:39.948381+00:00
-- url     : https://prove2.me/submissions/197ce142-ee94-44ae-bf32-eb84c49edcc5

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_87.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatLocusCodimBoundStatement
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatCoverExtensionStatement
import Definitions.hex_c9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackTwistedSectionIsoStatement
import Definitions.hex_67.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackVerticalDivisorIsoStatement
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportPullbackEqPreimageStatement
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetDimDropClosedStatement
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullback
import Theorems.hex_bb.hex_18.Thm_GlobalTheory_VertDegProj_support_pullback
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_86.hex_1d.Thm_GlobalTheory_QCoh_support_pullback
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.Twist
open GlobalTheory GlobalTheory.VertDegProj
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.VertDegProj
theorem _root_.solution (B B' : Vert.Model O) (f : Vert.Model.Hom B' B) (G : B.X.Modules)
    [IsFiniteQC G] (hG : B.IsVertical G) : B'.IsVertical ((Scheme.Modules.pullback f.f).obj G) :=
  fun x hx hx' => by
    rw [support_pullback] at hx
    exact hG _ hx ((Vert.Model.preimage_gen f.comp_str).ge hx')
end GlobalTheory.VertDegProj
