-- Prove2me | solution 1 for GlobalTheory.VertDegProj.chiLen_pullback_of_suppDim_le_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:34:43.372467+00:00
-- url     : https://prove2.me/submissions/6fd27dba-9829-46b2-8ccd-c23fa14573f4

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
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_b6.hex_00.Thm_GlobalTheory_T_finite_flat_cover_extension
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support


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
namespace GlobalTheory.VertDegProj
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (B B' : Vert.Model O) (f : Vert.Model.Hom B' B) (U : B.X.Opens) (n : ℕ)
    (hU : ∀ x ∈ U, ∃ V : B.X.Opens, x ∈ V ∧ V ≤ U ∧ IsAffineOpen V ∧ IsAffineOpen (f.f ⁻¹ᵁ V) ∧
        (letI := (f.f.app V).hom.toAlgebra
         Module.Free Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧ Module.Finite Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧
          Module.finrank Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) = n))
    (G : B.X.Modules) [IsFiniteQC G] (hG : B.IsVertical G) (h0 : suppDim G ≤ 0)
    (hGU : support G ⊆ (U : Set B.X)) :
    chiLen O ((Scheme.Modules.pullback f.f).obj G) = n * chiLen O G :=
  GlobalTheory.T.finite_flat_cover_extension O B B' f U n hU G hG h0 hGU
end GlobalTheory.VertDegProj
