-- Prove2me | solution 1 for GlobalTheory.KeyZh.unifAlong_of_zhOut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T21:43:10.628491+00:00
-- url     : https://prove2.me/submissions/a35d6402-d403-4f49-b2e4-620e0cd232bf

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_62.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaEvenDegenerationGlobalStatement
import Definitions.hex_c3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateDividesOnNonzeroLocusSectionStatement
import Definitions.hex_c1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedThetaSectionNonzeroEveryFibreStatement
import Definitions.hex_c2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianExtensionAbelianLocusNonemptyStatement
import Definitions.hex_62.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantBundlePowEightIsoDetHodgePowFour
import Theorems.hex_f0.hex_2c.Thm_GlobalTheory_PolDeg_IsMumfordFam_unif
import Theorems.hex_58.hex_86.Thm_GlobalTheory_PolDeg_IsMumfordOf_unif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.KeyZh
namespace GlobalTheory.KeyZh
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ZH.ArithBase o Ω] (S : ZH.ThetaSys o Ω) (ρ : S.Real) (M : ZH.RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (Zh : ZH.ZHOut ρ M U₀ EE), UnifAlong Zh.G Zh.L.L := by
  intro o Ω _ _ _ _ S ρ M U₀ EE Zh V _ _ _ _ hc _ ξ hne _
  obtain ⟨D, A, U, hU, -⟩ := Zh.unif V inferInstance inferInstance hc ξ hne
  exact ⟨D, A, U, hU⟩
end GlobalTheory.KeyZh
