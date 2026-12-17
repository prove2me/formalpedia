-- Prove2me | Theorems.hex_25.hex_f6.Thm_GlobalTheory_AbCoh_AxesSq_axesO1_of_isAbelianScheme
-- name    : GlobalTheory.AbCoh.AxesSq.axesO1_of_isAbelianScheme
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:39:57.397499+00:00
-- url     : https://prove2.me/theorems/25f6e2fc-6bc5-5254-bf39-153eb8d74b45
-- title:
--   Axes Sq: axes O1 of is Abelian Scheme
-- statement:
--   The Axes Sq construction uses the axes O1 of is Abelian Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AxesVanishingNoetherianAbelian.lean#L121-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AxesVanishingNoetherianAbelian.lean#L121-L153

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeBaseChangeAndSquareStatement
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyAbelianVarietyAlgClosedStatement
import Definitions.hex_a4.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureCohomologyResidueFieldFibreStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupIdStatement
import Definitions.hex_c7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecialFibreCohomologyLiftArtinianStatement
import Definitions.hex_bd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFunctionsConstantAfterBaseChangeOfAbelianSStatement
import Definitions.hex_45.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitInjectiveOfForallPrimeBaseChangeFieldInject
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSquareAffineH1Vanish
import Definitions.hex_c5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AxesVanishingNoetherianAbelian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AbCoh GlobalTheory.AbCoh.AxesSq

theorem GlobalTheory.AbCoh.AxesSq.axesO1_of_isAbelianScheme : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A]
    (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → AxesVanishingStructureSheafDegOne A := by sorry
