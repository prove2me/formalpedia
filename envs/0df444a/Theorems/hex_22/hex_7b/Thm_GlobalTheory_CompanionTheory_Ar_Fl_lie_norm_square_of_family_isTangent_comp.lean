-- Prove2me | Theorems.hex_22.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Fl_lie_norm_square_of_family_isTangent_comp
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.lie_norm_square_of_family.isTangent_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:17:18.704378+00:00
-- url     : https://prove2.me/theorems/227bbb19-65aa-587f-a981-afc3cd4b6a3d
-- title:
--   lie norm square of family: is Tangent comp
-- statement:
--   The lie norm square of family construction uses the is Tangent comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/HermFormSelfEqRe.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/HermFormSelfEqRe.lean#L33-L36

import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_51.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplexStatement
import Definitions.hex_32.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmActionPolarisedCurveAdjointConj
import Definitions.hex_a4.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUnique
import Definitions.hex_a3.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogeny
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
import Definitions.hex_be.hex_ec.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_HermFormSelfEqRe
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_HomLinear_isTangent_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.lie_norm_square_of_family

theorem GlobalTheory.CompanionTheory.Ar.Fl.lie_norm_square_of_family.isTangent_comp {A B : Over (Sp ℂ)} [GrpObj A] [GrpObj B] {x : epsR ℂ ⟶ A} (hx : IsTangent x) (f : A ⟶ B)
    [IsMonHom f] : IsTangent (x ≫ f) := by sorry
