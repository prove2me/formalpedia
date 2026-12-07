-- Prove2me | Theorems.hex_19.hex_cf.Thm_GlobalTheory_NoRatCurve_rhoMap_invSelf
-- name    : GlobalTheory.NoRatCurve.rhoMap_invSelf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:41.796045+00:00
-- url     : https://prove2.me/theorems/19cfd67f-8e65-553b-a445-769f99273ad4
-- title:
--   No Rat Curve: rho Map inv Self
-- statement:
--   The No Rat Curve construction uses the rho Map inv Self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MorphismOpenAffineLineAbelianSchemeConst.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MorphismOpenAffineLineAbelianSchemeConst.lean#L29-L40

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_e2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendAffineLineMorphismToProperAcrossPointStatement
import Definitions.hex_64.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLineToAbelianVarietyConstStatement
import Definitions.hex_04.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversionCoordinateLocalizationPolynomialStatement
import Definitions.hex_71.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismOpenAffineLineAbelianSchemeConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.NoRatCurve
variable (k : Type) [Field k] (P : Polynomial k)

theorem GlobalTheory.NoRatCurve.rhoMap_invSelf : rhoMap k P (IsLocalization.Away.invSelf (Polynomial.X : Polynomial k)) =
    algebraMap (Polynomial k) (Localization.Away (Polynomial.X * P)) P *
      IsLocalization.Away.invSelf (Polynomial.X * P) := by sorry
