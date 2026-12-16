-- Prove2me | Theorems.hex_29.hex_c8.Thm_GlobalTheory_QuadTend_kappa_add
-- name    : GlobalTheory.QuadTend.kappa_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:39:24.947137+00:00
-- url     : https://prove2.me/theorems/29c828c1-0080-5965-be9d-8c1d8e2bc359
-- title:
--   Quad Tend: kappa add
-- statement:
--   The Quad Tend construction uses the kappa add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEvenCubicalValuesNotMemMaximalIdealPow.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEvenCubicalValuesNotMemMaximalIdealPow.lean#L71-L72

import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSublevelOfIntQuadraticGeOneStatement
import Definitions.hex_64.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeightOneValuationsControlSubgroupStatement
import Definitions.hex_3a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEvenCubicalValuesNotMemMaximalIdealPow
import Theorems.hex_de.hex_f5.Thm_GlobalTheory_UT_PsiPull_kappa_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.QuadTend
variable {G X : Type*} [CommGroup G] [AddCommGroup X] (κ : X → G)
variable {κ}

theorem GlobalTheory.QuadTend.kappa_add (a b : X) : κ (a + b) = κ a * κ b * defect κ a b := by sorry
