-- Prove2me | Theorems.hex_2a.hex_56.Thm_GlobalTheory_RescaleBimult_exists_rescale_tauBimult
-- name    : GlobalTheory.RescaleBimult.exists_rescale_tauBimult
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:57:27.353026+00:00
-- url     : https://prove2.me/theorems/2a564f67-2b19-5572-be75-38ce13d71fb7
-- title:
--   Rescale Bimult: exists rescale tau Bimult
-- statement:
--   The Rescale Bimult construction uses the exists rescale tau Bimult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationRescaleTauBimultExists.lean#L85-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationRescaleTauBimultExists.lean#L85-L143

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_7b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleTrivialization
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleTauBimultExists
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale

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
noncomputable section
open GlobalTheory GlobalTheory.RescaleBimult
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.RescaleBimult.exists_rescale_tauBimult : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R),
    ∃ g : D.X → (FractionRing R)ˣ, (GlobalTheory.PolDeg.rescale D g).TauBimult := by sorry
