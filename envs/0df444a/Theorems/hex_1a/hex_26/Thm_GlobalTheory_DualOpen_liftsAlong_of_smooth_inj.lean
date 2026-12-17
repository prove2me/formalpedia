-- Prove2me | Theorems.hex_1a.hex_26.Thm_GlobalTheory_DualOpen_liftsAlong_of_smooth_inj
-- name    : GlobalTheory.DualOpen.liftsAlong_of_smooth_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:53.699031+00:00
-- url     : https://prove2.me/theorems/1a26fc96-0232-56fe-80b5-1945e4e0e97d
-- title:
--   Dual Open: lifts Along of smooth inj
-- statement:
--   The Dual Open construction uses the lifts Along of smooth inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsAlongOfSmoothInj.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsAlongOfSmoothInj.lean#L20-L27

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_7f.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlong
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_34.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldChartOfInj
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSpectrumDualNumber
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongSmallExtensionOfDualNumberLiftingStatement
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongPrincipalSmallExtensionStatement
import Definitions.hex_f3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongOfSmoothInj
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualOpen

theorem GlobalTheory.DualOpen.liftsAlong_of_smooth_inj : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (U : Over (Sp R)) (M : LB (A ⊗ U).left), SmoothOfRelativeDimension g U.hom → Fam A M → Inj A M → ∀ (B : Type) [CommRing B] [IsLocalRing B] (t : B), t ∈ IsLocalRing.maximalIdeal B → IsLocalRing.maximalIdeal B * Ideal.span {t} = ⊥ → LiftsAlong A M B (Ideal.span {t}) := by sorry
