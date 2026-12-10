-- Prove2me | Theorems.hex_30.hex_68.Thm_GlobalTheory_CoverForms_exists_pow_smul_eq_zero
-- name    : GlobalTheory.CoverForms.exists_pow_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:53:12.951644+00:00
-- url     : https://prove2.me/theorems/306891b1-a911-59f5-9f1a-0db3794ba693
-- title:
--   Cover Forms: exists pow smul eq zero
-- statement:
--   The Cover Forms construction uses the exists pow smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalOneFormEqZeroOfAffineCoverRestrictions.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalOneFormEqZeroOfAffineCoverRestrictions.lean#L17-L44

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RedHomAlgebraMap
import Definitions.hex_bc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalOneFormEqZeroOfAffineCoverRestrictions
import Theorems.hex_84.hex_2b.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_pow_smul_eq_zero
import Theorems.hex_3a.hex_84.Thm_GlobalTheory_AbLaw_SecOn_exists_pow_smul_eq_zero
import Theorems.hex_4f.hex_84.Thm_GlobalTheory_GenericFreeness_HasBasisAway_exists_pow_smul_eq_zero
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_QCoh_exists_pow_smul_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoverForms
open KaehlerDifferential

theorem GlobalTheory.CoverForms.exists_pow_smul_eq_zero {R C B : Type} [CommRing R] [CommRing C] [CommRing B]
    [Algebra R C] [Algebra R B] (g : C →ₐ[R] B) (f : C)
    (hloc : @IsLocalization.Away C _ f B _ g.toRingHom.toAlgebra)
    (L : Ω[C⁄R] →ₗ[R] Ω[B⁄R]) (hD : ∀ c, L (D R C c) = D R B (g c))
    (hs : ∀ (c : C) (α : Ω[C⁄R]), L (c • α) = g c • L α)
    (α : Ω[C⁄R]) (h : L α = 0) : ∃ m : ℕ, f ^ m • α = 0 := by sorry
