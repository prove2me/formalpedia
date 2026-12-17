-- Prove2me | Theorems.hex_1f.hex_74.Thm_GlobalTheory_Mum_exists_open_mul_mem
-- name    : GlobalTheory.Mum.exists_open_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:02:19.531148+00:00
-- url     : https://prove2.me/theorems/1f7431c5-8301-5e7d-8742-477182033e5a
-- title:
--   Mum: exists open mul mem
-- statement:
--   The Mum construction uses the exists open mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenTranslationsMovingClosedPointsIntoOpen.lean#L18-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenTranslationsMovingClosedPointsIntoOpen.lean#L18-L110

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_61.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducibleFibreFstStatement
import Definitions.hex_8f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImageSndOfSubsetSemiAbelianFibreStatement
import Definitions.hex_d4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSpecializesSemiAbelianSquareSameProjectionsStatement
import Definitions.hex_7d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenTranslationsMovingClosedPointsIntoOpen
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_open_mul_mem : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (V : G.left.Opens), (∃ v ∈ V, G.hom v = closedPoint R) → ∀ s : Finset G.left, (∀ x ∈ s, G.hom x = closedPoint R ∧ IsClosed ({x} : Set G.left)) → ∃ O : G.left.Opens, (∃ u ∈ O, G.hom u = closedPoint R) ∧ ∀ (Ω : Type) [Field Ω] (t : Sp Ω ⟶ Sp R) (x a : Over.mk t ⟶ G), (∀ z, x.left z ∈ s) → (∀ z, a.left z ∈ O) → ∀ z, (x * a).left z ∈ V := by sorry
