-- Prove2me | Theorems.hex_14.hex_27.Thm_GlobalTheory_QuotientNorm_eq_of_gs
-- name    : GlobalTheory.QuotientNorm.eq_of_gs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:27:58.373633+00:00
-- url     : https://prove2.me/theorems/14273d63-e5c1-5c32-aa7c-1547fcfe9e9b
-- title:
--   Quotient Norm: eq of gs
-- statement:
--   The Quotient Norm construction uses the eq of gs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAffineCoverOfQuotient.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAffineCoverOfQuotient.lean#L46-L49

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulApplyEqOfEqOnInvariants
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAffineCoverOfQuotient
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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory GlobalTheory.QuotientNorm
open TopologicalSpace
variable {G : Type} [Group G] {X Y : Scheme.{0}} {ρ : G →* Aut X} {π : X ⟶ Y}

theorem GlobalTheory.QuotientNorm.eq_of_gs (h : IsAffineQuotient ρ π) {W : Y.Opens} {a b : Γ(Y, W)}
    (e : ∀ x, π x ∈ W → gs π x W a = gs π x W b) : a = b := by sorry
