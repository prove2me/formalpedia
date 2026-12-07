-- Prove2me | Theorems.hex_21.hex_21.Thm_GlobalTheory_CM_PureHom_linear_lift_unique
-- name    : GlobalTheory.CM.PureHom.linear_lift_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:02:19.869398+00:00
-- url     : https://prove2.me/theorems/2121aaed-dd3d-5eea-be41-d0b09d095f1b
-- title:
--   Pure Hom: linear lift unique
-- statement:
--   The Pure Hom construction uses the linear lift unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilPairingEqCmIntegerOfPureType.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilPairingEqCmIntegerOfPureType.lean#L20-L27

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_46.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulOfRankOneStatement
import Definitions.hex_ce.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEndomorphismOfConjugateAdjointFormStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilPairingEqCmIntegerOfPureType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.PureHom
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left} {g g' : ℕ}

theorem GlobalTheory.CM.PureHom.linear_lift_unique (u : HolUnif A L g) (u' : HolUnif A' L' g')
    (h₂ : ∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) (h₁ : ∀ v, IsTangent v → ∃! w, u'.IsDiff w v)
    (f : A ⟶ A') [IsMonHom f] {F F' : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)}
    (hF : ∀ z, u'.ex (F z) = u.ex z ≫ f) (hF' : ∀ z, u'.ex (F' z) = u.ex z ≫ f) : F = F' := by sorry
