-- Prove2me | Theorems.hex_40.hex_7c.Thm_GlobalTheory_DenseGlue_gm_mul_of_dense
-- name    : GlobalTheory.DenseGlue.gm_mul_of_dense
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:09:50.787511+00:00
-- url     : https://prove2.me/theorems/407ce320-e703-5a27-a200-223d7ce49d28
-- title:
--   Dense Glue: gm mul of dense
-- statement:
--   The Dense Glue construction uses the gm mul of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L195-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDvrOfCover.lean#L195-L212

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue

theorem GlobalTheory.DenseGlue.gm_mul_of_dense {X P : Scheme.{0}} [IsLocallyNoetherian X] [IsReduced X] (U : X.Opens)
    [IsDominant U.ι] (p : P ⟶ X) [Flat p] {O₁ O₂ O₃ O₄ : P.Opens} (s₁ : Γ(P, O₁)ˣ) (s₂ : Γ(P, O₂)ˣ)
    (s₃ : Γ(P, O₃)ˣ) (s₄ : Γ(P, O₄)ˣ)
    (h : ∀ x ∈ p ⁻¹ᵁ U, x ∈ O₁ → x ∈ O₂ → x ∈ O₃ → x ∈ O₄ →
      gm (𝟙 P) x _ s₁ * gm (𝟙 P) x _ s₂ = gm (𝟙 P) x _ s₃ * gm (𝟙 P) x _ s₄)
    (x : P) (h₁ : x ∈ O₁) (h₂ : x ∈ O₂) (h₃ : x ∈ O₃) (h₄ : x ∈ O₄) :
    gm (𝟙 P) x _ s₁ * gm (𝟙 P) x _ s₂ = gm (𝟙 P) x _ s₃ * gm (𝟙 P) x _ s₄ := by sorry
