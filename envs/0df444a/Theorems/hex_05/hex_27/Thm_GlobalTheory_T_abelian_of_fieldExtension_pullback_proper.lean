-- Prove2me | Theorems.hex_05.hex_27.Thm_GlobalTheory_T_abelian_of_fieldExtension_pullback_proper
-- name    : GlobalTheory.T.abelian_of_fieldExtension_pullback_proper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:26:33.387482+00:00
-- url     : https://prove2.me/theorems/05275945-a419-5ba9-93d6-2f59e47a7545
-- title:
--   T: abelian of field Extension pullback proper
-- statement:
--   The T construction uses the abelian of field Extension pullback proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianOfFieldExtensionPullbackProperStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianOfFieldExtensionPullbackProperStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOfFieldExtensionPullbackProper
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_98.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOfFieldExtensionPullbackProperStatement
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
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelian_of_fieldExtension_pullback_proper : ∀ (K K' : Type) [Field K] [Field K'] (i : K →+* K') (G : Over (Sp K)) [GrpObj G] (B : Over (Sp K')) [GrpObj B] (φ : B.left ⟶ G.left) (g : ℕ), IsSemiAbelian G → IsGrpPullback B G (spMap i) φ → IsProper B.hom → SmoothOfRelativeDimension g B.hom → IsAbelianScheme G ∧ SmoothOfRelativeDimension g G.hom := by sorry
