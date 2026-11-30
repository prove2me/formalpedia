-- Prove2me | Theorems.hex_32.hex_b3.Thm_GlobalTheory_T_exists_symplecticLevel_baseChange_polarisedAbelian
-- name    : GlobalTheory.T.exists_symplecticLevel_baseChange_polarisedAbelian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:32:31.306073+00:00
-- url     : https://prove2.me/theorems/32b3ce6f-8e05-5f87-a6f0-2b602282ee1d
-- title:
--   T: exists symplectic Level base Change polarised Abelian
-- statement:
--   The T construction uses the exists symplectic Level base Change polarised Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSymplecticLevelBaseChangePolarisedAbelianStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSymplecticLevelBaseChangePolarisedAbelianStatement.lean#L14-L15

import Mathlib
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymplecticLevelBaseChangePolarisedAbelian
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_86.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymplecticLevelBaseChangePolarisedAbelianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_symplecticLevel_baseChange_polarisedAbelian : Laws → ∀ (S S' : Scheme.{0}) [IsLocallyNoetherian S] [IsLocallyNoetherian S'] (f : S' ⟶ S) (P : PolAV S) (P' : PolAV S') (φ : P'.A.left ⟶ P.A.left), IsGrpPullback P'.A P.A f φ → LBIso P'.L (P.L.pull φ) → P'.g = P.g → ∀ (k : ℕ) (ze : Γ(S, ⊤)ˣ) (ze' : Γ(S', ⊤)ˣ), f.appTop.hom ze.val = ze'.val → IsPrimitiveRoot ze' k → ∀ lev : Out.Level P k ze, ∃ lev' : Out.Level P' k ze', ∀ (i : Fin (2 * P.g)) (i' : Fin (2 * P'.g)), (i : ℕ) = i' → (lev'.pt i').left ≫ φ = f ≫ (lev.pt i).left := by sorry
