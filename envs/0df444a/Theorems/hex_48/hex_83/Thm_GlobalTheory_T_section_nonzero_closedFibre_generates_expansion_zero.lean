-- Prove2me | Theorems.hex_48.hex_83.Thm_GlobalTheory_T_section_nonzero_closedFibre_generates_expansion_zero
-- name    : GlobalTheory.T.section_nonzero_closedFibre_generates_expansion_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:33.52385+00:00
-- url     : https://prove2.me/theorems/4883b854-c476-5d77-add8-6f304dd86f08
-- title:
--   T: section nonzero closed Fibre generates expansion zero
-- statement:
--   The T construction uses the section nonzero closed Fibre generates expansion zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SectionNonzeroClosedFibreGeneratesExpansionZeroStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SectionNonzeroClosedFibreGeneratesExpansionZeroStatement.lean#L12-L13

import Mathlib
import Definitions.hex_30.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionNonzeroClosedFibreGeneratesExpansionZero
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionNonzeroClosedFibreGeneratesExpansionZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.ThetaPtMove GlobalTheory.ConstFam
open GlobalTheory.Ex.OneGen GlobalTheory.UT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.section_nonzero_closedFibre_generates_expansion_zero : LL → AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ σ : H0 U.LG.L 1, (∃ g, G.hom g = closedPoint V ∧ g ∈ nonzeroLocus σ) → (∀ s : H0 U.LG.L 1, ∃ b : V, SecIsMul G.hom b s σ) ∧ ∀ σ' : U.SecGF F 1, (∀ z J, Good U.LG.L z J → sval σ' (𝟙 _) z J = sval σ (UnifPre.gFK (G := G) F) z J) → ∃ ϑ, U.ExpandsG F 1 σ' ϑ ∧ Prim D Q v ϑ := by sorry
