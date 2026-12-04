-- Prove2me | Theorems.hex_45.hex_b9.Thm_GlobalTheory_T_exists_variety_flagRefinementBundle_of_goodModel
-- name    : GlobalTheory.T.exists_variety_flagRefinementBundle_of_goodModel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:29:51.223327+00:00
-- url     : https://prove2.me/theorems/45b93d93-a594-5aad-bc34-966d6a854f73
-- title:
--   T: exists variety flag Refinement Bundle of good Model
-- statement:
--   The T construction uses the exists variety flag Refinement Bundle of good Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsVarietyFlagRefinementBundleOfGoodModelStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsVarietyFlagRefinementBundleOfGoodModelStatement.lean#L6-L7

import Mathlib
import Definitions.hex_dc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyFlagRefinementBundleOfGoodModel
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_86.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyFlagRefinementBundleOfGoodModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_variety_flagRefinementBundle_of_goodModel : ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (M : RatModel F Ω) (d : ℕ) (ι : Type) (m k : ι → ℕ) (S : Fr M m k), Good M d → ∃ (Y : GlobalTheory.ProjVar.Var F) (φ : Ω →ₐ[F] Y.Fn) (f : Y.X ⟶ M.Z) (S' : Fr (ratOf Y) m k), Y.dim = d ∧ Refines S S' φ f := by sorry
