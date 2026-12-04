-- Prove2me | Theorems.hex_04.hex_3c.Thm_GlobalTheory_FlagBundle_eq_zero_of_sum_genPt
-- name    : GlobalTheory.FlagBundle.eq_zero_of_sum_genPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:14.352572+00:00
-- url     : https://prove2.me/theorems/043c26b4-9249-534f-8ea5-64d1e3ad58a4
-- title:
--   Flag Bundle: eq zero of sum gen Pt
-- statement:
--   The Flag Bundle construction uses the eq zero of sum gen Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProjectiveBundleOfLatticeIsProjOver.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProjectiveBundleOfLatticeIsProjOver.lean#L42-L60

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_72.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjBundleClosure
import Definitions.hex_f7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjectiveBundleOfLatticeIsProjOver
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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {Ω : Type} [Field Ω] {J : Type} [Fintype J] [DecidableEq J]

theorem GlobalTheory.FlagBundle.eq_zero_of_sum_genPt (j₀ : J) (b : J → Ω) (h : ∑ j, algebraMap Ω _ (b j) * genPt Ω j₀ j = 0) : b = 0 := by sorry
