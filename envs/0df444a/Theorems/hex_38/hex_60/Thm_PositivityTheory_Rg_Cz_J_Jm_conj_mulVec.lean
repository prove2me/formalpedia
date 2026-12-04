-- Prove2me | Theorems.hex_38.hex_60.Thm_PositivityTheory_Rg_Cz_J_Jm_conj_mulVec
-- name    : PositivityTheory.Rg.Cz.J.Jm_conj_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:19:29.177939+00:00
-- url     : https://prove2.me/theorems/386009a2-0edc-5d35-9762-3d720fc38933
-- title:
--   J: Jm conj mul Vec
-- statement:
--   The J construction uses the Jm conj mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/MatrixConjugateSums/Summand.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/MatrixConjugateSums/Summand.lean#L92-L96

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Definitions.hex_91.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {I G : Type} [Fintype I] [DecidableEq I] (T : G → Matrix I I ℂ)
variable {T}

theorem PositivityTheory.Rg.Cz.J.Jm_conj_mulVec (S : Submodule ℂ (EuclideanSpace ℂ I)) (x : EuclideanSpace ℂ I) :
    (Jm S)ᴴ *ᵥ x.ofLp = fun k => ⟪((stdOrthonormalBasis ℂ S k : S) : EuclideanSpace ℂ I), x⟫_ℂ := by sorry
