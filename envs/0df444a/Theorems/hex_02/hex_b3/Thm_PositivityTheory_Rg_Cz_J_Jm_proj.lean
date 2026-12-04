-- Prove2me | Theorems.hex_02.hex_b3.Thm_PositivityTheory_Rg_Cz_J_Jm_proj
-- name    : PositivityTheory.Rg.Cz.J.Jm_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:18:29.914235+00:00
-- url     : https://prove2.me/theorems/02b3b427-d8f5-5818-979a-29886693af31
-- title:
--   J: Jm proj
-- statement:
--   The J construction uses the Jm proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/MatrixConjugateSums/Summand.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/MatrixConjugateSums/Summand.lean#L106-L111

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

theorem PositivityTheory.Rg.Cz.J.Jm_proj (S : Submodule ℂ (EuclideanSpace ℂ I)) {u : EuclideanSpace ℂ I} (hu : u ∈ S) :
    Jm S *ᵥ ((Jm S)ᴴ *ᵥ u.ofLp) = u.ofLp := by sorry
