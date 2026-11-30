-- Prove2me | Theorems.hex_36.hex_05.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_listProd
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.listProd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:50:17.940999+00:00
-- url     : https://prove2.me/theorems/36055fee-e503-5e63-8bb4-10d14ca28722
-- title:
--   SRel: list Prod
-- statement:
--   The SRel construction uses the list Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L55-L61

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
open Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] (R : SRel A A')
variable {R}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.listProd {ι : Type} (l : List ι) {f : ι → A} {f' : ι → A'} (h : ∀ i ∈ l, R.r (f i) (f' i)) :
    R.r (l.map f).prod (l.map f').prod := by sorry
