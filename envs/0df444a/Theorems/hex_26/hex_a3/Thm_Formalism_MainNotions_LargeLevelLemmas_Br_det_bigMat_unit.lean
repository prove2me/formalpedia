-- Prove2me | Theorems.hex_26.hex_a3.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_det_bigMat_unit
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.det_bigMat_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:50:51.927768+00:00
-- url     : https://prove2.me/theorems/26a38871-3d37-5b44-a35a-baf3c49c305d
-- title:
--   Br: det big Mat unit
-- statement:
--   The Br construction uses the det big Mat unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L83-L91

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable {R K : Type*} [CommRing K] {g n d : Type*} [Fintype g] [DecidableEq g] [Fintype n]
  [DecidableEq n] [Fintype d] [DecidableEq d]

theorem Formalism.MainNotions.LargeLevelLemmas.Br.det_bigMat_unit (F : R → K) (Θ : Matrix g g R) :
    (bigMat (fun a => (Matrix.of fun _ _ : Unit => F a)) Θ).det =
      (Matrix.of fun p q => F (Θ p q)).det := by sorry
