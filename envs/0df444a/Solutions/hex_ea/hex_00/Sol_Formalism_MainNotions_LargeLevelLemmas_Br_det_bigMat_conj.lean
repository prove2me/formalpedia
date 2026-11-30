-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.Br.det_bigMat_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:11:51.757598+00:00
-- url     : https://prove2.me/submissions/33089e85-4ed2-42c5-af2d-59a73281c5d0

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_8a.hex_a0.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_bigMat_conj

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
namespace Formalism.MainNotions.LargeLevelLemmas.Br
theorem _root_.solution (F : R → Matrix n n K) (Cm : Matrix d n K) (Cm' : Matrix n d K)
    (h1 : Cm * Cm' = 1) (h2 : Cm' * Cm = 1) (Θ : Matrix g g R) :
    (bigMat (fun a => Cm * F a * Cm') Θ).det = (bigMat F Θ).det := by
  rw [bigMat_conj]
  refine Matrix.det_conj_of_mul_eq_one ?_ ?_
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, h1, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, h2, Matrix.one_kronecker_one]
end Formalism.MainNotions.LargeLevelLemmas.Br
