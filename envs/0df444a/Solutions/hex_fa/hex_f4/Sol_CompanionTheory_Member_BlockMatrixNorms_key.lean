-- Prove2me | solution 1 for CompanionTheory.Member.BlockMatrixNorms.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:00:44.175832+00:00
-- url     : https://prove2.me/submissions/2d8d5341-96fd-40b1-b8df-de901595bd36

import Mathlib
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightTranslate
import Definitions.hex_f5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalSumEmbeddingLeMul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.SquareComm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.BlockMatrixNorms
namespace CompanionTheory.Member.BlockMatrixNorms
theorem _root_.solution {c c' a a' b b' : NNReal} (h : c ≤ max a b) (h' : c' ≤ max a' b') :
    max 1 (max c c') ≤ max 1 (max a a') * max 1 (max b b') := by
  have hA : 1 ≤ max 1 (max a a') := le_max_left _ _
  have hB : 1 ≤ max 1 (max b b') := le_max_left _ _
  have l1 : max 1 (max a a') ≤ max 1 (max a a') * max 1 (max b b') := le_mul_of_one_le_right' hB
  have l2 : max 1 (max b b') ≤ max 1 (max a a') * max 1 (max b b') := le_mul_of_one_le_left' hA
  refine max_le (hA.trans l1) (max_le (h.trans (max_le ?_ ?_)) (h'.trans (max_le ?_ ?_)))
  · exact (le_max_of_le_right (le_max_left _ _)).trans l1
  · exact (le_max_of_le_right (le_max_left _ _)).trans l2
  · exact (le_max_of_le_right (le_max_right _ _)).trans l1
  · exact (le_max_of_le_right (le_max_right _ _)).trans l2
end CompanionTheory.Member.BlockMatrixNorms
