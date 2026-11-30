-- Prove2me | Theorems.hex_48.hex_93.Thm_GlobalTheory_CompanionTheory_CurveJ_Rw_append
-- name    : GlobalTheory.CompanionTheory.CurveJ.Rw_append
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:38:43.561998+00:00
-- url     : https://prove2.me/theorems/48932b99-422f-5995-847e-8508712e496b
-- title:
--   Curve J: Rw append
-- statement:
--   The Curve J construction uses the Rw append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusJointCurve.lean#L133-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusJointCurve.lean#L133-L139

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_5c.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnUncurryOfFrame
import Definitions.hex_15.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordSmooth
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusJointCurve
import Theorems.hex_2d.hex_ec.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_sum_eps
import Theorems.hex_41.hex_53.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_contDiff_eps
import Theorems.hex_91.hex_76.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_isOpen_dom
import Theorems.hex_b7.hex_1a.Thm_GlobalTheory_CompanionTheory_WaveCp_Frame_sum_eps
import Theorems.hex_05.hex_71.Thm_GlobalTheory_CompanionTheory_WaveK_Base_RwLinPf_rwLin
import Theorems.hex_e8.hex_18.Thm_GlobalTheory_CompanionTheory_WaveK_Base_RwLinPf_word_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Asymptotics
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CurveJ
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
open GlobalTheory.CompanionTheory.WaveCp.Frame (eps contDiff_eps sum_eps isOpen_dom)
open GlobalTheory.CompanionTheory.WaveK.Base.RwLinPf (rwLin word_smooth)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.CurveJ.Rw_append (w w' : List (Bool × Fin n × Fin n)) (f : Mat n → V) :
    Rw w' (Rw w f) = Rw (w' ++ w) f := by sorry
