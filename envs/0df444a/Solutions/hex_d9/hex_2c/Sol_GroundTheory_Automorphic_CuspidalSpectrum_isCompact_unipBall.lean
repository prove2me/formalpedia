-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.isCompact_unipBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:18:37.270788+00:00
-- url     : https://prove2.me/submissions/bf285374-b957-4a54-9d7c-639aa858cf00

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
import Theorems.hex_75.hex_01.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isCompact_unipBallMat
import Theorems.hex_f6.hex_49.Thm_GroundTheory_Automorphic_CuspidalSpectrum_unipBallMat_subset_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (R : ℝ) : IsCompact (unipBall (K := K) (n := n) R) :=
  Units.isOpenEmbedding_val.isInducing.isCompact_preimage' (isCompact_unipBallMat R)
    (unipBallMat_subset_range R)
end GroundTheory.Automorphic.CuspidalSpectrum
