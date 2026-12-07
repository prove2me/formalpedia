-- Prove2me | solution 1 for GlobalTheory.LatAlmostStd.single_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:33:36.428853+00:00
-- url     : https://prove2.me/submissions/d1504e81-5c1e-4a4b-98b9-c059c0a28fcc

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntSmulMemOfFg
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll
import Theorems.hex_52.hex_d7.Thm_GlobalTheory_LatAlmostStd_evalV_single_same
import Theorems.hex_dc.hex_06.Thm_GlobalTheory_LatAlmostStd_evalV_single_ne
import Theorems.hex_da.hex_c4.Thm_GlobalTheory_LatAlmostStd_af_ext
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatAlmostStd
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.LatAlmostStd
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (c : AF F) (h1 : fstA F c = 0)
    (h2 : ∀ w, ¬ w = v → evalV F w (sndA F c) = 0) : pairA F 0 (singleV F v 1) * c = c := by
  refine Prod.ext ((zero_mul _).trans h1.symm) (af_ext fun w => ?_)
  change evalV F w (singleV F v 1 * sndA F c) = evalV F w (sndA F c)
  rw [map_mul]
  by_cases hw : w = v
  · subst hw; rw [evalV_single_same, one_mul]
  · rw [evalV_single_ne v _ hw, zero_mul, h2 w hw]
end GlobalTheory.LatAlmostStd
