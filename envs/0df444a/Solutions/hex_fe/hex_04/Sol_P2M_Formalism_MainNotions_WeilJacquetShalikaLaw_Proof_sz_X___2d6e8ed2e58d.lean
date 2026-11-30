-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___2d6e8ed2e58d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:25:45.697541+00:00
-- url     : https://prove2.me/submissions/9a7f00dc-fca3-40a1-97e9-d9d7f451a9a9

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution (s : Scale) (n : ℕ) (hn : 0 < n) : s.X'' n = s.x * n * s.X' := by
  have hx : 0 < s.x := by linarith [s.one_lt_alt]
  have ha : 0 < s.a := by
    unfold Scale.a Scale.b
    exact mul_pos hx (Real.exp_pos _)
  have hX : 0 < s.X' := by
    unfold Scale.X'
    exact Real.exp_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Scale.X'' Scale.w'' Scale.b'
  field_simp
  try ring
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
