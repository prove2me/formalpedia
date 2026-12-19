-- Prove2me | solution 1 for UpperTheory.ExcSet.small_le_lJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T07:13:37.12673+00:00
-- url     : https://prove2.me/submissions/bcc8dee2-4a08-4da9-aa82-b8e0a4c85c36

import Mathlib
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExponentLogLeOfCut
import Definitions.hex_06.hex_17.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExcSet
import Theorems.hex_2f.hex_bb.Thm_Formalism_CohomologicalDescent_Down_hL
import Theorems.hex_ae.hex_56.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_paramsLJ_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
open UpperTheory UpperTheory.ExcSet
namespace UpperTheory.ExcSet
theorem _root_.solution (D : D7) (P : Par) (hH : P.Hyp) (hL : P.Large) (hf : P.f = D.R.f) (hfk : P.f ≤ P.k)
    {l : ℕ} (hl : l ∈ D.host.small) : (l : ℝ) ≤ P.lJ := by
  have h1 : l ≤ D.host.QS := Nat.le_of_mem_primeFactors hl
  have h2 := D.host.QS_le
  have h3 : D.R.f = 2 * D.R.n := rfl
  have h4 := hH.t_ge
  have h5 := hH.f_pos
  have h6 : l ≤ P.k * P.t := by
    have : D.R.n ^ 2 ≤ P.k * P.t := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have h7 : (l : ℝ) ≤ (P.k : ℝ) * (P.t : ℝ) := by exact_mod_cast h6
  have hk : (0 : ℝ) < P.k := by exact_mod_cast (by omega : 0 < P.k)
  have ht : (0 : ℝ) < P.t := by exact_mod_cast (by omega : 0 < P.t)
  have hc := (Formalism.CohomologicalDescent.LogSmallConstantBounds.paramsLJ_holds P hH hL).1
  have hb := hL.b_gt
  refine h7.trans (le_trans ?_ hc)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_pos hk ht, sq_nonneg ((P.k : ℝ) * P.t)]
end UpperTheory.ExcSet
