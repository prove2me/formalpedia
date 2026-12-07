-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisensteinPoissonSummation.GS_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:54.623263+00:00
-- url     : https://prove2.me/submissions/ac07bf69-85b8-4968-8d1f-b401962e4b1f

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_b2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCuspZeroFourierExpansion
import Theorems.hex_33.hex_73.Thm_GlobalTheory_CompanionTheory_EisensteinPoissonSummation_ee_add
import Theorems.hex_19.hex_b7.Thm_GlobalTheory_CompanionTheory_EisensteinPoissonSummation_ee_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisensteinPoissonSummation
namespace GlobalTheory.CompanionTheory.EisensteinPoissonSummation
theorem _root_.solution (r j : ℤ) (d : ℕ) (hd : 0 < d) : GS (r + j * d) d = GS r d := by
  unfold GS
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have : (((r + j * d : ℤ)) : ℂ) * (x : ℂ) ^ 2 / d = (r : ℂ) * (x : ℂ) ^ 2 / d + ((j * (x : ℤ) ^ 2 : ℤ) : ℂ) := by
    push_cast; field_simp
  rw [this, ee_add, ee_int, mul_one]
end GlobalTheory.CompanionTheory.EisensteinPoissonSummation
