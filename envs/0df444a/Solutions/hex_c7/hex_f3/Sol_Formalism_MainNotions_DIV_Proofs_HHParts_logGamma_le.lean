-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.logGamma_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:35.136129+00:00
-- url     : https://prove2.me/submissions/f9c65e2f-f8d0-4651-a9f2-14b979724f2e

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (y : ℝ) (hy : 2 ≤ y) : Real.log (Real.Gamma y) ≤ y * Real.log y := by
  have hn1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hn2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2n : (2:ℝ) ≤ (⌈y⌉₊ : ℝ) := le_trans hy hn1
  have h2n' : 2 ≤ ⌈y⌉₊ := by exact_mod_cast h2n
  set n := ⌈y⌉₊ with hn
  have hm : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega)]; ring
  have hΓ : Real.Gamma y ≤ Real.Gamma n :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 hy) (Set.mem_Ici.2 h2n) hn1
  rw [hm, Real.Gamma_nat_eq_factorial] at hΓ
  have hf : ((n - 1).factorial : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast Nat.factorial_le_pow (n - 1)
  have hpos : 0 < Real.Gamma y := Real.Gamma_pos_of_pos (by linarith)
  have e1 := Real.log_le_log hpos (hΓ.trans hf)
  rw [Real.log_pow] at e1
  have hc1 : (1:ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hc2 : ((n - 1 : ℕ) : ℝ) ≤ y := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have l0 : 0 ≤ Real.log ((n - 1 : ℕ) : ℝ) := Real.log_nonneg hc1
  have l1 : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log y := Real.log_le_log (by linarith) hc2
  calc Real.log (Real.Gamma y) ≤ ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) := e1
    _ ≤ y * Real.log y := mul_le_mul hc2 l1 l0 (by linarith)
end Formalism.MainNotions.DIV.Proofs.HHParts
