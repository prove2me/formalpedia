-- Prove2me | solution 1 for Formalism.L2.DIV.inert_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:03:32.708044+00:00
-- url     : https://prove2.me/submissions/b761e641-8031-480a-ad03-7fb094a58434

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Theorems.hex_58.hex_4a.Thm_Formalism_L2_DIV_lpF_flat
import Theorems.hex_f8.hex_9e.Thm_Formalism_L2_DIV_NumDatum_sum_orbit_total
import Theorems.hex_8f.hex_02.Thm_Formalism_L2_DIV_NumDatum_k_sub_one_nonneg
import Theorems.hex_f6.hex_34.Thm_Formalism_L2_DIV_NumDatum_two_le_ordP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
namespace Formalism.L2.DIV
theorem _root_.solution : NumDatum.FInertFlat := by
  intro N j p hp hc hw hflat
  have hk := N.k_sub_one_nonneg
  unfold NumDatum.FInert
  split_ifs with h
  · rfl
  · have hn : (N.ordP p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have h1 : ∀ z : RPl N.R, N.FOrb j p z =
        (∑ s : ZMod (N.ordP p), ((N.R.k : ℝ) - 1) * N.w j (N.pos p z s.val)) / ((p : ℝ) ^ 2 - 1) := fun z =>
      lpF_flat p (N.ordP p) _ hp.two_le (N.two_le_ordP hc h) (fun s => mul_nonneg hk (hw _))
        (fun a b => by
          have := mul_le_mul_of_nonneg_left (hflat (N.pos p z b.val) (N.pos p z a.val)) hk
          linarith)
    rw [Finset.sum_congr rfl fun z _ => h1 z, ← Finset.sum_div, ← Finset.sum_div,
      N.sum_orbit_total p (fun z => ((N.R.k : ℝ) - 1) * N.w j z)]
    field_simp
end Formalism.L2.DIV
