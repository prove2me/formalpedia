-- Prove2me | solution 1 for UpperTheory.Mu.half_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:13:01.340057+00:00
-- url     : https://prove2.me/submissions/e5d0c366-2f36-4ccb-9309-0fa524bb6355

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_63.hex_f9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuLe
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuQDUnit
import Definitions.hex_83.hex_5f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_SumFactorizationMulLogLe
import Definitions.hex_a1.hex_e1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WDvdQS
import Definitions.hex_97.hex_c9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_SplitNotDvd
import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
import Theorems.hex_19.hex_69.Thm_UpperTheory_Mu_tr_odd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions KStar.Tree
open UpperTheory UpperTheory.Mu
variable {R : Ranks} (H : Host R)
namespace UpperTheory.Mu
theorem _root_.solution {l : ℕ} (h : l = H.q ∨ l = H.d) : ¬ (l - 1) / 2 ∣ R.t * R.r := by
  have hpos : 0 < R.t * R.r := (tr_odd R).pos
  obtain ⟨hq, hd⟩ := H.qd_big
  have e : 4 * R.t * R.r = 4 * (R.t * R.r) := by ring
  rw [e] at hq hd
  apply Nat.not_dvd_of_pos_of_lt hpos
  generalize R.t * R.r = N at *
  rcases h with rfl | rfl <;> omega
end UpperTheory.Mu
