-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.eBd_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:03:28.767006+00:00
-- url     : https://prove2.me/submissions/aebe47e1-4f91-49ca-b927-f122a7d7acf5

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_cb.hex_07.Thm_Formalism_MainNotions_RamifiedCoefficientChains_lam_eq
import Theorems.hex_dd.hex_21.Thm_Formalism_MainNotions_RamifiedCoefficientChains_one_le_lam
import Theorems.hex_96.hex_eb.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ramified_coefficient_chain_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (h η S b a : ℕ) (s₁ E e₂ t : ℝ) (ht : 0 ≤ t) (hb : b ≤ h)
    (ha : (a : ℝ) ≤ aR l (h + η) + 1)
    (hs₁ : s₁ ≤ (2 * (a : ℝ) + 2 * (η : ℝ) + (S : ℝ)) / ((l : ℝ) - 1) + 2 * lam l (h + η))
    (hE : E ≤ (3 * (a : ℝ) + (S : ℝ) + 2 * (η : ℝ)) / ((l : ℝ) - 1) + 3 * lam l (h + η))
    (he₂ : e₂ ≤ (b : ℝ) / ((l : ℝ) * ((l : ℝ) - 1)) + E + 2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η)
      + 2 * (S : ℝ) + 5 + lam l (h + η)) :
    s₁ + 2 * Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig l h η + e₂ + (S : ℝ) + E + Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.sig₂ l (h + η) + t ≤
      eBd 32 4 10 (24 + t) l (h + η) S η := by
  have h1 := Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ramified_coefficient_chain_bounds.2.1 l hl h η S b a s₁ E e₂ hb ha hs₁ hE he₂
  have h2 := one_le_lam l (h + η) (by omega)
  have h3 : t ≤ t * lam l (h + η) := le_mul_of_one_le_right ht h2
  unfold eBd
  rw [← lam_eq] at h1
  linarith
end Formalism.MainNotions.RamifiedCoefficientChains
