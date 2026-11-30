-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.mu_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:59:56.951612+00:00
-- url     : https://prove2.me/submissions/1074898c-8eff-4ebe-8822-bc5f5fe4bde4

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_87.hex_94.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_w_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : Std p n' k1 t m c r TT a b lam0 w) {j l i : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j) (h3 : j ≤ m)
    (hi : i ≤ t) :
    muZ t w j ≤ (∑ s ∈ univ.filter (fun s : Fin n' => ¬ IsOddPos s), w l s -
      ∑ s ∈ univ.filter (fun s : Fin n' => IsOddPos s), w l s) + ((n' / 2 : ℕ) : ℤ) * ((t : ℤ) - 2 * i) := by
  unfold muZ
  have h1' : ∑ s ∈ univ.filter (fun s : Fin n' => ¬ IsOddPos s), w 1 s ≤
      ∑ s ∈ univ.filter (fun s : Fin n' => ¬ IsOddPos s), w l s :=
    Finset.sum_le_sum fun s _ => w_le h s (le_refl 1) h1 (by omega)
  have h2' : ∑ s ∈ univ.filter (fun s : Fin n' => IsOddPos s), w l s ≤
      ∑ s ∈ univ.filter (fun s : Fin n' => IsOddPos s), w j s :=
    Finset.sum_le_sum fun s _ => w_le h s h1 h2 h3
  have h4 : ((n' / 2 : ℕ) : ℤ) * i ≤ ((n' / 2 : ℕ) : ℤ) * t :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
  linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
