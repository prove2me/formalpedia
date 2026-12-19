-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LR.resInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T07:01:00.813289+00:00
-- url     : https://prove2.me/submissions/2d73545c-2895-45d5-bc84-f1ce953074b4

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
import Theorems.hex_26.hex_8c.Thm_Formalism_CohomologicalDescent_LR_real_irreducible
import Theorems.hex_a7.hex_95.Thm_Formalism_CohomologicalDescent_LR_res_hw
import Theorems.hex_c5.hex_0a.Thm_Formalism_CohomologicalDescent_LR_res_rowDiv
import Theorems.hex_b1.hex_57.Thm_Formalism_CohomologicalDescent_LR_rowDiv_one
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2) (hb : ∀ b, lam2 b ≤ w)
    (z : VQ p q w lam2) (hz : z ∈ W0 p q w lam2)
    (h0 : res ℚ p q (z : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) = 0) : z = 0 := by
  let Z : Submodule ℚ (VQ p q w lam2) :=
    W0 p q w lam2 ⊓ LinearMap.ker ((res ℚ p q).toLinearMap.comp
      (dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype)
  have hst : ∀ b b' : Fin q, ∀ u ∈ Z, EV p q w lam2 (Sum.inr b) (Sum.inr b') u ∈ Z := by
    rintro b b' u ⟨huW, huk⟩
    have huk' : res ℚ p q (u : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) = 0 := huk
    refine ⟨w_zero_stable_right_block p q w lam2 b b' u huW, ?_⟩
    show res ℚ p q ((EV p q w lam2 (Sum.inr b) (Sum.inr b') u : VQ p q w lam2) :
      MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) = 0
    rw [EV_coe]
    show res ℚ p q (der (p + q) (p + q) (Fin.natAdd p b) (Fin.natAdd p b') u) = 0
    rw [← rowDiv_one, res_rowDiv, huk']
    simp [rowDiv]
  by_contra hne
  have hZ : Z ≠ ⊥ := by
    intro hb0
    have : z ∈ Z := ⟨hz, h0⟩
    rw [hb0, Submodule.mem_bot] at this
    exact hne this
  have hh := real_irreducible p q w lam2 ha hb Z inf_le_left hst hZ (hwV p q w lam2 ha hb) rfl
  have : res ℚ p q (hw ℚ le_rfl (LD.blockWt p q w lam2)) = 0 := hh.2
  rw [res_hw p q w lam2 ha hb] at this
  exact hwNe ℚ q q le_rfl lam2 this
end Formalism.CohomologicalDescent.LR
