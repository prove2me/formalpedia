-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.int_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:00:38.360967+00:00
-- url     : https://prove2.me/submissions/f5957408-8ac1-41fe-84db-226867ae6235

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
import Theorems.hex_10.hex_27.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_mkO_inj
import Theorems.hex_fa.hex_2e.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_mkO_mul
import Theorems.hex_10.hex_c4.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_repr_O

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
theorem _root_.solution (d : ℕ) (hd : Squarefree d) (hdm : d + 1 = 4 * m) {a b : ℤ}
    (h : mkO m a 0 ∣ mkO m b 0) : a ∣ b := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨x, y, rfl⟩ := repr_O m d hd hdm γ
  rw [mkO_mul] at hγ
  obtain ⟨h1, -⟩ := mkO_inj m hγ
  exact ⟨x, by rw [h1]; ring⟩
end PI.GoodTwo.AlgebraicValuationTrichotomy
