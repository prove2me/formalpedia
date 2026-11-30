-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_adjoin_chart_eq_c63f4fa08934
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:02.796254+00:00
-- url     : https://prove2.me/submissions/64971f68-889f-4e02-bd1c-3e875e554b31

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} {l : Fin (D + 1) → Ω} (hl : ∀ k, l k ≠ 0)
    (k : Fin (D + 1)) :
    Algebra.adjoin ℚ (Set.range fun i : {i // i ≠ k} => l i / l k) =
      Algebra.adjoin ℚ (Set.range fun i => l i / l k) := by
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  · rintro _ ⟨i, rfl⟩
    by_cases h : i = k
    · subst h
      show l i / l i ∈ _
      rw [div_self (hl i)]
      exact one_mem _
    · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
