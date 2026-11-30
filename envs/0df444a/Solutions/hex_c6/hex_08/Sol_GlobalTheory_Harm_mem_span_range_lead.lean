-- Prove2me | solution 1 for GlobalTheory.Harm.mem_span_range_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:01:49.448514+00:00
-- url     : https://prove2.me/submissions/edccb809-c75d-418e-a642-3816732b120c

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T κ : Type*} {p q : ℕ} [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module R M] {m : ℕ} {v w : Fin m → M}
    (h : ∀ b, v b ∈ Submodule.span R (w '' Set.Iic b)) (i : Fin m) (b : Fin (i.val + 1)) :
    v (lead i b) ∈ Submodule.span R (Set.range fun a => w (lead i a)) := by
  refine Submodule.span_mono ?_ (h _)
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨⟨a.val, lt_of_le_of_lt (Fin.le_def.mp ha) b.isLt⟩, rfl⟩
end GlobalTheory.Harm
