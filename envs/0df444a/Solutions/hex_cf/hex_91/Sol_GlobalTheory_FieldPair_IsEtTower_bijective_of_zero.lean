-- Prove2me | solution 1 for GlobalTheory.FieldPair.IsEtTower.bijective_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:07:44.086533+00:00
-- url     : https://prove2.me/submissions/27547b13-4616-4f4d-8c3e-bd1a14ebad90

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_2e.hex_9c.Thm_GlobalTheory_FieldPair_IsEtTower_ker_eq_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace GlobalTheory.FieldPair
namespace IsEtTower
theorem _root_.solution {cK : k →+* K} {R : Subring K} {cL : k →+* L} {T : Subring L}
    {ι : R →+* T} {ψ : T →+* R} {τ : Fin 0 → T} (h : IsEtTower cK R cL T ι ψ τ) :
    Function.Bijective ψ := by
  refine ⟨(RingHom.injective_iff_ker_eq_bot ψ).2 ?_, fun a => ⟨ι a, h.retr a⟩⟩
  rw [h.ker_eq_span, Set.range_eq_empty, Ideal.span_empty]
end IsEtTower
end GlobalTheory.FieldPair
