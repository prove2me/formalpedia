-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.dz_add_vector_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:23:55.446036+00:00
-- url     : https://prove2.me/submissions/a6cde46a-398d-4236-b0fb-f36e99dc00a3

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar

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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (f : Pt E g → ℂ) (P v w : Pt E g) : d10 f P (v + w) = d10 f P v + d10 f P w := by
  simp only [d10, map_add, smul_add, smul_eq_mul]; ring
end GlobalTheory.TorsionForm.Pullback
