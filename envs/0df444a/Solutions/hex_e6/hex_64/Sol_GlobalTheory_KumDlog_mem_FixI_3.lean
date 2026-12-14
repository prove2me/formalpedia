-- Prove2me | solution 3 for GlobalTheory.KumDlog.mem_FixI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:27.175147+00:00
-- url     : https://prove2.me/submissions/38517fb9-21e4-4f98-8178-ee7eb2d0db1d

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
theorem solution {G : Subgroup (Gal p Ω)} {x : Ω} :
    x ∈ FixI G ↔ IsInt p x ∧ ∀ g ∈ G, g x = x := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
