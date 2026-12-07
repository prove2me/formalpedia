-- Prove2me | solution 2 for GlobalTheory.KumDlog.mem_FixI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:57.48701+00:00
-- url     : https://prove2.me/submissions/3332cda8-cfaf-4409-a3d6-3802fd9cb0de

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
  exact Iff.rfl
