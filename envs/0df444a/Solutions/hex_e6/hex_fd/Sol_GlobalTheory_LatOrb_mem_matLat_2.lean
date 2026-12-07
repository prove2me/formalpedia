-- Prove2me | solution 2 for GlobalTheory.LatOrb.mem_matLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:48:51.139824+00:00
-- url     : https://prove2.me/submissions/1c05f49a-0083-437b-9dd2-79e8868967bf

import Mathlib
import Definitions.hex_ea.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMatLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatOrb
open Polynomial Matrix
variable (O : Type) {K : Type} [CommRing O] [Field K] [Algebra O K]
variable {O}
theorem solution {n : ℕ} (g : Matrix (Fin n) (Fin n) K) (M : Submodule O (Fin n → K))
    (v : Fin n → K) : v ∈ matLat O g M ↔ ∃ u ∈ M, g *ᵥ u = v := by 
  exact Iff.rfl
