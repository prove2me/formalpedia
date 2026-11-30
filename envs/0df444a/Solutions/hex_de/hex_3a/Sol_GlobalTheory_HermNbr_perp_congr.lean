-- Prove2me | solution 1 for GlobalTheory.HermNbr.perp_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:26:21.925801+00:00
-- url     : https://prove2.me/submissions/b6ba1c3f-50b4-4cfe-990c-6fc7bb2131f3

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Theorems.hex_eb.hex_e4.Thm_GlobalTheory_HermNbr_hf_sub_left
import Theorems.hex_19.hex_57.Thm_GlobalTheory_HermNbr_mem_perp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution {cK : K ≃+* K} {J : Matrix (Fin r) (Fin r) K} {L : Submodule O (Fin r → K)}
    (hSD : IsSD cK J L) {v v0 : Fin r → K} (h : v - v0 ∈ L) :
    perp cK J L v = perp cK J L v0 := by
  ext x
  rw [mem_perp, mem_perp]
  constructor
  · rintro ⟨hx, h1⟩
    refine ⟨hx, ?_⟩
    have h2 := (hSD _).1 h x hx
    rw [hf_sub_left] at h2
    have := sub_mem h1 h2
    simpa using this
  · rintro ⟨hx, h1⟩
    refine ⟨hx, ?_⟩
    have h2 := (hSD _).1 h x hx
    rw [hf_sub_left] at h2
    have := add_mem h1 h2
    simpa using this
end GlobalTheory.HermNbr
