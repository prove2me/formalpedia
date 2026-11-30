-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IdemLift.eq_of_isNilpotent_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:29:12.94857+00:00
-- url     : https://prove2.me/submissions/2189025e-c609-4f1b-bbe4-01cfa9a191d6

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftIdempotentAdicComplete
import Theorems.hex_46.hex_4f.Thm_GlobalTheory_CompanionTheory_IdemLift_sub_pow_three_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemLift
namespace GlobalTheory.CompanionTheory.IdemLift
theorem _root_.solution {R : Type*} [CommRing R] {a b : R}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) (h : IsNilpotent (a - b)) : a = b := by
  obtain ⟨n, hn⟩ := h
  have h3 := sub_pow_three_eq ha hb
  have hpow : ∀ m : ℕ, (a - b) ^ (2 * m + 1) = a - b := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc (a - b) ^ (2 * (m + 1) + 1) = (a - b) ^ (2 * m + 1) * (a - b) ^ 2 := by ring
        _ = (a - b) ^ 3 := by rw [ih]; ring
        _ = a - b := h3
  have h0 : a - b = 0 := by
    rw [← hpow n, show 2 * n + 1 = n + (n + 1) by ring, pow_add, hn, zero_mul]
  exact sub_eq_zero.1 h0
end GlobalTheory.CompanionTheory.IdemLift
