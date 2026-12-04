-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P26.normalized_isometricRealization
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T19:23:53.889408+00:00
-- url     : https://prove2.me/submissions/8443f7da-743f-4ce6-b7dc-5addb2ca5162

import Definitions.hex_71.hex_94.Def_QAlgorithms_Papers_Independent_Dependency50_P26
import Theorems.hex_0b.hex_ec.Thm_QAlgorithms_Papers_Independent_Dependency50_P26_deterministic_memoryChannel
import Theorems.hex_2a.hex_34.Thm_QAlgorithms_Papers_Independent_Dependency50_P26_deterministic_iff_normalized
open QAlgorithms.Papers.Independent.Dependency50.P26
noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open QAlgorithms

attribute [local instance] Classical.decEq Classical.propDecidable


/-- PDF p.7, Theorem 3 and Fig.3: preserve the isometric realization proved in the source. -/
theorem solution (s : Signature) (n : ℕ) (hn : 0 < n)
    (R : Matrix (Basis s n) (Basis s n) ℂ) (hR : Normalized s n R) :
    ∃ net : IsometricNetwork s, net.choi n = R := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n.pred, (Nat.succ_pred_eq_of_pos hn).symm⟩
  exact deterministic_memoryChannel s (k + 1) (Nat.succ_pos k) R
    ((deterministic_iff_normalized s (k + 1) (Nat.succ_pos k) R hR.1).2 hR)
