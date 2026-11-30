-- Prove2me | solution 1 for GroundTheory.ProfCoh.Supernatural.ofNat_dvd_ofNat
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:14:56.010805+00:00
-- url     : https://prove2.me/submissions/5e30177d-fd2a-423a-9b41-92a6654a3a0b

import Mathlib
import Definitions.hex_9f.hex_8c.Def_GroundTheory_ProfiniteCohomology_Supernatural
import Theorems.hex_d1.hex_ba.Thm_GroundTheory_ProfCoh_Supernatural_le_def
import Theorems.hex_00.hex_a5.Thm_GroundTheory_ProfCoh_Supernatural_dvd_iff_le
import Theorems.hex_9e.hex_0b.Thm_GroundTheory_ProfCoh_Supernatural_exp_ofNat
import Theorems.hex_21.hex_5c.Thm_GroundTheory_ProfCoh_Supernatural_ofNat_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.Supernatural.exp_ofNat
attribute [local simp] GroundTheory.ProfCoh.Supernatural.ofNat_one

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.ProfCoh.Supernatural
namespace GroundTheory.ProfCoh.Supernatural
theorem _root_.solution {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : ofNat m ∣ ofNat n ↔ m ∣ n := by
  rw [dvd_iff_le, le_def, ← Nat.factorization_le_iff_dvd hm hn, Finsupp.le_def]
  constructor
  · intro h q
    by_cases hq : q.Prime
    · have h' : ((m.factorization q : ℕ) : ℕ∞) ≤ n.factorization q := h ⟨q, hq⟩
      exact_mod_cast h'
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  · intro h p
    show ((m.factorization p : ℕ) : ℕ∞) ≤ n.factorization p
    exact_mod_cast h p
end GroundTheory.ProfCoh.Supernatural
