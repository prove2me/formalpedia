-- Prove2me | Theorems.hex_20.hex_63.Thm_YardMAC_Degradable_property_3_4_maxent
-- name    : YardMAC.Degradable.property_3_4_maxent
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:50.037145+00:00
-- url     : https://prove2.me/theorems/2063ef18-67c1-5743-8b1c-2d3a8c09ee26
-- title:
--   Property (§3.4) — $I_c(A\rangle B)_\Phi=\log k$ for a maximally entangled state
-- statement:
--   Let $k\ge1$ and let $|\Phi\rangle_{AB}=\frac1{\sqrt k}\sum_{i=1}^k|i\rangle_A|i\rangle_B$ be the maximally entangled state of two $k$-level systems. Then
--   $$I_c(A\rangle B)_\Phi=H(B)_\Phi-H(AB)_\Phi=\log_2k.$$
--
--   Differences from the source:
--   - encoding: |Φ⟩_AB on two k-level systems, k implicit → A = B = Fin k with 0 < k; reason: |Φ⟩ is a state only for k ≥ 1; for k = 0 there is no system
-- source:
--   arXiv:quant-ph/0506050v1, Property (§3.4, maximally entangled state), p. 47

import Mathlib
import Definitions.hex_db.hex_26.Def_YardMAC_Degradable_Dephasing

noncomputable section

namespace YardMAC.Degradable

/-- Property (§3.4, maximally entangled state), p. 47–48 (PDF 56–57). For the maximally
entangled state `|Φ⟩_{AB} = k^{-1/2} ∑_{i=1}^k |i⟩_A|i⟩_B` (`k ≥ 1`):
`I_c(A⟩B)_Φ = log₂ k`. -/
theorem property_3_4_maxent (k : ℕ) (hk : 0 < k) :
    coherentInfo (pureState (maxEntangledVec k)) = Real.logb 2 k := by sorry

end YardMAC.Degradable
