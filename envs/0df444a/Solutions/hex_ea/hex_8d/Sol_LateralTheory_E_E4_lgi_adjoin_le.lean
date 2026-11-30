-- Prove2me | solution 1 for LateralTheory.E.E4.lgi_adjoin_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:27.59726+00:00
-- url     : https://prove2.me/submissions/7d0fc6ee-6f63-4940-b33b-25c343799da8

import Mathlib
import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution {k L : Type} [Field k] [Field L] [Algebra k L] (s c : L) (hc : c ∈ Algebra.adjoin k {s})
    (hc0 : c ≠ 0) : Algebra.adjoin k {s, c⁻¹} ≤ lgiDen (Algebra.adjoin k {s}) c hc := by
  rw [Algebra.adjoin_le_iff]
  rintro y (rfl | rfl)
  · exact ⟨0, by simpa using Algebra.subset_adjoin rfl⟩
  · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hc0]; exact Subalgebra.one_mem _⟩
end LateralTheory.E.E4
