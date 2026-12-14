-- Prove2me | Theorems.hex_1e.hex_6a.Thm_NoLowDegTest_lemma_5_11
-- name    : NoLowDegTest.lemma_5_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:00.345112+00:00
-- url     : https://prove2.me/theorems/1e6ab2e7-5873-5411-b231-e7eb12b15a55
-- title:
--   Lemma 5.11 — $E_q(m,d)e=E_q(m,d)e'\iff e\sim_de'$
-- statement:
--   Let $q$ be prime and $m,d\in\mathbb N$. For error patterns $e,e'\in\mathbb F_q^{q^m}$, $E_q(m,d)e=E_q(m,d)e'\iff e\sim_de'$.
--
--   Differences from the source: none.
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 5.11, p. 28

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 5.11, arXiv:2608.00265v1, p. 28: for error patterns `e, e′ ∈ F_q^{q^m}`,
`E_q(m,d) e = E_q(m,d) e′ ⟺ e ∼_d e′`. -/
theorem lemma_5_11 {m q : ℕ} [Fact q.Prime] (d : ℕ) (e e' : (Fin m → ZMod q) → ZMod q) :
    EMat m q d *ᵥ e = EMat m q d *ᵥ e' ↔ simD m q d e e' := by sorry

end NoLowDegTest
