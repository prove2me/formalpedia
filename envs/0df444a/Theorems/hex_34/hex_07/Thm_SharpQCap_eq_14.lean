-- Prove2me | Theorems.hex_34.hex_07.Thm_SharpQCap_eq_14
-- name    : SharpQCap.eq_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:17.532622+00:00
-- url     : https://prove2.me/theorems/34074144-a040-582e-9595-f27bb557a32c
-- title:
--   Eq. (14) — $Q(\mathcal N)\le Q^\dagger(\mathcal N)\le Q_{\exp}^{(\dagger)}(\mathcal N)$
-- statement:
--   For every finite-dimensional channel $\mathcal N:A'\to B$,
--   $$Q(\mathcal N)\le Q^\dagger(\mathcal N)\le Q_{\exp}^{(\dagger)}(\mathcal N),$$
--   with $Q$, $Q^\dagger$ and $Q_{\exp}^{(\dagger)}$ the operational capacities of Eqs. (12)–(13), defined over sequences of standard entanglement-generation codes.
--
--   Differences from the source:
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
--   - encoding: one (n, M_n) code for each n ≥ 1 → a code for every n : ℕ (n = 0 included); reason: lim inf, lim sup and 'for all large n' ignore finitely many terms
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Eq. (14), p. 4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Eq. (14), p. 4:
"By construction `Q(N) ≤ Q†(N) ≤ Q_exp(†)(N)` (14), and an exponential strong converse at the
capacity forces equality throughout."
-/

namespace SharpQCap

open WildeQIT

/-- **Eq. (14).** For every finite-dimensional channel `N`, `Q(N) ≤ Q†(N) ≤ Q_exp(†)(N)`. -/
theorem eq_14 {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) : Qcap N ≤ Qdag N ∧ Qdag N ≤ Qexp N := by sorry

end SharpQCap
