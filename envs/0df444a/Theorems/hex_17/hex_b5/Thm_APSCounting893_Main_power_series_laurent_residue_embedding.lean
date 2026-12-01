-- Prove2me | Theorems.hex_17.hex_b5.Thm_APSCounting893_Main_power_series_laurent_residue_embedding
-- name    : APSCounting893.Main.power_series_laurent_residue_embedding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:52:01.201952+00:00
-- url     : https://prove2.me/theorems/17b52898-acc6-5a39-9f2e-0f4eb15235f2
-- title:
--   Canonical power-series inclusion into the algebraic Laurent valuation ring
-- statement:
--   Fix a field $K$ and the specified extended $t$-adic valuation and residue data on the actual algebraic Laurent closure $E=\overline{K((t))}$.
--
--   There is an injective ring homomorphism
--   $$
--   \iota:K[[t]]\longrightarrow\mathcal O_E
--   $$
--   whose underlying map is the canonical power-series inclusion into $K((t))$ followed by the algebraic-closure embedding. It satisfies
--   $$
--   \operatorname{res}(\iota(P))=P(0),\qquad
--   \iota|_K=\text{the specified coefficient lift},\qquad
--   \iota(t)=\text{the actual Laurent parameter}.
--   $$
--
--   This supplies the complete parameter-ring map used in valuation-ring lifting through the special fiber. It uses the actual algebraic Laurent field and holds in arbitrary characteristic.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 4.2, Lemma 4.4 and Proposition 4.5, printed pp. 17–18, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This isolates the canonical complete parameter-ring inclusion and its constant-term residue, used by the valuation specialization argument.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.power_series_laurent_residue_embedding (K:Type) [Field K] (D:LaurentValuationData K) :
    ∃iota:PowerSeries K →+* D.ring,Function.Injective iota ∧
      (∀p:PowerSeries K,(iota p).val=
        algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.ofPowerSeries ℤ K p)) ∧
      (∀p:PowerSeries K,D.residue (iota p)=p.constantCoeff) ∧
      iota.comp PowerSeries.C=D.coefficient ∧ iota PowerSeries.X=D.parameter := by sorry
