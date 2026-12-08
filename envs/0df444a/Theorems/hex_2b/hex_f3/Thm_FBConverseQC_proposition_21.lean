-- Prove2me | Theorems.hex_2b.hex_f3.Thm_FBConverseQC_proposition_21
-- name    : FBConverseQC.proposition_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:06.553484+00:00
-- url     : https://prove2.me/theorems/2bf3f1bb-a1e5-526c-9e2d-aef0d06b8cda
-- title:
--   Proposition 21 (Meta-converse) (corrected: $\mathbf T^\Omega(\tilde A{:}B)$): $\beta^{\Omega}_{\epsilon_0}(\mathcal E^{(0)}\rho_{\tilde AA}\|\mathcal E^{(1)}\rho_{\tilde AA})\le1-\epsilon_1$
-- statement:
--   Let $Z$ be an entanglement-assisted code which with source $S$ induces the average input $\rho_A$ and has success probability $\Pr(\hat W=W|\mathcal E^{(i)},Z,S)=1-\epsilon_i$ with channels $\mathcal E^{(i)}$, $i\in\{0,1\}$ (70). Then:
--   (a) every $T_{\tilde AB}$ satisfying (52) for all channels (e.g. the test of Proposition 20) has $\mathrm{Tr}\,T\mathcal E^{(1)}\rho_{\tilde AA}=1-\epsilon_1$ and $\mathrm{Tr}\,T\mathcal E^{(0)}\rho_{\tilde AA}=1-\epsilon_0$ (71)-(72);
--   (b) $\beta^{\mathbf{ALL}}_{\epsilon_0}(\mathcal E^{(0)}\rho_{\tilde AA}\|\mathcal E^{(1)}\rho_{\tilde AA})\le1-\epsilon_1$ (73);
--   (c) for every class $\Omega$: if some test satisfying (52) for all channels lies in $\mathbf T^\Omega(\tilde A{:}B)$, then $\beta^{\Omega}_{\epsilon_0}(\mathcal E^{(0)}\rho_{\tilde AA}\|\mathcal E^{(1)}\rho_{\tilde AA})\le1-\epsilon_1$ (74).
--
--   Differences from the source:
--   - correction: T^Ω(A : B) in "guaranteed to belong to some class of tests T^Ω(A : B)" → testSet Ω a b, i.e. T^Ω(Ã : B); reason: typo: the test T_ÃB acts on ÃB (Proposition 20, Eq. (52)); the same sentence two paragraphs later writes T^Ω(Ã : B) (p. 8, before (75)); no case is excluded
--   - reading: "if constraints on the code Z mean that T_ÃB is guaranteed to belong to some class of tests" → (∃ T ∈ T^Ω(Ã:B) satisfying (52) for all E) → (74); reason: the guarantee is a property of the test of Proposition 20; any test with (52) gives (74), which covers the printed case
--   - reading: "the test constructed from (Z, S) as in Proposition 20" → every T with (52) for all channels (clause (a)); reason: (71)-(72) use only (52); the constructed test is one such T
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Proposition 21 (Meta-converse), p. 8

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_8d.hex_8a.Def_FBConverseQC_Codes

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Proposition 21 (Meta-converse), p. 8, Eqs. (70)-(74): let `Z` be an
entanglement-assisted code which with source `S` induces the average input `ρ_A` and has success
probability `1 − ϵ_i` with channel `E(i)`, `i ∈ {0, 1}`. For the test `T_{ÃB}` of Proposition 20
(any test satisfying (52) for all channels), `Tr T E(1) ρ_{ÃA} = 1 − ϵ_1` and
`Tr T E(0) ρ_{ÃA} = 1 − ϵ_0`; therefore `β^ALL_{ϵ_0}(E(0) ρ_{ÃA} ‖ E(1) ρ_{ÃA}) ≤ 1 − ϵ_1`, and if such a
test belongs to `T^Ω(Ã:B)`, then `β^Ω_{ϵ_0}(E(0) ρ_{ÃA} ‖ E(1) ρ_{ÃA}) ≤ 1 − ϵ_1`. -/
theorem proposition_21 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (M : ℕ) (ae be : Type) [Fintype ae] [DecidableEq ae]
    [Fintype be] [DecidableEq be] (C : EACode a b ae be M) (S : Fin M → ℝ) (hS : IsSource S)
    (ρ : Matrix a a ℂ) (hρ : C.avgInput S = ρ) (E0 E1 : QMap a b) (hE0 : IsCPTP E0)
    (hE1 : IsCPTP E1) (ϵ0 ϵ1 : ℝ) (h0 : C.successProb E0 S = 1 - ϵ0)
    (h1 : C.successProb E1 S = 1 - ϵ1) :
    (∀ T : Matrix (a × b) (a × b) ℂ,
        (∀ E : QMap a b, IsCPTP E → C.successProb E S = (T * idTensor a E (purif ρ)).trace.re) →
        (T * idTensor a E1 (purif ρ)).trace.re = 1 - ϵ1 ∧
          (T * idTensor a E0 (purif ρ)).trace.re = 1 - ϵ0) ∧
    betaALL ϵ0 (idTensor a E0 (purif ρ)) (idTensor a E1 (purif ρ)) ≤ 1 - ϵ1 ∧
    (∀ Ω : OpClass, (∃ T ∈ testSet Ω a b, ∀ E : QMap a b, IsCPTP E →
        C.successProb E S = (T * idTensor a E (purif ρ)).trace.re) →
        betaOmega Ω ϵ0 (idTensor a E0 (purif ρ)) (idTensor a E1 (purif ρ)) ≤ ((1 - ϵ1 : ℝ) : EReal)) := by sorry

end FBConverseQC
