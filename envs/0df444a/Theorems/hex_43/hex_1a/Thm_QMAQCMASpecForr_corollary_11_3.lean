-- Prove2me | Theorems.hex_43.hex_1a.Thm_QMAQCMASpecForr_corollary_11_3
-- name    : QMAQCMASpecForr.corollary_11_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:50:12.058406+00:00
-- url     : https://prove2.me/theorems/431adb7a-f000-5825-a3d5-e68110c0b1be
-- title:
--   Corollary 11.3 (corrected: the right side queries the complement of U; Strong includes y = 0^n) (p. 53): the Kraus-operator oracle 𝒪
-- statement:
--   With $E^{(y)}_0=\sum_S(1-e^{-\kappa\gamma^{(S)}_y})|\mathrm{tt}_S\rangle\langle\mathrm{tt}_S|$, $E^{(y)}_1=\sum_S\sqrt{e^{-\kappa\gamma^{(S)}_y}(2-e^{-\kappa\gamma^{(S)}_y})}|\mathrm{tt}_S\rangle\langle\mathrm{tt}_S|$ (91) and $\mathcal O=\sum_{y,b}|b,y\rangle\langle b,y|\otimes(\tilde Z_{U_y}\otimes E^{(y)}_0+\tilde X_{U_y}\otimes E^{(y)}_1)^b$ (92): for every query algorithm $\mathcal A$ querying $U$, $\mathrm{Tr}_{US}[\mathcal A^{\mathcal O}(|0,\mathrm{init}\rangle\langle0,\mathrm{init}|)]=\mathbb E_{(S,U)\sim\mathsf{Strong}}[\mathcal A^{U^c}(|0\rangle\langle0|)]$ (93 prints $\mathcal A^U$; see Lemma 11.2).
--
--   Differences from the source:
--   - correction: E_{S,U}[A^U(|0><0|)] (93) → E_{(S,U) ~ Strong}[A^{U^c}(|0><0|)]; reason: the same evidence as Lemma 11.2: for large gamma_y, E_0 -> 1 and O acts as Z~ on |⊥>, i.e. phase +1 (y not in U), while Strong puts y in U with probability -> 1; counterexample n = 1, l = 1 as in Lemma 11.2
--   - correction: Definition 7.2(b): each y in {0,1}^n \ {0^n} is added to U with probability 1 - (1/2)e^{-kappa gamma_y} → every y including 0^n (probability 1 - (1/2)e^{-kappa l} at y = 0^n); reason: evidence: the remark after Definition 7.2 (p. 32) gives 0^n the probability 1 - e^{kappa l}/2 (sign typo); the proof of Claim 7.8 uses E_U[Pi_U] = Diag(1 - (1/2)e^{-kappa gamma_y}) over all y (p. 35); the purification (86) ranges over all y (p. 52). Under the literal (b), Claim 7.8 fails at kappa = 0 (A^S = id/2 > M^S = id/2 - |+^n><+^n|/2) and Lemma 11.2 fails for a query at 0^n
--   - encoding: 'for all query algorithms A' → U-only QAlg (arbitrary unitaries, every oracle gate to U) started from |0>; reason: the corollary concerns algorithms querying U
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
--   - encoding: sum over multisets S of size l → sum over l-tuples weighted by prod_x l_x!/l!; reason: a multiset with multiplicities l_x has exactly l!/prod_x l_x! orderings
-- source:
--   arXiv:2511.09551v2, Corollary 11.3, p. 53

import Mathlib
import Definitions.hex_46.hex_60.Def_QMAQCMASpecForr_Compressed

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Corollary 11.3 (corrected: the right side queries the complement of `U`)**
(arXiv:2511.09551v2, p. 53). With the Kraus operators `E^{(y)}_0, E^{(y)}_1` (91) and the oracle
`𝒪 = ∑_{y,b} |b, y⟩⟨b, y|_A ⊗ (Z̃_{U_y} ⊗ E^{(y)}_0 + X̃_{U_y} ⊗ E^{(y)}_1)^b` (92),
`Tr_{US}[𝒜^𝒪(|0, init⟩⟨0, init|)] = 𝔼_{(S,U) ∼ Strong}[𝒜^{U^c}(|0⟩⟨0|)]` (93). -/
theorem corollary_11_3 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Type) [Fintype W]
    [DecidableEq W] [Inhabited W] (A : QAlg n W) (hA : ∀ k, A.toU k = true) :
    purifiedOutput (ℓ := ℓ) A oracleO = strongAvgOutput ℓ A (fun U y => decide (y ∉ U)) := by sorry

end QMAQCMASpecForr
