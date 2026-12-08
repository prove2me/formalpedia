-- Prove2me | Theorems.hex_39.hex_08.Thm_AntiSymCheap_theorem_14
-- name    : AntiSymCheap.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:18.83283+00:00
-- url     : https://prove2.me/theorems/39087fda-19b6-559b-887a-cfcb860c3f54
-- title:
--   Theorem 14: weak Schur sampling by repeated anti-symmetrization, with $2n\lceil nd\log(2nd/\delta)\rceil$ controlled-SWAPs and T-count $O(n^2d\log d\log^2(nd/\delta))$
-- statement:
--   Let $d,n\ge1$, $W$ admissible and $\delta\in(0,1]$.
--   1. For every state $\rho$ on $(\mathbb C^d)^{\otimes n}$, Algorithm 4 returns $\lambda$ with a distribution $p$ such that $\sum_{\lambda\vdash n}|p_\lambda-\operatorname{Tr}[\Pi_\lambda\rho]|\le\delta$ (Eq. (73)).
--   2. In every run it uses at most $2n\lceil nd\log(2nd/\delta)\rceil$ controlled-SWAP operations.
--   3. T-count: there is an absolute $C>0$ such that for all $d,n\ge1$ and $\delta\in(0,1]$, some Clifford+T implementation with the same accuracy guarantee uses at most $C\,n^2d\log(d)\log^2(nd/\delta)$ T gates on every branch.
--
--   Differences from the source:
--   - encoding: registers as sets of qudits that move between registers → a classical-quantum state on the fixed n-qudit space indexed by the content S of the anti-symmetric register; the outcome-k output is the reduced state of the register qudits in increasing order; reason: the algorithms only relabel qudits; the returned state is anti-symmetric, so P_σ X P_σ† = X and the order of the register does not change it
--   - reading: Algorithm 1 step 1: "Let W be any unitary preparing the uniform superposition" → the algorithms take a family W of such unitaries (IsPrepFamily W) and the statement holds for every such family; reason: the paper leaves W free; the guarantee is claimed for every choice
--   - reading: d, n (not quantified) → d ≥ 1, n ≥ 1; reason: standing assumption: qudits ℂ^d with d ≥ 1, and at least one input qudit
--   - reading: "an accuracy parameter δ" → δ ∈ (0, 1]; reason: the paper gives no range; for δ ≥ 2nd the round count log(2nd/δ) is not positive
--   - reading: log in ⌈nd log(d/ϵ)⌉ and 2n⌈nd log(2nd/δ)⌉ (base not stated) → natural logarithm; reason: the paper fixes no base; the bound changes with the base, so one base is fixed
--   - encoding: Algorithm 3 called "with parameter ϵ = δ/2n" on the unsampled register → Algorithm 3 with ϵ = δ/(2n) and its own number of qudits |U| as its n: ⌈|U| d log(2nd/δ)⌉ repetitions; reason: Algorithm 3's n is the size of its input; Eq. (77) bounds it by the original n
--   - encoding: Σ over all λ ⊢ n of |p_λ − Tr[Π_λρ]| → Σ over λ ⊢_d n (the published Partition d n) of |p_λ − Tr[Π_λρ]| plus Σ over the partitions of n with more than d rows of |p_λ|; reason: for more than d rows Π_λ = 0 on (ℂ^d)^{⊗n}, so these are the same terms; every partition of n is counted, in the algorithm clause and in the Clifford+T clause
--   - reading: "It requires at most 2n⌈nd log(2nd/δ)⌉ controlled-SWAP operations" → schurCswapCount d n δ ≤ 2n⌈nd log(2nd/δ)⌉: the worst case over all runs (all random choices and outcomes), counting each controlled −P_{(i,k+1)} of U_A in step 2 and again in the correction of step 6 of Algorithm 1; reason: the count of Eq. (77): at most 2k per call of Algorithm 1
--   - reading: "has T-count O(n²d log(d) log²(nd/δ))" → ∃ absolute C > 0 such that for all d, n ≥ 1 and δ ∈ (0, 1] some adaptive Clifford+T circuit (qudits in ⌈log₂ d⌉ qubits, ancillas |0⟩, final ancilla measurement decoded classically) meets the same accuracy guarantee with the same δ and has at most C n² d log(d) log²(nd/δ) T gates on every branch; weight leaving the code space counts as error; reason: the O(·) bound read with every parameter quantified; the paper's rotation-synthesis error (Eq. (78)) is absorbed into the constant
-- source:
--   arXiv:2610.06737v1, Theorem 14, p. 21

import Mathlib
import Definitions.hex_2d.hex_97.Def_AntiSymCheap_CliffordT

/-!
# Theorem 14

arXiv:2610.06737v1, Theorem 14, p. 21 (Algorithm 4, p. 21; proof p. 22).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Theorem 14 (p. 21): Algorithm 4 is correct — for every `d, n ≥ 1`, every admissible `W`,
every accuracy `δ ∈ (0, 1]` and every `n`-qudit state `ρ`, its output distribution satisfies
`Σ_{λ ⊢ n} |p_λ − Tr[Π_λ ρ]| ≤ δ` (Eq. (73)); every run uses at most
`2n⌈nd log(2nd/δ)⌉` controlled-SWAP operations; and it has T-count
`O(n² d log(d) log²(nd/δ))`: there is an absolute `C > 0` such that for all `d, n ≥ 1` and
`δ ∈ (0, 1]` some Clifford+T implementation with the same accuracy uses at most
`C n² d log(d) log²(nd/δ)` T gates on every branch. -/
theorem theorem_14 :
    (∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ W : PrepFamily, IsPrepFamily W → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      IsWeakSchurSampler d n δ (fun ρ L => alg4Prob d W δ ρ L)) ∧
    (∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (schurCswapCount d n δ : ℝ) ≤ 2 * n * ⌈(n : ℝ) * d * Real.log (2 * n * d / δ)⌉₊) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (a : ℕ) (A : ConstOverheadCompile.Main.AdaptiveCircuit
          ConstOverheadCompile.Main.Supplement.CliffordTS (n * qubitsPerQudit d + a))
        (lab : Qubits a → List ℕ),
        IsCliffordTWeakSchur d n δ A lab ∧ (tCount A : ℝ) ≤ tBound C d n δ) := by sorry

end AntiSymCheap
