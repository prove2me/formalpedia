-- Prove2me | Theorems.hex_02.hex_4c.Thm_PPADSIS_SubexpSIS_lemma_7_8_rat
-- name    : PPADSIS.SubexpSIS.lemma_7_8_rat
-- status  : Proved
-- author  : @arka
-- created : 2026-11-30T19:33:28.749863+00:00
-- url     : https://prove2.me/theorems/024cd1a3-0532-59ab-ae88-abdf5edb9116
-- title:
--   Lemma 7.8 — the SIS puzzle is efficient and tree-structured, and hard at difficulty 2^λ under Assumption 7.7 (rational constants)
-- statement:
--   Let $e,\nu$ be rational constants as in Assumption 7.7, $0<e<5/9$ and $4e/5<\nu<1-e$, and let $(F_{\mathrm{sis}},D_{\mathrm{sis}})$ be the SIS puzzle of §7.3 for $e$. Then $(F_{\mathrm{sis}},D_{\mathrm{sis}})$ satisfies the efficiency and tree structure properties of Definition 4.3. Under Assumption 7.7, every polynomial-size adversary $A$ outputs $F_{\mathrm{sis}}(2^\lambda,\hat{\mathbf A})$, for $\hat{\mathbf A}\leftarrow D_{\mathrm{sis}}(2^\lambda,1^\lambda)$, with negligible probability:
--   $$\Pr\bigl[A_\lambda(\hat{\mathbf A})=F_{\mathrm{sis}}(2^\lambda,\hat{\mathbf A}) : \hat{\mathbf A}\leftarrow D_{\mathrm{sis}}(2^\lambda,1^\lambda)\bigr]\le\delta(\lambda)$$
--   for a negligible $\delta$ depending on $A$, the probability over the sampler's and the adversary's coins.
--
--   Together with a uuSNARG that is state-unique against adversaries of size about $2^\lambda$, this hard computation at the single difficulty $2^\lambda$ is what Theorem 4.7 turns into a hard distribution of RSVL, and then of EOML, in the proof of Corollary 7.9.
--
--   Differences from the source:
--   - generalization: "(F_sis, D_sis) satisfies the efficiency and tree structure properties" → also the length bounds of the puzzle syntax of §4.2 ($|F(t,x)|\le\mathrm{poly}(\log t,|x|)$, $|x|\le\mathrm{poly}(\log t,\lambda)$); reason: §4.2 presupposes them of every puzzle; dropping the clause gives the source's statement.
--   - reading: "Let e and ν be constants" (Assumption 7.7) → rational $e,\nu$ with $0<e<5/9$, $4e/5<\nu<1-e$, as hypotheses of the whole lemma; the lemma is stated in the context of Assumption 7.7's constants, and the first clause does not involve $\nu$; reason: the sampler $D_{\mathrm{sis}}$ computes $\hat n(\lambda)$ from $e$, which no algorithm can do when $e$ is a non-computable real (then the efficiency clause is false); rational constants are the intended reading, covering the paper's example $e=\nu=1/3$. It replaces `PPADSIS.SubexpSIS.lemma_7_8`, which allowed every real $e,\nu$.
--   - encoding: "$F(t,x)$ runs in time $t\cdot\mathrm{poly}(\log t,|x|)$" → one machine within $(t+1)(\log t+|x|+2)^k$ steps on `encNat t ++ x`; reason: equal up to a factor 2 for $t\ge1$, and $\log 0$ is undefined.
--   - encoding: $D_{\mathrm{sis}}$ "samples a uniform matrix and outputs it" → a concrete coin algorithm with $(|\mathrm{input}|+2)^3$ coins whose output law is exactly uniform, outputting the matrix code with its dimensions and modulus; reason: the paper fixes no implementation or encoding.
--   - encoding: $F_{\mathrm{sis}}$ on a string that encodes no matrix → $(0,0^p)$; reason: the paper defines $F_{\mathrm{sis}}$ on matrices only.
--   - encoding: "outputs $F_{\mathrm{sis}}(2^\lambda,\hat{\mathbf A})$" → the adversary's output string equals $F_{\mathrm{sis}}(2^\lambda,\hat{\mathbf A})$; non-uniform adversaries with one circuit per input length; reason: Lean representation of the adversary model of p. 20.
-- source:
--   Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript sha256 17abad73…), p. 58, Lemma 7.8

import Mathlib
import Definitions.hex_e7.hex_1a.Def_PPADSIS_SubexpSIS_SISPuzzle
import Definitions.hex_58.hex_70.Def_PPADSIS_SubexpSIS_Assumption

namespace PPADSIS.SubexpSIS

theorem lemma_7_8_rat (e ν : ℚ) (he₀ : 0 < e) (he₁ : e < 5 / 9) (hν₀ : 4 * e / 5 < ν)
    (hν₁ : ν < 1 - e) :
    (sisPuzzle (e : ℝ)).SyntaxBounds ∧ (sisPuzzle (e : ℝ)).Efficient ∧
    (sisPuzzle (e : ℝ)).TreeStructured ∧
    (Assumption77 (e : ℝ) (ν : ℝ) → ∀ A : Adversary, A.PolySize → ∃ δ : ℕ → ℝ, Negligible δ ∧
      ∀ lam : ℕ,
      coinAvg ((sisPuzzle (e : ℝ)).D.numCoins (2 ^ lam, lam)) (fun c =>
        A.prob lam ((sisPuzzle (e : ℝ)).D.run (2 ^ lam, lam) (List.ofFn c))
          (fun y => y = (sisPuzzle (e : ℝ)).F (2 ^ lam)
            ((sisPuzzle (e : ℝ)).D.run (2 ^ lam, lam) (List.ofFn c)))) ≤ δ lam) := by sorry

end PPADSIS.SubexpSIS
