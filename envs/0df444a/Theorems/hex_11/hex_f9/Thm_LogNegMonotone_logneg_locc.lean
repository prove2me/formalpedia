-- Prove2me | Theorems.hex_11.hex_f9.Thm_LogNegMonotone_logneg_locc
-- name    : LogNegMonotone.logneg_locc
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:07.985354+00:00
-- url     : https://prove2.me/theorems/11f9446c-3769-5838-b8e3-b8d393f31430
-- title:
--   Summary (p. 3) — the logarithmic negativity is an entanglement monotone under LOCC
-- statement:
--   Let $P$ be a finite adaptive LOCC protocol from $\mathbb C^a\otimes\mathbb C^b$ to $\mathbb C^c\otimes\mathbb C^d$: a finite tree of local instruments of Alice or Bob, given by Kraus operators $\sum K^\dagger K=1$. Local dimensions may change (ancillas, discarding), and every later operation may depend on all earlier outcomes. Fix a classical coarse-graining `record` of its transcripts into $o$ outcomes, chosen independently of the input. For every density matrix $\rho$, let $X_i$ be the subnormalized output of outcome $i$, $p_i=\operatorname{tr}X_i$ and $\rho_i=X_i/p_i$. Then
--   $$\sum_{i:\,p_i>0}p_i\,LN(\rho_i)\le LN(\rho),\qquad LN(\sigma)=\log_2\|\sigma^\Gamma\|_1 .$$
--
--   Differences from the source:
--   - reading: 'general LOCC' → finite adaptive LOCC protocols (the published P07.Protocol) followed by any input-independent classical coarse-graining of the transcripts; reason: the paper never defines LOCC beyond Ref. [39]'s 'constructed from four basic operations' (finitely many local operations with communication); this is the class of the referenced negativity_locc, whose statement this item mirrors with LN in place of N
--   - encoding: outcomes i with probability p_i and states ρ_i → zero-probability outcomes contribute 0 (P07.selectiveAverage); reason: ρ_i is undefined when p_i = 0; the term p_i·LN(ρ_i) is read as 0
--   - encoding: LN(ρ) = log ||ρ^Γ||_1 (Eq. (3)) → Real.logb 2 (P07.logNeg); reason: the proof on p. 3 writes log2
-- source:
--   arXiv:quant-ph/0505071v2, Summary: the logarithmic negativity is an entanglement monotone under LOCC (p. 3)

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

open QAlgorithms QAlgorithms.Papers.Independent.Independent1.P07

/-- arXiv:quant-ph/0505071v2, Summary (p. 3): the logarithmic negativity is an entanglement
monotone under general LOCC. For every finite adaptive LOCC protocol `P` (the published
`P07.Protocol`: local Kraus instruments of Alice and Bob, local dimensions may change, later
operations depend on all earlier outcomes), every classical coarse-graining `record` of its
transcripts and every density matrix `ρ`, the selective average satisfies
`Σ_{i : p_i > 0} p_i LN(ρ_i) ≤ LN(ρ)` with `LN = log₂ ‖·^Γ‖₁`. -/
theorem logneg_locc {a b c d : ℕ} (P : Protocol a b c d) (o : ℕ) (record : ℕ → Fin o)
    (rho : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) (hrho : IsDensityMatrix rho) :
    selectiveAverage logNeg (recordedBranches (protocolBranches P rho) o record) ≤
      logNeg rho := by sorry

end LogNegMonotone
