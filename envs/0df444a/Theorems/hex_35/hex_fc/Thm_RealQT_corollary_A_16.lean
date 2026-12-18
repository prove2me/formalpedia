-- Prove2me | Theorems.hex_35.hex_fc.Thm_RealQT_corollary_A_16
-- name    : RealQT.corollary_A_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:54.705337+00:00
-- url     : https://prove2.me/theorems/35fcaf65-479c-52c6-9315-56427a641766
-- title:
--   Corollary A.16 — Kronecker and R-product forms of QT-image states are locally indistinguishable
-- statement:
--   With $\rho_s=\tfrac12\bar\Gamma\{\sigma_s\}$ for QT states $\sigma_s$ of $p$ blocks of $n\ge1$ subsystems (party-wise layout), for all real symmetric $L_s$ on the blocks
--
--   $$
--   \operatorname{tr}\big[(\rho_1\otimes_K\cdots\otimes_K\rho_p)(L_1\otimes_K\cdots\otimes_KL_p)\big]=\operatorname{tr}\big[2^{p-1}(\rho_1\otimes_R\cdots\otimes_R\rho_p)(L_1\otimes_K\cdots\otimes_KL_p)\big].
--   $$
--
--   No local measurement distinguishes the Kronecker-product state from the R-product state.
--
--   Differences from the source:
--   - reading: 'the corresponding RQT state in R-product form' → $2^{p-1}\rho_1\otimes_R\cdots\otimes_R\rho_p$ for the same images $\rho_s=\tfrac12\bar\Gamma\{\sigma_s\}$; reason: as in Corollary A.15
--   - generalization: locally indistinguishable (local POVM elements) → equal traces against every Kronecker product of real symmetric $L_s$; reason: POVM elements are real symmetric
--   - encoding: partitions of the parties into sources / measurement groups → labellings $b:\{1..n\}\to\{1..p\}$ onto (nonempty blocks), operators on blocks indexed by the subsystems of the block; reason: the factor order (the source's $\cong$ and permutations $\Pi$) is explicit in the indexing
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 36 (PDF p. 36), Corollary A.16

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Corollary A.16** (p. 36). An `n`-partite RQT state in Kronecker product form is locally
indistinguishable from the corresponding RQT state in R-product form: with `ρ_s = ½Γ̄{σ_s}` for QT
states `σ_s` of the `p` blocks (party-wise layout), for all real symmetric `L_s` on the blocks,
`tr[(ρ₁ ⊗_K ⋯ ⊗_K ρ_p)(L₁ ⊗_K ⋯ ⊗_K L_p)] = tr[2^{p−1}(ρ₁ ⊗_R ⋯ ⊗_R ρ_p)(L₁ ⊗_K ⋯ ⊗_K L_p)]`. -/
theorem corollary_A_16 (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p : ℕ) (b : Fin n → Fin p) (hb : Function.Surjective b)
    (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) (hσ : ∀ s, IsDensity (σ s))
    (L : ∀ s, Matrix (BlockSpace (fun i => Fin 2 × κ i) b s)
      (BlockSpace (fun i => Fin 2 × κ i) b s) ℝ) (hL : ∀ s, (L s)ᵀ = L s) :
    (blockKron b (fun s => (1 / 2 : ℝ) • nGammaPW (σ s)) * blockKron b L).trace =
      ((2 : ℝ) ^ (p - 1) • rprodBlocks b (fun s => (1 / 2 : ℝ) • nGammaPW (σ s)) *
        blockKron b L).trace := by sorry

end RealQT
